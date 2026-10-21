//! The variables of a component as svelte-eslint-parser 1.9's scope manager has them, which rules of eslint-plugin-svelte read:
//! [`File::svelte_variables`]. Made once for each program of a component, the first time it is asked for, of the scopes,
//! symbols and references of the program. Of a file that is no component, such as a `.svelte.js` file, it is ESLint's.
//!
//! The program declares and refers to more than the component does, and less (`ast/svelte.rs`, the lowering). The view undoes
//! that the way svelte-eslint-parser repairs its scopes (`analyze-scope.ts`), so that each variable has what the parser's has:
//!
//! - Nothing that only what the lowering makes up declares is a variable, and nothing in it is a reference.
//! - `analyzeStoreScope`: each `$x` of a store is a reference of `x` that is only read, though it is written. The program has
//!   a variable `$x`, whose `x` is named in the call that the lowering makes of both. When `$x` is only ever written and
//!   nothing else refers to `x`, `x` is read where it is first declared. svelte-eslint-parser adds each `$x` but the first a
//!   second time to the references of `x`, and so does the view.
//! - The references of a variable are in the order of svelte-eslint-parser's script, not of the component: the scripts, the
//!   template, the snippets at its top, `generics`; the name of a component after what is in the element
//!   ([`place_in_script`]). So is which `$x` is the first.
//! - `analyzeReactiveScope`: what the first `$: x = ..` assigns, and nothing declares, is a variable of the top level with one
//!   definition, `ComputedVariable`, whose node is the assignment. That reference resolves to it, but the variable does not
//!   have it; the variable has those of the later ones, which write it.
//! - `analyzeSnippetsScope`: a snippet that is given to a component is read where it is named.
//! - `analyzePropsScope`: each variable of the top level that a script without `context="module"` exports with `export let`,
//!   `export const`, .., or names in `export { .. }`, or that `$props()` gives a default of `$bindable()`, is read and written
//!   where that names it, once.
//! - The parameters of blocks and snippets are defined by the node of the component: the `{#each}`, the `{#snippet}`, the
//!   `{:then}`, the `{:catch}`, the element of a `let:`. The variable of `{@const}` has the `SvelteConstTag` as its parent.
//! - A class declaration has its name as a second variable in its own scope, the `arguments` of a function is a variable.
//!
//! What a variable and a definition of the parser are is that of ESLint ([`crate::semantic`]); what differs is in
//! [`SvelteVariable`], [`SvelteDefinition`] and [`SvelteReference`].
//!
//! Ports parts of svelte-eslint-parser, Copyright (c) 2021 Yosuke Ota, under the MIT License: see LICENSE.md.

use super::{CodeKind, Role, Root, SvelteId, SvelteKind, SvelteNode, SvelteTag};
use crate::ast::{Expr, File, Node, Packed, Pat, PatKind, PatTag, Stmt, StmtKind};
use crate::semantic::{
    Declaration, DeclarationKind, Reference, ReferenceFlags, Scope, ScopeKind, Symbol, VariableKind,
};
use crate::span::Span;
use bun_sema::atom::Atom;
use bun_sema::bind::ScopeId;
use rustc_hash::FxHashMap;

const NONE: u32 = u32::MAX;

/// ESLint's `def.type`, and svelte-eslint-parser's `ComputedVariable`.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum DefinitionKind {
    Declared(DeclarationKind),
    /// What `$: x = ..` assigns: `analyzeReactiveScope`.
    Computed,
}

impl DefinitionKind {
    /// `def.type`
    pub fn type_name(self) -> &'static str {
        match self {
            DefinitionKind::Computed => "ComputedVariable",
            DefinitionKind::Declared(kind) => match kind {
                DeclarationKind::Variable => "Variable",
                DeclarationKind::Parameter => "Parameter",
                DeclarationKind::FunctionName => "FunctionName",
                DeclarationKind::ClassName => "ClassName",
                DeclarationKind::CatchClause => "CatchClause",
                DeclarationKind::ImportBinding => "ImportBinding",
                DeclarationKind::TsEnumName => "TSEnumName",
                DeclarationKind::TsEnumMember => "TSEnumMember",
                DeclarationKind::TsModuleName => "TSModuleName",
                DeclarationKind::Type => "Type",
            },
        }
    }
}

/// `def.node` or `def.parent`: a node of the program, or of the component.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum DefNode<'a> {
    Program(Node<'a>),
    Svelte(SvelteNode<'a>),
    /// A node of ESLint's tree that is none here, with its `type` and where it is in the component: an
    /// `ImportDefaultSpecifier`, an `ImportNamespaceSpecifier`, the `TSTypeParameter` of `generics`.
    Other(&'static str, Span),
}

#[derive(Copy, Clone)]
enum Stored {
    Program(Packed),
    Svelte(SvelteId),
    Other(&'static str, Span),
}

impl Stored {
    fn of(node: DefNode<'_>) -> Stored {
        match node {
            DefNode::Program(node) => Stored::Program(node.packed()),
            DefNode::Svelte(node) => Stored::Svelte(node.id()),
            DefNode::Other(type_name, span) => Stored::Other(type_name, span),
        }
    }

    fn get<'a>(self, file: &'a File<'a>) -> Option<DefNode<'a>> {
        match self {
            Stored::Program(node) => Some(DefNode::Program(node.unpack(file))),
            Stored::Svelte(id) => file.svelte_node(id).map(DefNode::Svelte),
            Stored::Other(type_name, span) => Some(DefNode::Other(type_name, span)),
        }
    }
}

struct DefinitionData {
    kind: DefinitionKind,
    /// `def.name`, in the program, without a type annotation.
    name: Span,
    node: Option<Stored>,
    parent: Option<Stored>,
}

/// Where a reference of the view comes from.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Origin {
    /// A reference of the program.
    Written,
    /// `$x` of a store, as a reference of `x`: [`analyzeStoreScope`](self).
    Store,
    /// The read of a snippet that is given to a component, where it is named.
    Snippet,
    /// The read and write of a prop where it is exported or declared. Its `identifier` is a copy, which is no node of the
    /// tree.
    Prop,
    /// The read of a store's variable that only `$x = ..` uses, where it is first declared.
    MarkedUsed,
}

struct ReferenceData {
    origin: Origin,
    /// The reference of the program, or `NONE`.
    of_program: u32,
    name: Atom,
    /// Where the identifier is in the program.
    span: Span,
    /// Where it starts in the component, by which svelte-eslint-parser sorts references.
    key: u32,
    from: u32,
    variable: u32,
    flags: ReferenceFlags,
    /// It was written and not read before it was made a read of a store: `toBeMarkAsUsedReferences`.
    was_write_only: bool,
}

enum VariableOrigin {
    Symbol(u32),
    NameInClass(Packed),
}

struct VariableData {
    origin: VariableOrigin,
    name: Atom,
    scope: u32,
    definitions: Vec<DefinitionData>,
    /// `variable.references`, in their order: numbers of references.
    references: Vec<u32>,
    is_computed: bool,
}

/// See the [module](self).
#[derive(Default)]
pub struct ComponentVariables {
    /// Scope by scope, each in the order of `scope.variables`.
    variables: Vec<VariableData>,
    /// Where the variables of each scope start in `variables`, and one more.
    scope_starts: Vec<u32>,
    /// All references, by where they start in the component.
    references: Vec<ReferenceData>,
    /// The reference of the view of each reference of the program, or `NONE`.
    of_program: Vec<u32>,
    /// The variable of each symbol, or `NONE`.
    of_symbol: Vec<u32>,
    /// `scope.set`: the variable of a name in a scope.
    by_name: FxHashMap<(u32, u32), u32>,
    /// Where the assignment of each `ComputedVariable` starts, the assignment, and the variable. Sorted.
    computed: Vec<(u32, Packed, u32)>,
    /// Where each reference comes in svelte-eslint-parser's script: [`SvelteReference::place`].
    places: Vec<ScriptPlace>,
}

/// svelte-eslint-parser's `sortedLastIndex` of `key` in a list of `len`, which is sorted by `key_at`, the key of what is at an
/// index.
fn sorted_last_index(len: usize, key: u32, key_at: impl Fn(usize) -> u32) -> usize {
    let (mut lower, mut upper) = (0, len);
    while lower < upper {
        let mid = lower + (upper - lower) / 2;
        let target = key_at(mid);
        match target.cmp(&key) {
            std::cmp::Ordering::Less => lower = mid + 1,
            std::cmp::Ordering::Greater => upper = mid,
            std::cmp::Ordering::Equal => return mid + 1,
        }
    }
    upper
}

/// `addReference`: `reference` into `list`, by where it starts.
fn add_reference(list: &mut Vec<u32>, references: &[ReferenceData], reference: u32) {
    let key_of = |it: u32| references.get(it as usize).map_or(0, |it| it.key);
    let key_at = |at: usize| list.get(at).map_or(0, |&it| key_of(it));
    let index = sorted_last_index(list.len(), key_of(reference), key_at);
    list.insert(index, reference);
}

/// The names in an object pattern of `$props()` whose default is `$bindable()`, at any depth, each with where it is.
fn bindables<'a>(pattern: Pat<'a>, out: &mut Vec<Pat<'a>>) {
    let is_bindable = |default: Option<Expr<'_>>| {
        (default.and_then(Expr::as_call)).is_some_and(|it| it.callee().is_ident("$bindable"))
    };
    match pattern.kind() {
        PatKind::Object(props) => {
            for prop in props.iter() {
                let value = prop.value();
                match value.kind() {
                    PatKind::Ident(_) if is_bindable(prop.default()) => out.push(value),
                    _ => bindables(value, out),
                }
            }
        }
        PatKind::Array(elements) => {
            for element in elements.iter() {
                let Some(value) = element.pat() else {
                    continue;
                };
                match value.kind() {
                    PatKind::Ident(_) if is_bindable(element.default()) => out.push(value),
                    _ => bindables(value, out),
                }
            }
        }
        PatKind::Missing | PatKind::Ident(_) => {}
    }
}

/// Whether svelte-eslint-parser takes `script` for one of the module: it has `context="module"`.
fn is_module_script(script: SvelteNode<'_>) -> bool {
    let attributes = script
        .child(Role::StartTag)
        .into_iter()
        .flat_map(|it| it.nodes(Role::Attributes));
    attributes
        .filter(|it| it.tag() == SvelteTag::Attribute && it.name() == b"context")
        .any(|it| {
            let mut values = it.nodes(Role::Value);
            matches!((values.next(), values.next()), (Some(value), None)
                if value.tag() == SvelteTag::Literal && value.text() == b"module")
        })
}

/// The parts of svelte-eslint-parser's script, in the order in which its scope manager comes to them.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Section {
    #[default]
    Scripts,
    Template,
    /// The snippets at the top of the template.
    Snippets,
    /// `generics`
    Generics,
}

/// Where svelte-eslint-parser's scope manager comes to a reference in its script: [`SvelteReference::place`]. In this order.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ScriptPlace {
    pub section: Section,
    /// In the scripts, where the program has it among its references. After them, where its piece of code is in the
    /// component.
    pub at: u32,
    /// After the scripts, where the program has it among its references.
    pub then: u32,
}

/// Where a reference comes in svelte-eslint-parser's script, by which its scope manager makes the references of a variable.
#[derive(Copy, Clone)]
enum Place {
    /// In a script, as the program has it.
    Script,
    /// In a section after the scripts, at this place of the component. That is where the piece of code starts, in which they
    /// come as the program has them. The name of a component and `this` of `<svelte:element>` are where the element ends.
    At(Section, u32),
}

/// [`Place`] of the identifier at `at` of the component, `len` long. `snippets`: where the snippets at the top are, in order.
fn place_in_script<'a>(file: &'a File<'a>, snippets: &[Span], at: u32, len: u32) -> Place {
    let Some(component) = file.svelte() else {
        return Place::Script;
    };
    let code = component.code_at(Span::new(at, at + len));
    let Some((piece, kind, owner, role)) = code.and_then(|it| component.code(it)) else {
        return Place::Script;
    };
    let section = match kind {
        CodeKind::Statements => return Place::Script,
        CodeKind::TypeParameters => return Place::At(Section::Generics, at),
        _ if snippets
            .get(snippets.partition_point(|it| it.end <= at))
            .is_some_and(|it| it.start <= at) =>
        {
            Section::Snippets
        }
        _ => Section::Template,
    };
    let Some(node) = file.svelte_node(owner) else {
        return Place::At(section, piece.start);
    };
    // The name of a transition, an animation or an action comes after its expression.
    if node.tag() == SvelteTag::DirectiveKey
        && let Some(directive) = node.parent()
        && matches!(
            directive.kind(),
            SvelteKind::Transition | SvelteKind::Animation | SvelteKind::Action
        )
        && directive.code(Role::Expression).is_some()
    {
        return Place::At(section, directive.span().end);
    }
    let is_at_end = match node.tag() {
        SvelteTag::MemberExpressionName | SvelteTag::SpecialDirective => true,
        SvelteTag::Element => role == Role::Name,
        _ => false,
    };
    let element = is_at_end
        .then(|| {
            (std::iter::once(node).chain(node.ancestors()))
                .find(|it| it.tag() == SvelteTag::Element)
        })
        .flatten();
    Place::At(section, element.map_or(piece.start, |it| it.span().end))
}

impl ComponentVariables {
    fn new<'a>(file: &'a File<'a>) -> ComponentVariables {
        // A file that is no component has no lowering to undo.
        let view = file.view();
        let hides = |at: u32| view.is_some_and(|it| it.hides(at));
        let is_copy = |at: u32| view.is_some_and(|it| it.is_copy(at));
        let in_file = |at: u32| view.map_or(at, |it| it.in_file(at));
        let mut it = ComponentVariables {
            of_symbol: vec![NONE; file.symbol_key_limit()],
            ..ComponentVariables::default()
        };
        // The variables `$x` of stores, and what `x` is: the lowering calls a helper with both, `helper(x, $x)`.
        let mut store_of: FxHashMap<u32, u32> = FxHashMap::default();
        for statement in file.body().with_hidden() {
            if !hides(statement.span().start) {
                continue;
            }
            let StmtKind::Expr(e) = statement.kind() else {
                continue;
            };
            let Some(call) = e.as_call() else {
                continue;
            };
            let mut args = call.args().with_hidden();
            if let (Some(base), Some(store), None) = (args.next(), args.next(), args.next())
                && let (Some(base), Some(store)) = (base.symbol(), store.symbol())
                && store.declarations().all(|it| {
                    it.name_span()
                        .is_some_and(|it| hides(it.start) && !is_copy(it.start))
                })
            {
                store_of.insert(store.key() as u32, base.key() as u32);
            }
        }
        // `$:` statements, by where they start, with their assignments.
        let reactive: Vec<(Span, Stmt<'a>, Expr<'a>)> = (file.body().with_hidden())
            .filter(|it| it.is_svelte_reactive())
            .filter_map(|statement| {
                let StmtKind::Labeled { body, .. } = statement.kind() else {
                    return None;
                };
                let StmtKind::Expr(e) = body.kind() else {
                    return None;
                };
                e.as_assign().map(|_| (statement.span(), statement, e))
            })
            .collect();

        // The variables, scope by scope.
        let top = file.top_level_scope();
        for scope in file.scopes() {
            it.scope_starts.push(it.variables.len() as u32);
            // Each with where its first identifier is in the component, by which `addVariable` sorts.
            let mut list: Vec<(VariableData, u32)> = Vec::new();
            if let Node::Class(class) = scope.node()
                && let (Some(outer), Some(name)) = (class.symbol(), class.name())
                && outer.scope() != scope
            {
                let data = VariableData {
                    origin: VariableOrigin::NameInClass(Node::Class(class).packed()),
                    name: name.name().atom(),
                    scope: scope.id().0,
                    definitions: vec![DefinitionData {
                        kind: DefinitionKind::Declared(DeclarationKind::ClassName),
                        name: name.span(),
                        node: Some(Stored::Program(Node::Class(class).packed())),
                        parent: None,
                    }],
                    references: Vec::new(),
                    is_computed: false,
                };
                list.push((data, in_file(name.span().start)));
            }
            for symbol in scope.symbols() {
                let first = symbol.declarations().find_map(|it| it.name_span());
                let is_made_up = first.is_some_and(|it| hides(it.start))
                    && (symbol.declarations())
                        .all(|it| it.name_span().is_none_or(|it| hides(it.start)));
                let is_computed = is_made_up && first.is_some_and(|it| is_copy(it.start));
                if is_made_up && !is_computed {
                    continue;
                }
                let definitions = match is_computed {
                    true => Vec::new(),
                    false => definitions_of(file, symbol),
                };
                let data = VariableData {
                    origin: VariableOrigin::Symbol(symbol.key() as u32),
                    name: symbol.name().atom(),
                    scope: scope.id().0,
                    definitions,
                    references: Vec::new(),
                    is_computed,
                };
                list.push((data, first.map_or(0, |it| in_file(it.start))));
            }
            if scope == top {
                // svelte-eslint-parser adds the computed variables to those of the top level by their first identifiers.
                let (mut declared, computed): (Vec<_>, Vec<_>) =
                    list.into_iter().partition(|it| !it.0.is_computed);
                for variable in computed {
                    let key_at = |at: usize| declared.get(at).map_or(0, |it| it.1);
                    let index = sorted_last_index(declared.len(), variable.1, key_at);
                    declared.insert(index, variable);
                }
                list = declared;
            }
            for (data, _) in list {
                if let VariableOrigin::Symbol(symbol) = data.origin
                    && let Some(slot) = it.of_symbol.get_mut(symbol as usize)
                {
                    *slot = it.variables.len() as u32;
                }
                it.variables.push(data);
            }
        }
        it.scope_starts.push(it.variables.len() as u32);

        // The references.
        let mut hidden: Vec<u32> = (view.map(|it| it.adjustments()).unwrap_or_default().iter())
            .filter_map(|it| match *it {
                crate::ast::view::Adjustment::Hide { at } => Some(at),
                _ => None,
            })
            .collect();
        hidden.sort_unstable();
        it.of_program = vec![NONE; file.references().len()];
        let mut class_variables: Vec<(Packed, u32)> = Vec::new();
        for (variable, at) in it.variables.iter().zip(0..) {
            if let VariableOrigin::NameInClass(class) = variable.origin {
                class_variables.push((class, at));
            }
        }
        let snippets: Vec<Span> = (file.svelte_nodes_of(SvelteTag::SnippetBlock))
            .filter(|it| it.parent().is_some_and(|it| it.tag() == SvelteTag::Program))
            .map(|it| it.span())
            .collect();
        // The first `$:` that assigns each computed variable, which it does not have.
        let mut unlisted: Vec<u32> = Vec::new();
        let mut first_assigned = vec![NONE; it.variables.len()];
        for (reference, index) in file.references().zip(0u32..) {
            let span = reference.span();
            if hides(span.start) {
                continue;
            }
            // The core's writes of props: the view has svelte-eslint-parser's.
            if reference.is_restored() && reference.is_write() {
                continue;
            }
            let mut origin = match reference.is_restored() {
                true => Origin::Snippet,
                false => Origin::Written,
            };
            let mut flags = reference.flags();
            let mut was_write_only = false;
            let variable = match reference.symbol() {
                None => NONE,
                Some(symbol) => match store_of.get(&(symbol.key() as u32)) {
                    Some(&base) => {
                        origin = Origin::Store;
                        was_write_only = reference.is_write_only();
                        flags.remove(ReferenceFlags::WRITE);
                        flags.insert(ReferenceFlags::READ);
                        it.of_symbol.get(base as usize).copied().unwrap_or(NONE)
                    }
                    None => match reference.variable().map(|it| it.kind()) {
                        Some(VariableKind::NameInClass { class, .. }) => {
                            let class = Node::Class(class).packed();
                            (class_variables.iter())
                                .find(|it| it.0 == class)
                                .map_or(NONE, |it| it.1)
                        }
                        _ => it.of_symbol.get(symbol.key()).copied().unwrap_or(NONE),
                    },
                },
            };
            let id = it.references.len() as u32;
            if let Some(data) = it.variables.get(variable as usize)
                && data.is_computed
                && hidden.binary_search(&span.start).is_ok()
                && let Some(first) = first_assigned.get_mut(variable as usize)
                && *first == NONE
            {
                *first = id;
                unlisted.push(id);
            }
            if let Some(slot) = it.of_program.get_mut(index as usize) {
                *slot = id;
            }
            it.references.push(ReferenceData {
                origin,
                of_program: index,
                name: reference.name().atom(),
                span,
                key: in_file(span.start),
                from: reference.scope().id().0,
                variable,
                flags,
                was_write_only,
            });
        }

        // The definitions of computed variables: the first `$:` that assigns each.
        for (variable, &first) in first_assigned.iter().enumerate() {
            let Some(reference) = it.references.get(first as usize) else {
                continue;
            };
            let at = reference.span.start;
            let index = reactive.partition_point(|it| it.0.end <= at);
            let Some(&(_, statement, assignment)) =
                reactive.get(index).filter(|it| it.0.contains_offset(at))
            else {
                continue;
            };
            let name = reference.span;
            if let Some(data) = it.variables.get_mut(variable) {
                data.definitions.push(DefinitionData {
                    kind: DefinitionKind::Computed,
                    name,
                    node: Some(Stored::Program(Node::Expr(assignment).packed())),
                    parent: Some(Stored::Program(Node::Stmt(statement).packed())),
                });
            }
            it.computed.push((
                assignment.span().start,
                Node::Expr(assignment).packed(),
                variable as u32,
            ));
        }
        // By where each assignment starts; the variables of one by where they are first assigned.
        it.computed.sort_by_key(|it| it.0);

        // Where each reference comes in svelte-eslint-parser's script: in the scripts in the order in which the scope manager
        // makes references of the program.
        let mut places = vec![ScriptPlace::default(); it.references.len()];
        // `variable.references`, as the scope manager makes them of that script.
        let mut listed: Vec<u32> = Vec::new();
        for (reference, visited) in file.references_as_visited().zip(0u32..) {
            let Some(&id) = it.of_program.get(reference.index()) else {
                continue;
            };
            let Some(data) = it.references.get(id as usize) else {
                continue;
            };
            let place = match place_in_script(file, &snippets, data.key, data.span.len()) {
                Place::Script => ScriptPlace {
                    section: Section::Scripts,
                    at: visited,
                    then: 0,
                },
                Place::At(section, at) => ScriptPlace {
                    section,
                    at,
                    then: visited,
                },
            };
            if let Some(slot) = places.get_mut(id as usize) {
                *slot = place;
            }
            if data.origin == Origin::Written && !unlisted.contains(&id) {
                listed.push(id);
            }
        }
        let place_of = |id: u32| places.get(id as usize).copied().unwrap_or_default();
        listed.sort_by_key(|&id| place_of(id));
        for id in listed {
            let variable = it
                .references
                .get(id as usize)
                .map_or(NONE, |it| it.variable);
            if let Some(variable) = it.variables.get_mut(variable as usize) {
                variable.references.push(id);
            }
        }
        // svelte-eslint-parser adds those of computed variables in order.
        for variable in it.variables.iter_mut().filter(|it| it.is_computed) {
            let references = &it.references;
            variable
                .references
                .sort_by_key(|&id| references.get(id as usize).map_or(0, |it| it.key));
        }

        // `analyzeStoreScope`: the references of `$x` and, where `x` is only written through them, a read of `x`.
        let mut stores: Vec<(u32, u32)> = (it.references.iter().zip(0u32..))
            .filter(|(data, _)| data.origin == Origin::Store && data.variable != NONE)
            .map(|(data, id)| (data.variable, id))
            .collect();
        // By where each `$x` comes out of `through`: in the order of svelte-eslint-parser's script.
        stores.sort_by_key(|&(variable, id)| (variable, place_of(id)));
        for group in stores.chunk_by(|a, b| a.0 == b.0) {
            let variable = group.first().map_or(NONE, |it| it.0) as usize;
            let ids: Vec<u32> = group.iter().map(|it| it.1).collect();
            let Some(data) = it.variables.get_mut(variable) else {
                continue;
            };
            // The first `$x` adds the others when it takes them out of `through`, and each adds itself again.
            let again = ids.get(1..).unwrap_or_default();
            let order = ids.iter().take(1).chain(again).chain(again);
            for &id in order {
                add_reference(&mut data.references, &it.references, id);
            }
            if !ids.iter().any(|&id| {
                it.references
                    .get(id as usize)
                    .is_some_and(|it| it.was_write_only)
            }) {
                continue;
            }
            let Some(first) = data.definitions.first().map(|it| it.name) else {
                continue;
            };
            let is_used = data.references.iter().any(|&id| {
                let Some(reference) = it.references.get(id as usize) else {
                    return false;
                };
                let is_marked = reference.origin == Origin::Store && reference.was_write_only;
                let is_first_name = reference.origin == Origin::Written
                    && Reference::at_index(file, reference.of_program as usize).is_some_and(
                        |it| matches!(it.node(), Node::Pat(pat) if pat.span() == first),
                    );
                !is_marked && !is_first_name
            });
            if is_used {
                continue;
            }
            let id = it.references.len() as u32;
            it.references.push(ReferenceData {
                origin: Origin::MarkedUsed,
                of_program: NONE,
                name: data.name,
                span: first,
                key: in_file(first.start),
                from: file.top_level_scope().id().0,
                variable: variable as u32,
                flags: ReferenceFlags::READ,
                was_write_only: false,
            });
            add_reference(&mut data.references, &it.references, id);
        }

        // `analyzeSnippetsScope`
        let snippets: Vec<u32> = (it.references.iter().zip(0u32..))
            .filter(|(data, _)| data.origin == Origin::Snippet)
            .map(|it| it.1)
            .collect();
        for id in snippets {
            let variable = it
                .references
                .get(id as usize)
                .map_or(NONE, |it| it.variable);
            if let Some(data) = it.variables.get_mut(variable as usize) {
                add_reference(&mut data.references, &it.references, id);
            }
        }

        // `analyzePropsScope`, for each script but those of the module.
        let context = file.svelte_context();
        let may_have_runes = context.is_some_and(|it| {
            !matches!(it.svelte_version.as_deref(), None | Some("3/4")) && it.runes != Some(false)
        });
        let mut props: Vec<(Atom, Span)> = Vec::new();
        for script in file
            .svelte_nodes_of(SvelteTag::ScriptElement)
            .filter(|it| !is_module_script(*it))
        {
            let statements = script.codes(Role::Body).flat_map(|it| it.roots());
            for root in statements {
                let Root::Node(Node::Stmt(statement)) = root else {
                    continue;
                };
                match statement.kind() {
                    StmtKind::Var(declarators) if statement.is_exported() => {
                        for declarator in declarators.iter() {
                            declarator.pat().for_each_binding(&mut |pat| {
                                if let Some(name) = pat.as_ident() {
                                    props.push((name.atom(), pat.span()));
                                }
                            });
                        }
                    }
                    StmtKind::Var(declarators) if may_have_runes => {
                        for declarator in declarators.iter() {
                            let is_props = (declarator.init().and_then(Expr::as_call))
                                .is_some_and(|it| it.callee().is_ident("$props"));
                            if !is_props || declarator.pat().tag() != PatTag::Object {
                                continue;
                            }
                            let mut found = Vec::new();
                            bindables(declarator.pat(), &mut found);
                            props.extend(
                                found
                                    .iter()
                                    .filter_map(|it| Some((it.as_ident()?.atom(), it.span()))),
                            );
                        }
                    }
                    StmtKind::ExportNamed(export) => {
                        for item in export.items().iter() {
                            let local = item.local();
                            let is_string = file
                                .slice(local.span())
                                .first()
                                .is_some_and(|it| matches!(it, b'"' | b'\''));
                            if !is_string {
                                props.push((local.name().atom(), local.span()));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut has_prop = vec![false; it.variables.len()];
        for (name, span) in props {
            let Some(symbol) = top.get_name(file.name(name)) else {
                continue;
            };
            let variable = it.of_symbol.get(symbol.key()).copied().unwrap_or(NONE);
            let (Some(data), Some(seen)) = (
                it.variables.get_mut(variable as usize),
                has_prop.get_mut(variable as usize),
            ) else {
                continue;
            };
            if std::mem::replace(seen, true) {
                continue;
            }
            let id = it.references.len() as u32;
            it.references.push(ReferenceData {
                origin: Origin::Prop,
                of_program: NONE,
                name,
                span,
                key: in_file(span.start),
                from: top.id().0,
                variable,
                flags: ReferenceFlags::READ | ReferenceFlags::WRITE | ReferenceFlags::INIT_UNSET,
                was_write_only: false,
            });
            add_reference(&mut data.references, &it.references, id);
        }

        // `scope.set`
        for (variable, at) in it.variables.iter().zip(0u32..) {
            it.by_name
                .entry((variable.scope, variable.name.0))
                .or_insert(at);
        }
        it.places = places;
        it
    }
}

/// The definitions of `symbol`, a variable that the component declares, as svelte-eslint-parser has them.
fn definitions_of<'a>(file: &'a File<'a>, symbol: Symbol<'a>) -> Vec<DefinitionData> {
    // A parameter of a block or a snippet, or the name of a snippet.
    let binding = file.svelte_binding(symbol).filter(|it| {
        matches!(
            it.role,
            Role::Context
                | Role::Index
                | Role::Params
                | Role::Id
                | Role::Value
                | Role::Error
                | Role::Expression
        )
    });
    let mut out = Vec::new();
    for declaration in symbol.declarations() {
        let (Some(kind), Some(name)) = (declaration.kind(), declaration.name_span()) else {
            continue;
        };
        let other = node_in_component(file, declaration);
        let (node, parent) = match binding {
            Some(binding) => {
                let node = match binding.role {
                    // `let:` is defined by its element.
                    Role::Expression => binding.scope_owner.unwrap_or(binding.node),
                    _ => binding.node,
                };
                (Some(DefNode::Svelte(node)), None)
            }
            None if kind == DeclarationKind::CatchClause => {
                (Some(DefNode::Program(symbol.scope().node())), None)
            }
            None if other.is_some() => (other, declaration.parent().map(DefNode::Program)),
            None => {
                let node = match declaration.node() {
                    // A parameter of a function type, or of a method of an interface, is defined by the type or the method.
                    Some(Node::Func(func)) if kind == DeclarationKind::Parameter => {
                        match func.owner() {
                            Node::Type(ty) => Some(Node::Type(ty)),
                            Node::Member(member) if !matches!(member.parent(), Node::Class(_)) => {
                                Some(Node::Member(member))
                            }
                            _ => Some(Node::Func(func)),
                        }
                    }
                    node => node,
                };
                let mut parent = declaration.parent().map(DefNode::Program);
                if let Some(Node::VarDecl(declarator)) = node
                    && let Some((owner, _)) = file.svelte_owner(Node::VarDecl(declarator))
                    && owner.tag() == SvelteTag::ConstTag
                    && owner.code(Role::Declarations).and_then(|it| it.node())
                        == Some(Node::VarDecl(declarator))
                {
                    parent = Some(DefNode::Svelte(owner));
                }
                (node.map(DefNode::Program), parent)
            }
        };
        out.push(DefinitionData {
            kind: DefinitionKind::Declared(kind),
            name,
            node: node.map(Stored::of),
            parent: parent.map(Stored::of),
        });
    }
    out
}

/// `def.node` where ESLint's tree has a node that is none here: of a default or namespace import, and of a type parameter of
/// `generics`, which the program has in an alias.
fn node_in_component<'a>(file: &'a File<'a>, declaration: Declaration<'a>) -> Option<DefNode<'a>> {
    let in_file = |span: Span| match file.view() {
        Some(view) => {
            let start = view.in_file(span.start);
            Span::new(start, start + span.len())
        }
        None => span,
    };
    match declaration {
        Declaration::ImportDefault(import) => Some(DefNode::Other(
            "ImportDefaultSpecifier",
            in_file(import.default()?.span()),
        )),
        Declaration::ImportNamespace(import) => Some(DefNode::Other(
            "ImportNamespaceSpecifier",
            in_file(import.namespace_span()?),
        )),
        Declaration::TypeAlias(alias) => {
            let (component, name) = (file.svelte()?, in_file(alias.name().span()));
            let (span, kind, ..) = component.code(component.code_at(name)?)?;
            (kind == CodeKind::TypeParameters).then_some(DefNode::Other("TSTypeParameter", span))
        }
        _ => None,
    }
}

/// A variable of [`ComponentVariables`], or of the global scope that nothing declares: ESLint's `Variable`.
#[derive(Copy, Clone)]
pub struct SvelteVariable<'a> {
    file: &'a File<'a>,
    of: Of,
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum Of {
    Local(u32),
    Global(Atom),
}

impl PartialEq for SvelteVariable<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.of == other.of
    }
}
impl Eq for SvelteVariable<'_> {}

impl std::fmt::Debug for SvelteVariable<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SvelteVariable({:?})", self.name())
    }
}

impl<'a> SvelteVariable<'a> {
    fn data(self) -> Option<&'a VariableData> {
        match self.of {
            Of::Local(id) => self.file.svelte_variables()?.variables.get(id as usize),
            Of::Global(_) => None,
        }
    }

    /// `variable.name`
    pub fn name(self) -> crate::ast::Name<'a> {
        match self.of {
            Of::Global(name) => self.file.name(name),
            Of::Local(_) => self.file.name(self.data().map_or(Atom::NONE, |it| it.name)),
        }
    }

    /// `variable.scope`
    pub fn scope(self) -> Scope<'a> {
        match self.data() {
            Some(data) => Scope::new(self.file, ScopeId(data.scope)),
            None => self.file.scope(),
        }
    }

    /// What the program declares as it, if anything. For the name of a class in its scope, the symbol around it.
    pub fn symbol(self) -> Option<Symbol<'a>> {
        match self.data()?.origin {
            VariableOrigin::Symbol(key) => Some(Symbol::of_key(self.file, key as usize)),
            VariableOrigin::NameInClass(class) => match class.unpack(self.file) {
                Node::Class(class) => class.symbol(),
                _ => None,
            },
        }
    }

    /// Its number among the variables of the view, which are in the order of their scopes. `None` for a global variable that
    /// nothing declares.
    pub fn index(self) -> Option<u32> {
        match self.of {
            Of::Local(id) => Some(id),
            Of::Global(_) => None,
        }
    }

    /// It is what `$: x = ..` assigns, and nothing declares.
    pub fn is_computed(self) -> bool {
        self.data().is_some_and(|it| it.is_computed)
    }

    /// `variable.defs`. A global variable has none.
    pub fn definitions(self) -> impl ExactSizeIterator<Item = SvelteDefinition<'a>> + 'a {
        let (file, data) = (self.file, self.data());
        let all = data.map_or(&[][..], |it| &it.definitions[..]);
        all.iter().map(move |data| SvelteDefinition { file, data })
    }

    /// `variable.references`, in their order: a reference can be there twice, as svelte-eslint-parser adds the second and
    /// later `$x` of a store twice.
    pub fn references(self) -> impl Iterator<Item = SvelteReference<'a>> + 'a {
        let file = self.file;
        let listed = self.data().map_or(&[][..], |it| &it.references[..]);
        let globals = match self.of {
            Of::Global(_) => file
                .svelte_variables()
                .map_or(&[][..], |it| &it.references[..]),
            Of::Local(_) => &[][..],
        };
        let global = match self.of {
            Of::Global(name) => name,
            Of::Local(_) => Atom::NONE,
        };
        let of_global = (globals.iter().zip(0u32..))
            .filter(move |(it, _)| it.variable == NONE && it.name == global)
            .map(|it| it.1);
        listed
            .iter()
            .copied()
            .chain(of_global)
            .map(move |id| SvelteReference { file, id })
    }
}

/// A definition of a [`SvelteVariable`]: ESLint's `Definition`.
#[derive(Copy, Clone)]
pub struct SvelteDefinition<'a> {
    file: &'a File<'a>,
    data: &'a DefinitionData,
}

impl<'a> SvelteDefinition<'a> {
    /// `def.type`
    pub fn kind(self) -> DefinitionKind {
        self.data.kind
    }

    /// Where `def.name` is in the program, without a type annotation.
    pub fn name_span(self) -> Span {
        self.data.name
    }

    /// `def.node`: for a parameter of a block or a snippet the node of the component, for `ComputedVariable` the assignment.
    pub fn node(self) -> Option<DefNode<'a>> {
        self.data.node.and_then(|it| it.get(self.file))
    }

    /// `def.parent`: the declaration of a variable or of an import, the `SvelteConstTag` of `{@const}`, the `$:` statement
    /// of `ComputedVariable`.
    pub fn parent(self) -> Option<DefNode<'a>> {
        self.data.parent.and_then(|it| it.get(self.file))
    }
}

/// A reference of [`ComponentVariables`]: ESLint's `Reference`.
#[derive(Copy, Clone)]
pub struct SvelteReference<'a> {
    file: &'a File<'a>,
    id: u32,
}

impl PartialEq for SvelteReference<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for SvelteReference<'_> {}

impl std::fmt::Debug for SvelteReference<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SvelteReference({:?}, {:?})", self.name(), self.span())
    }
}

impl<'a> SvelteReference<'a> {
    fn data(self) -> Option<&'a ReferenceData> {
        self.file
            .svelte_variables()?
            .references
            .get(self.id as usize)
    }

    pub fn origin(self) -> Origin {
        self.data().map_or(Origin::Written, |it| it.origin)
    }

    /// Its number among the references of the view.
    #[inline]
    pub fn index(self) -> u32 {
        self.id
    }

    /// Where svelte-eslint-parser's scope manager comes to it in its script: in the scripts, in the order of the program, or in
    /// a section after them at a place of the component, and then in the order of the program. Of a reference that is made
    /// up where nothing is written, the start of the scripts.
    pub fn place(self) -> ScriptPlace {
        (self.file.svelte_variables())
            .and_then(|it| it.places.get(self.id as usize).copied())
            .unwrap_or_default()
    }

    /// Whether svelte-eslint-parser only adds it to the references of its variable (`addVirtualReference`), and to no scope.
    pub fn is_virtual(self) -> bool {
        matches!(
            self.origin(),
            Origin::Snippet | Origin::Prop | Origin::MarkedUsed
        )
    }

    /// The name of `reference.identifier`: `$x` for a store.
    pub fn name(self) -> crate::ast::Name<'a> {
        self.file.name(self.data().map_or(Atom::NONE, |it| it.name))
    }

    /// Where `reference.identifier` is in the program.
    pub fn span(self) -> Span {
        self.data().map_or_else(Span::default, |it| it.span)
    }

    /// `reference.from`
    pub fn scope(self) -> Scope<'a> {
        Scope::new(self.file, ScopeId(self.data().map_or(0, |it| it.from)))
    }

    pub fn flags(self) -> ReferenceFlags {
        self.data().map_or(ReferenceFlags::empty(), |it| it.flags)
    }

    pub fn is_read(self) -> bool {
        self.flags().contains(ReferenceFlags::READ)
    }

    pub fn is_write(self) -> bool {
        self.flags().contains(ReferenceFlags::WRITE)
    }

    pub fn is_read_only(self) -> bool {
        self.is_read() && !self.is_write()
    }

    pub fn is_write_only(self) -> bool {
        self.is_write() && !self.is_read()
    }

    /// The reference of the program, which has the identifier. `None` for what svelte-eslint-parser adds where nothing is
    /// written: a prop, a store's variable that is marked as used.
    pub fn reference(self) -> Option<Reference<'a>> {
        let data = self.data()?;
        match data.origin {
            Origin::Written | Origin::Store | Origin::Snippet => {
                Reference::at_index(self.file, data.of_program as usize)
            }
            Origin::Prop | Origin::MarkedUsed => None,
        }
    }

    /// The identifier, if it is an expression of the program.
    pub fn expr(self) -> Option<Expr<'a>> {
        self.reference()?.expr()
    }

    /// `reference.resolved`
    pub fn variable(self) -> Option<SvelteVariable<'a>> {
        let data = self.data()?;
        if data.variable != NONE {
            return Some(SvelteVariable {
                file: self.file,
                of: Of::Local(data.variable),
            });
        }
        let reference = self.reference()?;
        reference.global()?;
        Some(SvelteVariable {
            file: self.file,
            of: Of::Global(data.name),
        })
    }
}

impl<'a> File<'a> {
    /// The variables of the component that the file is the program of: see [the module](self). Of another file, ESLint's.
    pub fn svelte_variables(&'a self) -> Option<&'a ComponentVariables> {
        Some(
            self.svelte_variables
                .get_or_init(|| Box::new(ComponentVariables::new(self))),
        )
    }

    /// `scope.set.get(name)`
    pub fn svelte_variable(
        &'a self,
        scope: Scope<'a>,
        name: crate::ast::Name<'a>,
    ) -> Option<SvelteVariable<'a>> {
        let variables = self.svelte_variables()?;
        if let Some(&id) = variables.by_name.get(&(scope.id().0, name.atom().0)) {
            return Some(SvelteVariable {
                file: self,
                of: Of::Local(id),
            });
        }
        let is_global = scope.kind() == ScopeKind::Global && self.global_named(name).is_some();
        is_global.then_some(SvelteVariable {
            file: self,
            of: Of::Global(name.atom()),
        })
    }

    /// eslint-utils' `findVariable(scope, name)`: the first of the scopes from `scope` outwards that has a variable of that name.
    pub fn svelte_find_variable(
        &'a self,
        scope: Scope<'a>,
        name: crate::ast::Name<'a>,
    ) -> Option<SvelteVariable<'a>> {
        scope.chain().find_map(|it| self.svelte_variable(it, name))
    }

    /// `scope.variables`
    pub fn svelte_variables_of(
        &'a self,
        scope: Scope<'a>,
    ) -> impl Iterator<Item = SvelteVariable<'a>> + 'a {
        let variables = self.svelte_variables();
        let id = scope.id().0 as usize;
        let range =
            variables.and_then(|it| Some(*it.scope_starts.get(id)?..*it.scope_starts.get(id + 1)?));
        range.into_iter().flatten().map(move |id| SvelteVariable {
            file: self,
            of: Of::Local(id),
        })
    }

    /// The reference of the view that `reference` of the program is. `None` for one in what the lowering makes up, and for
    /// the core's writes of props.
    pub fn svelte_reference(&'a self, reference: Reference<'a>) -> Option<SvelteReference<'a>> {
        let id = *self.svelte_variables()?.of_program.get(reference.index())?;
        (id != NONE).then_some(SvelteReference { file: self, id })
    }

    /// Every reference of the view, by its number.
    pub(crate) fn svelte_references_by_index(
        &'a self,
    ) -> impl Iterator<Item = SvelteReference<'a>> + 'a {
        let count = self
            .svelte_variables()
            .map_or(0, |it| it.references.len() as u32);
        (0..count).map(move |id| SvelteReference { file: self, id })
    }

    /// Every reference of the view, by where it starts in the component.
    pub fn svelte_references(&'a self) -> impl Iterator<Item = SvelteReference<'a>> + 'a {
        let count = self
            .svelte_variables()
            .map_or(0, |it| it.references.len() as u32);
        let mut ids: Vec<u32> = (0..count).collect();
        if let Some(variables) = self.svelte_variables() {
            ids.sort_by_key(|&it| variables.references.get(it as usize).map_or(0, |it| it.key));
        }
        ids.into_iter()
            .map(move |id| SvelteReference { file: self, id })
    }

    /// The variables whose `ComputedVariable` definition has `assignment`, the assignment of a `$:` statement, as its node,
    /// in the order of `scope.variables`.
    pub fn svelte_computed_of(
        &'a self,
        assignment: Expr<'a>,
    ) -> impl Iterator<Item = SvelteVariable<'a>> + 'a {
        let computed = self
            .svelte_variables()
            .map_or(&[][..], |it| &it.computed[..]);
        let (start, packed) = (assignment.span().start, Node::Expr(assignment).packed());
        let from = computed.partition_point(|it| it.0 < start);
        let rest = computed.get(from..).unwrap_or_default();
        let mut found: Vec<u32> = (rest.iter())
            .take_while(|it| it.0 == start)
            .filter(|it| it.1 == packed)
            .map(|it| it.2)
            .collect();
        found.sort_unstable();
        found.into_iter().map(move |id| SvelteVariable {
            file: self,
            of: Of::Local(id),
        })
    }

    /// The variable of `symbol` in the view. `None` for what only the lowering declares.
    pub fn svelte_variable_of(&'a self, symbol: Symbol<'a>) -> Option<SvelteVariable<'a>> {
        let id = *self.svelte_variables()?.of_symbol.get(symbol.key())?;
        (id != NONE).then_some(SvelteVariable {
            file: self,
            of: Of::Local(id),
        })
    }
}
