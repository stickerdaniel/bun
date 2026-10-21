//! A component of Svelte as svelte-eslint-parser 1.9 presents it (`ast/html.d.ts`): its nodes, each with its kind, where it is in
//! the component, its parent and its children in the order of the visitor keys (`visitor-keys.js`), and the code in them. The
//! rules of `svelte/*` read it ([`Rule::svelte_node`](crate::rule::Rule::svelte_node)), and report in the places of the
//! component ([`Domain::Original`](crate::span::Domain::Original)).
//!
//! The driver makes it of the tree of the formatter's parser of Svelte, once for each text that is linted: what a fix makes of the
//! component has another one. Nothing in it is of the program that the component is lowered to. The code in it is linked to the
//! nodes of a program by the file of that program ([`File::svelte_code`]), so that each program has its own links: the one that
//! rules see, and another one that types are checked in.
//!
//! | svelte-eslint-parser | here |
//! | --- | --- |
//! | `node.type` | [`SvelteNode::tag`] |
//! | `node.kind` (`html`, `raw`, `await-then`, `Binding`, ..) | [`SvelteNode::kind`], a [`SvelteKind`] |
//! | `selfClosing`, `shorthand`, `boolean`, `elseif`, `awaitThen`, `awaitCatch`, `context="module"` | [`SvelteNode::has`] |
//! | `node.parent` | [`SvelteNode::parent`]. Of the code of a node, [`File::svelte_owner`] |
//! | a child: `startTag`, `children`, `else`, .. | [`SvelteNode::child`], [`SvelteNode::nodes`], by [`Role`] |
//! | an expression, a pattern, a declaration | [`Code`], [`SvelteNode::code`]. In the program: [`Code::node`], [`Code::roots`] |
//! | `{#if`, `{:else}`, `{/if}` and the like, which are no nodes | [`SvelteNode::part`] |
//! | `getScope(node)` of a block | [`File::svelte_scope_owner`], [`File::svelte_binding`] |
//! | `getShared(filename)` of eslint-plugin-svelte | [`File::svelte_shared`] |
//! | `getSvelteContext(context)` of eslint-plugin-svelte, for `meta.conditions` | [`File::svelte_context`], [`File::svelte_runes`] |
//! | `SvelteReactiveStatement` | a `Labeled` with [`Stmt::is_svelte_reactive`](crate::ast::Stmt::is_svelte_reactive) |
//! | `scopeManager` of svelte-eslint-parser: its variables, definitions and references | [`File::svelte_variables`], [`variables`] |
//!
//! Ports parts of svelte-eslint-parser, Copyright (c) 2021 Yosuke Ota, under the MIT License: see LICENSE.md.

mod html;
pub mod shared;
pub mod variables;

pub use html::decode_character_references;

use crate::ast::{File, Node, Packed, identifiers};
use crate::semantic::{Scope, Symbol};
use crate::source::Places;
use crate::span::{Domain, Span, Spanned};

/// `globalsForSvelte` of svelte-eslint-parser: what it declares in the global scope of every component.
pub const SVELTE_GLOBALS: [&str; 3] = ["$$slots", "$$props", "$$restProps"];

/// `globalsForRunes` of svelte-eslint-parser, in its order: what it declares in the global scope of a component where Svelte
/// has runes.
pub const RUNES: [&str; 7] = [
    "$state",
    "$derived",
    "$effect",
    "$props",
    "$bindable",
    "$inspect",
    "$host",
];

/// The kinds of node of svelte-eslint-parser that a component has outside of its code: `type` without `Svelte`.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum SvelteTag {
    Program,
    ScriptElement,
    StyleElement,
    Element,
    StartTag,
    EndTag,
    Name,
    MemberExpressionName,
    Literal,
    MustacheTag,
    DebugTag,
    ConstTag,
    DeclarationTag,
    RenderTag,
    IfBlock,
    ElseBlock,
    EachBlock,
    AwaitBlock,
    AwaitPendingBlock,
    AwaitThenBlock,
    AwaitCatchBlock,
    KeyBlock,
    SnippetBlock,
    Attribute,
    ShorthandAttribute,
    SpreadAttribute,
    AttachTag,
    Directive,
    StyleDirective,
    SpecialDirective,
    GenericsDirective,
    DirectiveKey,
    SpecialDirectiveKey,
    Text,
    HtmlComment,
    /// The two functions of `bind:value={get, set}`.
    FunctionBindingsExpression,
}

impl SvelteTag {
    pub const COUNT: usize = SvelteTag::FunctionBindingsExpression as usize + 1;

    /// By their numbers.
    pub const ALL: [SvelteTag; SvelteTag::COUNT] = {
        use SvelteTag::*;
        [
            Program,
            ScriptElement,
            StyleElement,
            Element,
            StartTag,
            EndTag,
            Name,
            MemberExpressionName,
            Literal,
            MustacheTag,
            DebugTag,
            ConstTag,
            DeclarationTag,
            RenderTag,
            IfBlock,
            ElseBlock,
            EachBlock,
            AwaitBlock,
            AwaitPendingBlock,
            AwaitThenBlock,
            AwaitCatchBlock,
            KeyBlock,
            SnippetBlock,
            Attribute,
            ShorthandAttribute,
            SpreadAttribute,
            AttachTag,
            Directive,
            StyleDirective,
            SpecialDirective,
            GenericsDirective,
            DirectiveKey,
            SpecialDirectiveKey,
            Text,
            HtmlComment,
            FunctionBindingsExpression,
        ]
    };

    /// `node.type` of svelte-eslint-parser.
    pub const fn type_name(self) -> &'static str {
        self.names().0
    }

    /// The key of a listener that ESLint calls on leaving such a node.
    pub(crate) const fn exit_name(self) -> &'static str {
        self.names().1
    }

    const fn names(self) -> (&'static str, &'static str) {
        macro_rules! names {
            ($($tag:ident $name:literal,)*) => {
                match self {
                    $(SvelteTag::$tag => ($name, concat!($name, ":exit")),)*
                }
            };
        }
        names! {
            Program "Program",
            ScriptElement "SvelteScriptElement",
            StyleElement "SvelteStyleElement",
            Element "SvelteElement",
            StartTag "SvelteStartTag",
            EndTag "SvelteEndTag",
            Name "SvelteName",
            MemberExpressionName "SvelteMemberExpressionName",
            Literal "SvelteLiteral",
            MustacheTag "SvelteMustacheTag",
            DebugTag "SvelteDebugTag",
            ConstTag "SvelteConstTag",
            DeclarationTag "SvelteDeclarationTag",
            RenderTag "SvelteRenderTag",
            IfBlock "SvelteIfBlock",
            ElseBlock "SvelteElseBlock",
            EachBlock "SvelteEachBlock",
            AwaitBlock "SvelteAwaitBlock",
            AwaitPendingBlock "SvelteAwaitPendingBlock",
            AwaitThenBlock "SvelteAwaitThenBlock",
            AwaitCatchBlock "SvelteAwaitCatchBlock",
            KeyBlock "SvelteKeyBlock",
            SnippetBlock "SvelteSnippetBlock",
            Attribute "SvelteAttribute",
            ShorthandAttribute "SvelteShorthandAttribute",
            SpreadAttribute "SvelteSpreadAttribute",
            AttachTag "SvelteAttachTag",
            Directive "SvelteDirective",
            StyleDirective "SvelteStyleDirective",
            SpecialDirective "SvelteSpecialDirective",
            GenericsDirective "SvelteGenericsDirective",
            DirectiveKey "SvelteDirectiveKey",
            SpecialDirectiveKey "SvelteSpecialDirectiveKey",
            Text "SvelteText",
            HtmlComment "SvelteHTMLComment",
            FunctionBindingsExpression "SvelteFunctionBindingsExpression",
        }
    }
}

const _: () = assert!(SvelteTag::COUNT <= 64);

/// What a child is to its parent: the visitor key it is under, or for a [part](Child::Part) what it is.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum Role {
    Body,
    Name,
    StartTag,
    Children,
    EndTag,
    Attributes,
    Object,
    Property,
    Key,
    Value,
    Expression,
    Identifiers,
    Declarations,
    Declaration,
    Context,
    Index,
    Else,
    Pending,
    Then,
    Catch,
    Error,
    Id,
    Params,
    Argument,
    Expressions,
    /// A part: a modifier of a directive, `once` of `on:click|once`.
    Modifier,
    /// A part: the tag that opens a block, `{#if a}`, or a clause of it, `{:else}`, `{:then v}`.
    OpenTag,
    /// A part: the tag that closes a block, `{/if}`. An `{:else if}` has that of the block that it is in.
    CloseTag,
}

impl Role {
    /// The visitor key, for a role that is one.
    pub const fn key(self) -> Option<&'static str> {
        Some(match self {
            Role::Body => "body",
            Role::Name => "name",
            Role::StartTag => "startTag",
            Role::Children => "children",
            Role::EndTag => "endTag",
            Role::Attributes => "attributes",
            Role::Object => "object",
            Role::Property => "property",
            Role::Key => "key",
            Role::Value => "value",
            Role::Expression => "expression",
            Role::Identifiers => "identifiers",
            Role::Declarations => "declarations",
            Role::Declaration => "declaration",
            Role::Context => "context",
            Role::Index => "index",
            Role::Else => "else",
            Role::Pending => "pending",
            Role::Then => "then",
            Role::Catch => "catch",
            Role::Error => "error",
            Role::Id => "id",
            Role::Params => "params",
            Role::Argument => "argument",
            Role::Expressions => "expressions",
            Role::Modifier | Role::OpenTag | Role::CloseTag => return None,
        })
    }
}

bitflags::bitflags! {
    /// The flags of svelte-eslint-parser's nodes, each of the kinds that have it.
    #[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
    pub struct SvelteFlags: u16 {
        /// `selfClosing` of a start tag: `<a />`.
        const SELF_CLOSING = 1 << 0;
        /// `shorthand` of a directive or a style directive: `class:a`, `style:color`.
        const SHORTHAND = 1 << 1;
        /// `boolean` of an attribute: `<input disabled>`.
        const BOOLEAN = 1 << 2;
        /// `elseif` of an if block or an else block.
        const ELSE_IF = 1 << 3;
        /// `awaitThen` of a then block: `{#await p then v}`.
        const AWAIT_THEN = 1 << 4;
        /// `awaitCatch` of a catch block: `{#await p catch e}`.
        const AWAIT_CATCH = 1 << 5;
        /// A script with `context="module"` or `module`.
        const MODULE = 1 << 6;
        /// `intro` and `outro` of a transition: `in:`, `out:`, `transition:`.
        const INTRO = 1 << 7;
        const OUTRO = 1 << 8;
    }
}

/// What code is: what it is parsed as in the program.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum CodeKind {
    Expression,
    /// A binding pattern, with its type annotation: the context of an `{#each}`, the value of a `{:then}`, a `let:`.
    Pattern,
    Identifier,
    /// What is between the parentheses of a snippet.
    Parameters,
    /// The declarator of `{@const a = 1}`.
    Declarator,
    /// A statement: `{let a = 1}`.
    Declaration,
    /// The statements of a script.
    Statements,
    /// A type parameter of `generics`, which the program has in aliases: its name, its constraint and its default.
    TypeParameters,
}

/// The number of a node of a component, from 0 for the `Program`, in the order of the text: the same for each text.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SvelteId(pub u32);

/// The number of a piece of code of a component, in the order of the text.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeId(pub u32);

/// A child of a node.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Child {
    Node(SvelteId),
    Code(CodeId),
    /// Where something is that is no node: [`Role::Modifier`], [`Role::OpenTag`], [`Role::CloseTag`].
    Part(Span),
}

const NONE: u32 = u32::MAX;

/// `kind` of a node of svelte-eslint-parser: of an element, a mustache tag, an await block, a directive or a special directive.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
pub enum SvelteKind {
    /// A node without a `kind`.
    #[default]
    None,
    /// Elements.
    Html,
    Component,
    Special,
    /// Mustache tags: `{a}`, `{@html a}`.
    Text,
    Raw,
    /// Await blocks: `{#await}`, `{#await a then b}`, `{#await a catch b}`.
    Await,
    AwaitThen,
    AwaitCatch,
    /// Directives: `use:`, `animate:`, `bind:`, `class:`, `on:`, `let:`, and `in:`, `out:`, `transition:`.
    Action,
    Animation,
    Binding,
    Class,
    EventHandler,
    Let,
    Transition,
    /// The special directive `this`.
    This,
}

impl SvelteKind {
    /// As svelte-eslint-parser writes it. Empty for [`SvelteKind::None`].
    pub fn name(self) -> &'static str {
        match self {
            SvelteKind::None => "",
            SvelteKind::Html => "html",
            SvelteKind::Component => "component",
            SvelteKind::Special => "special",
            SvelteKind::Text => "text",
            SvelteKind::Raw => "raw",
            SvelteKind::Await => "await",
            SvelteKind::AwaitThen => "await-then",
            SvelteKind::AwaitCatch => "await-catch",
            SvelteKind::Action => "Action",
            SvelteKind::Animation => "Animation",
            SvelteKind::Binding => "Binding",
            SvelteKind::Class => "Class",
            SvelteKind::EventHandler => "EventHandler",
            SvelteKind::Let => "Let",
            SvelteKind::Transition => "Transition",
            SvelteKind::This => "this",
        }
    }
}

/// What a component is to SvelteKit where it is a route: `getSvelteKitFileTypeFromFilePath` of eslint-plugin-svelte.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum KitFileType {
    /// `+page.svelte`
    Page,
    /// `+layout.svelte`
    Layout,
    /// `+error.svelte`
    Error,
}

struct Data {
    tag: SvelteTag,
    kind: SvelteKind,
    flags: SvelteFlags,
    span: Span,
    parent: u32,
    /// Its children: a range of `Component::edges`.
    edges: (u32, u32),
}

#[derive(Copy, Clone)]
struct Edge {
    role: Role,
    child: Child,
}

struct CodeData {
    span: Span,
    kind: CodeKind,
    owner: SvelteId,
    role: Role,
}

/// What eslint-plugin-svelte's `getSvelteContext` says about the file of a component, apart from the runes that the code has:
/// [`File::svelte_runes`]. Its rules run where one of their `meta.conditions` holds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SvelteContext {
    /// The major version of the `svelte/compiler` that eslint-plugin-svelte imports: `"3/4"` for 3 and 4, else `"5"` and so on.
    pub svelte_version: Option<Box<str>>,
    /// `VERSION` of that `svelte/compiler`: the version of its package, `"5.25.0"`. `None` where it has none.
    pub compiler_version: Option<Box<str>>,
    /// `runes` of `svelteFeatures`, of the Svelte configuration or of `<svelte:options>`. `None`: svelte-eslint-parser
    /// looks for runes in the code.
    pub runes: Option<bool>,
    /// The major version of SvelteKit: `"2"`, or `"1.0.0-next"` for a prerelease of 1.
    pub kit_version: Option<Box<str>>,
    /// What the file is to SvelteKit, if it is a route.
    pub kit_file_type: Option<KitFileType>,
}

/// See the [module](self).
pub struct Component {
    text: Box<[u8]>,
    context: SvelteContext,
    nodes: Vec<Data>,
    edges: Vec<Edge>,
    codes: Vec<CodeData>,
    /// The nodes by their tags: for each tag, where its nodes start in `by_tag`, and one more.
    tag_starts: [u32; SvelteTag::COUNT + 1],
    by_tag: Vec<u32>,
    /// A bit for each tag of which there is a node.
    present: u64,
    /// The numbers of `codes`, by where they start.
    codes_by_start: Vec<u32>,
    /// [`Component::values_with`]
    values: std::sync::OnceLock<Box<[Option<Box<[u8]>>]>>,
    /// [`Component::places`]
    line_starts: std::sync::OnceLock<Box<[u32]>>,
}

impl Component {
    /// The text of the component.
    pub fn text(&self) -> &[u8] {
        &self.text
    }

    /// Its lines and columns. Where its lines start is looked for once.
    pub fn places(&self) -> Places<'_> {
        let starts = (self.line_starts).get_or_init(|| Places::starts_of(&self.text).into());
        Places::with_starts(&self.text, std::borrow::Cow::Borrowed(starts))
    }

    /// ESLint's `loc` of `offset`: the line from 1, the column in UTF-16 code units from 0.
    pub fn position(&self, offset: u32) -> crate::span::Position {
        let (line, column) = self.places().position(offset);
        crate::span::Position {
            line,
            column: column.saturating_sub(1),
        }
    }

    pub fn context(&self) -> &SvelteContext {
        &self.context
    }

    pub fn set_context(&mut self, context: SvelteContext) {
        self.context = context;
    }

    fn data(&self, id: SvelteId) -> Option<&Data> {
        self.nodes.get(id.0 as usize)
    }

    /// The nodes of `tag`, in the order of the text.
    pub fn ids_of(&self, tag: SvelteTag) -> impl Iterator<Item = SvelteId> + '_ {
        let (start, end) = (
            self.tag_starts[tag as usize] as usize,
            self.tag_starts[tag as usize + 1] as usize,
        );
        self.by_tag
            .get(start..end)
            .unwrap_or_default()
            .iter()
            .map(|&it| SvelteId(it))
    }

    /// The piece of code that `span` is in. Pieces of code are not in each other.
    pub fn code_at(&self, span: Span) -> Option<CodeId> {
        let index = self.codes_by_start.partition_point(|&it| {
            self.codes
                .get(it as usize)
                .is_some_and(|it| it.span.start <= span.start)
        });
        let id = *self.codes_by_start.get(index.checked_sub(1)?)?;
        let code = self.codes.get(id as usize)?;
        (span.end <= code.span.end).then_some(CodeId(id))
    }

    /// The pieces of code, in the order of the text.
    pub fn codes(&self) -> impl Iterator<Item = (CodeId, Span, CodeKind)> + '_ {
        (self.codes.iter().zip(0..)).map(|(it, at)| (CodeId(at), it.span, it.kind))
    }

    /// Where a piece of code is, of which node it is, and as what.
    pub fn code(&self, id: CodeId) -> Option<(Span, CodeKind, SvelteId, Role)> {
        let it = self.codes.get(id.0 as usize)?;
        Some((it.span, it.kind, it.owner, it.role))
    }

    /// What `make` gives each node, by its number, made the first time that it is asked for: the `value` of a text where it is
    /// not what is written, for the ESTree of `crate::estree`.
    pub(crate) fn values_with(
        &self,
        make: impl FnOnce(&Component) -> Box<[Option<Box<[u8]>>]>,
    ) -> &[Option<Box<[u8]>>] {
        self.values.get_or_init(|| make(self))
    }
}

/// Makes a [`Component`]: each node is opened, given what it has, and closed, in the order of the text.
pub struct Builder {
    component: Component,
    /// The nodes that are open, each with where its children start in `pending`, and the role it has in its parent.
    open: Vec<(SvelteId, usize, Role)>,
    pending: Vec<Edge>,
}

impl Builder {
    /// For the component `text`. It opens the `Program`.
    pub fn new(text: &[u8]) -> Builder {
        let mut builder = Builder {
            component: Component {
                text: text.into(),
                context: SvelteContext::default(),
                nodes: Vec::new(),
                edges: Vec::new(),
                codes: Vec::new(),
                tag_starts: [0; SvelteTag::COUNT + 1],
                by_tag: Vec::new(),
                present: 0,
                codes_by_start: Vec::new(),
                values: std::sync::OnceLock::new(),
                line_starts: std::sync::OnceLock::new(),
            },
            open: Vec::new(),
            pending: Vec::new(),
        };
        builder.open(
            SvelteTag::Program,
            Role::Body,
            Span::new(0, text.len() as u32),
        );
        builder
    }

    /// A node of `tag` at `span`, which is the next child of the node that is open, as `role`. It is open until [`Builder::close`].
    pub fn open(&mut self, tag: SvelteTag, role: Role, span: Span) -> SvelteId {
        let id = SvelteId(self.component.nodes.len() as u32);
        let parent = self.open.last().map_or(NONE, |it| it.0.0);
        self.component.nodes.push(Data {
            tag,
            kind: SvelteKind::None,
            flags: SvelteFlags::empty(),
            span,
            parent,
            edges: (0, 0),
        });
        self.open.push((id, self.pending.len(), role));
        id
    }

    /// A node that has no children.
    pub fn leaf(&mut self, tag: SvelteTag, role: Role, span: Span) -> SvelteId {
        let id = self.open(tag, role, span);
        self.close();
        id
    }

    /// `kind` of the node that is open.
    pub fn kind(&mut self, kind: SvelteKind) {
        if let Some(data) = self.open_data() {
            data.kind = kind;
        }
    }

    pub fn flag(&mut self, flags: SvelteFlags) {
        if let Some(data) = self.open_data() {
            data.flags |= flags;
        }
    }

    fn open_data(&mut self) -> Option<&mut Data> {
        let id = self.open.last()?.0;
        self.component.nodes.get_mut(id.0 as usize)
    }

    /// Code at `span`, which is the next child of the node that is open, as `role`.
    pub fn code(&mut self, role: Role, span: Span, kind: CodeKind) {
        let Some(&(owner, ..)) = self.open.last() else {
            return;
        };
        let id = CodeId(self.component.codes.len() as u32);
        (self.component.codes).push(CodeData {
            span,
            kind,
            owner,
            role,
        });
        self.pending.push(Edge {
            role,
            child: Child::Code(id),
        });
    }

    /// A part at `span` of the node that is open.
    pub fn part(&mut self, role: Role, span: Span) {
        self.pending.push(Edge {
            role,
            child: Child::Part(span),
        });
    }

    /// Closes the node that was opened last.
    pub fn close(&mut self) {
        let Some((id, from, role)) = self.open.pop() else {
            return;
        };
        let start = self.component.edges.len() as u32;
        self.component.edges.extend(self.pending.drain(from..));
        let end = self.component.edges.len() as u32;
        if let Some(data) = self.component.nodes.get_mut(id.0 as usize) {
            data.edges = (start, end);
        }
        if !self.open.is_empty() {
            self.pending.push(Edge {
                role,
                child: Child::Node(id),
            });
        }
    }

    pub fn finish(mut self) -> Component {
        while !self.open.is_empty() {
            self.close();
        }
        let component = &mut self.component;
        let mut counts = [0u32; SvelteTag::COUNT + 1];
        for data in &component.nodes {
            counts[data.tag as usize + 1] += 1;
            component.present |= 1 << data.tag as u32;
        }
        for at in 0..SvelteTag::COUNT {
            counts[at + 1] += counts[at];
        }
        component.tag_starts = counts;
        let mut next = counts;
        component.by_tag = vec![0; component.nodes.len()];
        for (data, id) in component.nodes.iter().zip(0..) {
            let at = &mut next[data.tag as usize];
            if let Some(slot) = component.by_tag.get_mut(*at as usize) {
                *slot = id;
            }
            *at += 1;
        }
        component.codes_by_start = (0..component.codes.len() as u32).collect();
        let codes = &component.codes;
        crate::utils::sort::sort_by_key(&mut component.codes_by_start, |&it| {
            codes.get(it as usize).map_or(0, |it| it.span.start)
        });
        self.component
    }
}

/// How a program is made of a component, besides the code of it: what of the component each scope that the lowering opens
/// stands for. Each program has its own: see the [module](self).
#[derive(Default)]
pub struct Lowered {
    /// Where the node starts in the program whose scope stands for a node of the component, and that node. Sorted.
    scopes: Vec<(u32, SvelteId)>,
}

impl Lowered {
    /// The scope of the node that starts at `at` in the program stands for `owner`: the function of an `{#each}`, a `{#snippet}`,
    /// a `{:then}` or a `let:`, the block of an `{#if}`, an `{:else}` or an element.
    pub fn add_scope(&mut self, at: u32, owner: SvelteId) {
        let index = self.scopes.partition_point(|it| it.0 < at);
        self.scopes.insert(index, (at, owner));
    }

    fn owner_at(&self, at: u32) -> Option<SvelteId> {
        let index = self.scopes.partition_point(|it| it.0 < at);
        self.scopes
            .get(index)
            .filter(|it| it.0 == at)
            .map(|it| it.1)
    }
}

/// A node of the component of a file, as [`Node`] is one of its program.
#[derive(Copy, Clone)]
pub struct SvelteNode<'a> {
    file: &'a File<'a>,
    component: &'a Component,
    id: SvelteId,
}

impl PartialEq for SvelteNode<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for SvelteNode<'_> {}

impl std::fmt::Debug for SvelteNode<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}#{}", self.tag().type_name(), self.id.0)
    }
}

impl<'a> SvelteNode<'a> {
    /// A node is only made with an id of its component.
    fn data(self) -> &'a Data {
        let nodes = &self.component.nodes;
        debug_assert!((self.id.0 as usize) < nodes.len());
        nodes.get(self.id.0 as usize).unwrap_or_else(|| &nodes[0])
    }

    fn edges(self) -> &'a [Edge] {
        let (start, end) = self.data().edges;
        (self.component.edges)
            .get(start as usize..end as usize)
            .unwrap_or_default()
    }

    #[inline]
    pub fn file(self) -> &'a File<'a> {
        self.file
    }

    #[inline]
    pub fn id(self) -> SvelteId {
        self.id
    }

    #[inline]
    pub fn tag(self) -> SvelteTag {
        self.data().tag
    }

    /// `kind` of an element, a mustache tag, an await block, a directive or a special directive. [`SvelteKind::None`] for the
    /// others.
    #[inline]
    pub fn kind(self) -> SvelteKind {
        self.data().kind
    }

    #[inline]
    pub fn has(self, flags: SvelteFlags) -> bool {
        self.data().flags.contains(flags)
    }

    /// Where it is in the component.
    #[inline]
    pub fn span(self) -> Span {
        self.data().span
    }

    /// What is written there.
    pub fn text(self) -> &'a [u8] {
        let span = self.span();
        (self.component.text)
            .get(span.start as usize..span.end as usize)
            .unwrap_or_default()
    }

    /// `None` for the `Program`.
    pub fn parent(self) -> Option<SvelteNode<'a>> {
        let parent = self.data().parent;
        (parent != NONE).then(|| self.with(SvelteId(parent)))
    }

    /// The parent, its parent, and so on.
    pub fn ancestors(self) -> impl Iterator<Item = SvelteNode<'a>> {
        std::iter::successors(self.parent(), |it| it.parent())
    }

    fn with(self, id: SvelteId) -> SvelteNode<'a> {
        SvelteNode { id, ..self }
    }

    /// Its children, nodes, code and parts, each with its role: in the order of the visitor keys, then the parts.
    pub fn children(self) -> impl Iterator<Item = (Role, Child)> + 'a {
        self.edges().iter().map(|it| (it.role, it.child))
    }

    /// The child at `at` of [`SvelteNode::children`].
    pub fn child_at(self, at: usize) -> Option<(Role, Child)> {
        self.edges().get(at).map(|it| (it.role, it.child))
    }

    /// The child nodes that have `role`, in order: one or a list.
    pub fn nodes(self, role: Role) -> impl Iterator<Item = SvelteNode<'a>> + 'a {
        self.edges().iter().filter_map(move |it| match it.child {
            Child::Node(id) if it.role == role => Some(self.with(id)),
            _ => None,
        })
    }

    /// The first child node that has `role`.
    pub fn child(self, role: Role) -> Option<SvelteNode<'a>> {
        self.nodes(role).next()
    }

    /// The code that it has as `role`, of those that are one piece.
    pub fn code(self, role: Role) -> Option<Code<'a>> {
        self.codes(role).next()
    }

    /// The code that it has as `role`, in order.
    pub fn codes(self, role: Role) -> impl Iterator<Item = Code<'a>> + 'a {
        let (file, component) = (self.file, self.component);
        self.edges().iter().filter_map(move |it| match it.child {
            Child::Code(id) if it.role == role => Some(Code {
                file,
                component,
                id,
            }),
            _ => None,
        })
    }

    /// Where the part that has `role` is.
    pub fn part(self, role: Role) -> Option<InComponent> {
        self.parts(role).next()
    }

    pub fn parts(self, role: Role) -> impl Iterator<Item = InComponent> + 'a {
        self.edges().iter().filter_map(move |it| match it.child {
            Child::Part(span) if it.role == role => Some(InComponent(span)),
            _ => None,
        })
    }

    /// The name of an element, an attribute or a directive, as it is written: `name.name` of svelte-eslint-parser, or the code
    /// of the name of a component, of `use:`, `transition:`, `animate:` and of `style:` without a value. Empty for what has none.
    pub fn name(self) -> &'a [u8] {
        let (of, named) = match self.tag() {
            SvelteTag::Directive | SvelteTag::StyleDirective => match self.child(Role::Key) {
                Some(key) => (key, key.child(Role::Name)),
                None => return b"",
            },
            _ => (
                self,
                self.child(Role::Name).or_else(|| self.child(Role::Key)),
            ),
        };
        match named {
            Some(it) if matches!(it.tag(), SvelteTag::Name | SvelteTag::MemberExpressionName) => {
                it.text()
            }
            _ => of.code(Role::Name).map_or(b"", Code::text),
        }
    }
}

impl Spanned for SvelteNode<'_> {
    #[inline]
    fn span(&self) -> Span {
        SvelteNode::span(*self)
    }

    #[inline]
    fn domain(&self) -> Domain {
        Domain::Original
    }

    /// The tree of svelte-eslint-parser is that of the component: a `Program` and its only element can have one range.
    fn nesting(&self) -> Option<u8> {
        let span = self.span();
        let same = self.ancestors().take_while(|it| it.span() == span);
        Some(u8::try_from(same.count()).unwrap_or(u8::MAX))
    }

    #[inline]
    fn svelte_id(&self) -> Option<SvelteId> {
        Some(self.id)
    }
}

/// What is between the `<!--` and the `-->` of `comment`, the text of an HTML comment.
pub fn html_comment_value(comment: &[u8]) -> Option<&[u8]> {
    comment.get(b"<!--".len()..comment.len().saturating_sub(b"-->".len()))
}

/// The names of the type parameters of a `generics` attribute.
pub fn generic_names<'a>(directive: SvelteNode<'a>) -> impl Iterator<Item = GenericName<'a>> + 'a {
    directive.codes(Role::Params).filter_map(|code| {
        let name = code.roots().find_map(|root| match root {
            Root::NameOf(Node::Stmt(statement)) => match statement.kind() {
                crate::ast::StmtKind::TypeAlias(alias) => Some(alias.name()),
                _ => None,
            },
            _ => None,
        })?;
        // The alias is written as the parameter is: its name has the length that it is written with, escapes and all.
        let parameter = code.span();
        Some(GenericName {
            span: Span::new(parameter.start, parameter.start + name.span().len()),
            name: name.name().bytes(),
            parameter,
        })
    })
}

/// The name of a type parameter of `generics`: the `Identifier` of ESLint's tree in its `TSTypeParameter`, in the component.
#[derive(Copy, Clone, Debug)]
pub struct GenericName<'a> {
    pub span: Span,
    /// The name, which the program has as that of an alias.
    pub name: &'a [u8],
    parameter: Span,
}

impl Spanned for GenericName<'_> {
    #[inline]
    fn span(&self) -> Span {
        self.span
    }

    #[inline]
    fn domain(&self) -> Domain {
        Domain::Original
    }

    /// The `TSTypeParameter` has the range of its name where it has neither a constraint nor a default.
    fn nesting(&self) -> Option<u8> {
        Some(u8::from(self.parameter == self.span))
    }
}

/// A range of a component that is no node, for a report or a fix there: in the places of the component.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct InComponent(pub Span);

impl Spanned for InComponent {
    #[inline]
    fn span(&self) -> Span {
        self.0
    }

    #[inline]
    fn domain(&self) -> Domain {
        Domain::Original
    }
}

/// A piece of code of a component: an expression, a pattern, a declaration, the statements of a script.
#[derive(Copy, Clone)]
pub struct Code<'a> {
    file: &'a File<'a>,
    component: &'a Component,
    id: CodeId,
}

impl<'a> Code<'a> {
    #[inline]
    pub fn id(self) -> CodeId {
        self.id
    }

    /// Where it is in the component.
    pub fn span(self) -> Span {
        self.component
            .code(self.id)
            .map_or_else(Span::default, |it| it.0)
    }

    pub fn kind(self) -> CodeKind {
        self.component
            .code(self.id)
            .map_or(CodeKind::Expression, |it| it.1)
    }

    pub fn text(self) -> &'a [u8] {
        let span = self.span();
        (self.component.text)
            .get(span.start as usize..span.end as usize)
            .unwrap_or_default()
    }

    /// The node of the program of the file that it is: [`File::svelte_code`].
    pub fn node(self) -> Option<Node<'a>> {
        self.file.svelte_code(self.id)
    }

    /// What it is in the program of the file, in order: [`File::svelte_code_roots`].
    pub fn roots(self) -> impl Iterator<Item = Root<'a>> + 'a {
        self.file.svelte_code_roots(self.id)
    }
}

/// What a piece of code of a component is in a program: a node of it, or the name of a node, which is no node of its own (of a
/// function, a class, a type alias, a type parameter).
#[derive(Copy, Clone, Debug)]
pub enum Root<'a> {
    Node(Node<'a>),
    NameOf(Node<'a>),
}

impl<'a> Root<'a> {
    /// Where it is in the program: the node, or its name.
    pub fn span(self) -> Span {
        match self {
            Root::Node(node) => node.span(),
            Root::NameOf(node) => name_span(node).unwrap_or_else(|| node.span()),
        }
    }

    pub fn node(self) -> Node<'a> {
        match self {
            Root::Node(node) | Root::NameOf(node) => node,
        }
    }
}

impl Spanned for Code<'_> {
    #[inline]
    fn span(&self) -> Span {
        Code::span(*self)
    }

    #[inline]
    fn domain(&self) -> Domain {
        Domain::Original
    }
}

/// What a variable is to the component, where a node of it declares the variable: [`File::svelte_binding`].
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Binding<'a> {
    /// What the scope that declares it stands for: [`File::svelte_scope_owner`]. `None` for the name of a snippet, which the
    /// scope around the snippet declares.
    pub scope_owner: Option<SvelteNode<'a>>,
    /// The node whose code declares it, as svelte-eslint-parser has it as the `node` of the definition: the `{#each}`, the
    /// snippet, the `{:then}`, the `{:catch}`, the `let:` directive.
    pub node: SvelteNode<'a>,
    /// As what the node has that code: [`Role::Context`] and [`Role::Index`] of an `{#each}`, [`Role::Params`] and [`Role::Id`]
    /// of a snippet, [`Role::Value`] of a `{:then}`, [`Role::Error`] of a `{:catch}`, [`Role::Expression`] of a `let:`.
    pub role: Role,
}

impl<'a> File<'a> {
    /// The text at `span` of what `domain` says: [`File::slice`], or of the component.
    pub fn slice_in(&self, domain: Domain, span: Span) -> &'a [u8] {
        match (domain, self.svelte()) {
            (Domain::Original, Some(component)) => {
                component.text.get(span.range()).unwrap_or_default()
            }
            _ => self.slice(span),
        }
    }

    /// The component that the file is the program of, and how it is made of it. Set before anything is asked of the file.
    pub fn set_svelte(&self, component: &'a Component, lowered: &'a Lowered) {
        self.svelte.set(Some((component, lowered)));
    }

    /// The component that the file is the program of: see the [module](self).
    #[inline]
    pub fn svelte(&self) -> Option<&'a Component> {
        self.svelte.get().map(|it| it.0)
    }

    pub fn svelte_node(&'a self, id: SvelteId) -> Option<SvelteNode<'a>> {
        let component = self.svelte()?;
        component.data(id)?;
        Some(SvelteNode {
            file: self,
            component,
            id,
        })
    }

    /// See [`SvelteContext`].
    pub fn svelte_context(&self) -> Option<&'a SvelteContext> {
        self.svelte().map(Component::context)
    }

    /// `svelteParseContext.runes` of svelte-eslint-parser's services: [`SvelteContext::runes`], or else whether an `Identifier`
    /// of ESLint's tree of the component is the name of a rune (`hasRunesSymbol`), also a type parameter of `generics`. `None`
    /// where Svelte has no runes, before 5.
    pub fn svelte_runes(&'a self) -> Option<bool> {
        let context = self.svelte_context()?;
        if matches!(context.svelte_version.as_deref(), None | Some("3/4")) {
            return None;
        }
        Some(
            context
                .runes
                .unwrap_or_else(|| *self.svelte_has_rune.get_or_init(|| self.has_rune())),
        )
    }

    /// `hasRunesSymbol` of svelte-eslint-parser.
    fn has_rune(&'a self) -> bool {
        if !self.mentions_any(&RUNES) {
            return false;
        }
        let is_rune = |name: &[u8]| RUNES.iter().any(|it| it.as_bytes() == name);
        let directives = self.svelte_nodes_of(SvelteTag::GenericsDirective);
        let mut has_rune = directives
            .flat_map(generic_names)
            .any(|it| is_rune(it.name));
        self.every_node_of(identifiers::owners(), &mut |node, _| {
            if !has_rune {
                identifiers::identifiers_of(node, |it| has_rune |= is_rune(it.name));
            }
        });
        has_rune
    }

    /// The `Program` of the component.
    pub fn svelte_root(&'a self) -> Option<SvelteNode<'a>> {
        self.svelte_node(SvelteId(0))
    }

    /// The nodes of the component of `tag`, in the order of the text.
    pub fn svelte_nodes_of(&'a self, tag: SvelteTag) -> impl Iterator<Item = SvelteNode<'a>> + 'a {
        let component = self.svelte();
        (component.into_iter()).flat_map(move |component| {
            (component.ids_of(tag)).map(move |id| SvelteNode {
                file: self,
                component,
                id,
            })
        })
    }

    /// The bits of the tags of which the component has nodes.
    #[inline]
    pub(crate) fn svelte_tags_present(&self) -> u64 {
        self.svelte().map_or(0, |it| it.present)
    }

    /// The node of the program that the code `id` of the component is, if it is one node: [`File::svelte_code_roots`].
    pub fn svelte_code(&'a self, id: CodeId) -> Option<Node<'a>> {
        let mut roots = self.svelte_code_roots(id);
        match (roots.next(), roots.next()) {
            (Some(Root::Node(node)), None) => Some(node),
            _ => None,
        }
    }

    /// What the code `id` of the component is in the program, in the order of the program: the outermost nodes that are inside
    /// where the program has it as it is written, or else where it copies it (a `let:`, the parameters of `generics`), and the
    /// names that are there of nodes that are not. One node for an expression; a statement each for a script, a parameter each
    /// for the parameters of a snippet, the name of the function for the name of a snippet. Hidden nodes are taken where the
    /// program copies code. The links are made the first time that one is asked for.
    pub fn svelte_code_roots(&'a self, id: CodeId) -> impl Iterator<Item = Root<'a>> + 'a {
        self.svelte_code_links(id)
            .iter()
            .map(move |&(packed, is_name)| match is_name {
                true => Root::NameOf(packed.unpack(self)),
                false => Root::Node(packed.unpack(self)),
            })
    }

    /// The root at `at` of [`File::svelte_code_roots`].
    pub fn svelte_code_root(&'a self, id: CodeId, at: usize) -> Option<Root<'a>> {
        let &(packed, is_name) = self.svelte_code_links(id).get(at)?;
        Some(match is_name {
            true => Root::NameOf(packed.unpack(self)),
            false => Root::Node(packed.unpack(self)),
        })
    }

    fn svelte_code_links(&'a self, id: CodeId) -> &'a [(Packed, bool)] {
        let links = self.svelte_links.get_or_init(|| {
            let (Some(component), Some(view)) = (self.svelte(), self.view()) else {
                return Box::default();
            };
            let roots_of = |code: &CodeData| {
                let mut roots = Vec::new();
                for pieces in view.pieces_in_program(code.span) {
                    for piece in pieces {
                        roots_in(Node::File(self), piece, &mut roots);
                    }
                    if !roots.is_empty() {
                        break;
                    }
                }
                roots.into_boxed_slice()
            };
            component.codes.iter().map(roots_of).collect()
        });
        links.get(id.0 as usize).map_or(&[][..], |it| &it[..])
    }

    /// The node of the component whose code `node` of the program is in, and the code: the innermost, by where `node` is in the
    /// component. `None` for what the lowering makes up.
    pub fn svelte_owner(&'a self, node: Node<'a>) -> Option<(SvelteNode<'a>, Code<'a>)> {
        let (component, view) = (self.svelte()?, self.view()?);
        let span = node.span();
        let start = view.in_file(span.start);
        let code = component.code_at(Span::new(start, start + span.len()))?;
        let (_, _, owner, _) = component.code(code)?;
        Some((
            self.svelte_node(owner)?,
            Code {
                file: self,
                component,
                id: code,
            },
        ))
    }

    /// The node of the component that `scope` stands for, if the lowering made it: the `{#each}`, `{#snippet}`, `{:then}`,
    /// `{:catch}`, `{:else}`, `{#if}`, `{#key}` or element whose code is in it, as svelte-eslint-parser has it as `scope.block`.
    pub fn svelte_scope_owner(&'a self, scope: Scope<'a>) -> Option<SvelteNode<'a>> {
        let (_, lowered) = self.svelte.get()?;
        self.svelte_node(lowered.owner_at(scope.span().start)?)
    }

    /// What `symbol` is to the node of the component that declares it, if a scope of the lowering declares it, or it is the name
    /// of a snippet.
    pub fn svelte_binding(&'a self, symbol: Symbol<'a>) -> Option<Binding<'a>> {
        let component = self.svelte()?;
        let view = self.view()?;
        let name = symbol.declarations().find_map(|it| it.name_span())?;
        let start = view.in_file(name.start);
        let code = component.code_at(Span::new(start, start + name.len()))?;
        let (_, _, node, role) = component.code(code)?;
        let node = self.svelte_node(node)?;
        let scope_owner = self.svelte_scope_owner(symbol.scope());
        // The name of a snippet is declared around it.
        (scope_owner.is_some() || role == Role::Id).then_some(Binding {
            scope_owner,
            node,
            role,
        })
    }

    /// The outermost node of the program at `span`, of those that rules see.
    pub fn node_with_span(&'a self, span: Span) -> Option<Node<'a>> {
        let mut at = Node::File(self);
        loop {
            let mut inner = None;
            at.for_each_child_near(span.start, |child| {
                let it = child.span();
                if inner.is_none() && it.start <= span.start && span.end <= it.end {
                    inner = Some(child);
                }
            });
            at = inner?;
            if at.span() == span {
                return Some(at);
            }
        }
    }
}

/// [`Root`]s of each piece of code of a component, linked once per file: the node, and whether it is its name.
pub(crate) type Links = Box<[Box<[(Packed, bool)]>]>;

/// Adds to `roots` what of the program at `span` is in `node`: each child inside it, and the name of each that only overlaps it
/// where that is inside it. Of the children that the view hides, those that it copies from the file.
fn roots_in<'a>(node: Node<'a>, span: Span, roots: &mut Vec<(Packed, bool)>) {
    let view = node.file().view();
    node.for_each_child_with_hidden(|child| {
        let it = child.span();
        let is_inside = span.start <= it.start && it.end <= span.end;
        let is_seen = !child.is_hidden() || view.is_some_and(|view| view.is_copy(it.start));
        if is_inside && is_seen {
            roots.push((child.packed(), false));
        } else if it.start < span.end && span.start < it.end {
            if let Some(name) = name_span(child)
                && span.start <= name.start
                && name.end <= span.end
            {
                roots.push((child.packed(), true));
            }
            roots_in(child, span, roots);
        }
    });
}

/// Where the name of `node` is, if it is no node of its own.
fn name_span(node: Node<'_>) -> Option<Span> {
    match node {
        Node::Func(it) => Some(it.name()?.span()),
        Node::Class(it) => Some(it.name()?.span()),
        Node::TypeParam(it) => Some(it.name().span()),
        Node::Stmt(it) => match it.kind() {
            crate::ast::StmtKind::TypeAlias(alias) => Some(alias.name().span()),
            _ => None,
        },
        _ => None,
    }
}
