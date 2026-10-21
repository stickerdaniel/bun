use bun_lint::ast::svelte::variables::SvelteVariable;
use bun_lint::ast::svelte::{Role, SvelteNode, SvelteTag};
use bun_lint::prelude::*;

/// `findVariable` of eslint-plugin-svelte (`ast-utils.ts`): what the identifier `e` names where it is written, and for `$x`
/// that names nothing, what `x` names: svelte-eslint-parser has no variable of a store's `$x`.
pub(crate) fn find_variable<'a>(e: Expr<'a>) -> Option<SvelteVariable<'a>> {
    let (file, name) = (e.file(), e.as_ident()?);
    let scope = Node::Expr(e).scope();
    if let Some(found) = file.svelte_find_variable(scope, name) {
        return Some(found);
    }
    let rest = std::str::from_utf8(name.bytes().strip_prefix(b"$")?).ok()?;
    file.svelte_find_variable(scope, file.name_of(rest))
}

/// The node of `tag` of the component that has `e` as its code of `role`: `node.parent` of svelte-eslint-parser, where that
/// is no node of the program.
pub(crate) fn owner_as<'a>(e: Expr<'a>, tag: SvelteTag, role: Role) -> Option<SvelteNode<'a>> {
    let (owner, code) = e.file().svelte_owner(Node::Expr(e))?;
    let is_it = owner.tag() == tag
        && owner.code(role).is_some_and(|it| it.id() == code.id())
        && code.node() == Some(Node::Expr(e));
    is_it.then_some(owner)
}
