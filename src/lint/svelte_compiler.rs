//! What a rule sees of the Svelte compiler that the project has installed: eslint-plugin-svelte's `getSvelteCompileWarnings`.
//! The compiler and what transforms a component before it are JavaScript, which whoever lints the files runs, where the
//! configuration has loaded eslint-plugin-svelte: [`File::svelte_compiler`].
//!
//! Ports parts of eslint-plugin-svelte, Copyright (c) 2021 Yosuke Ota, under the MIT License: see LICENSE.md.

use crate::ast::File;
use crate::options::Json;

/// What `svelte/compiler` says about a component.
pub enum Compiled {
    /// `{ kind, version, stripped, warnings }`, as `compileSvelte` in `worker/svelte.js` answers.
    Answer(Json),
    /// There is no `svelte/compiler` where eslint-plugin-svelte would import it from.
    NotInstalled,
    /// The realm failed, with what it says.
    Failed(Vec<u8>),
}

pub trait SvelteCompiler: Sync {
    /// `request`: JSON, as `compileSvelte` reads it. `text`: the component, without a byte order mark.
    fn compile(&self, request: &[u8], text: &[u8]) -> Compiled;
}

/// The compiler, for one component.
#[derive(Copy, Clone)]
pub struct Compiler<'a> {
    pub compiles: &'a dyn SvelteCompiler,
    /// The module of eslint-plugin-svelte that the configuration has loaded.
    pub plugin: &'a [u8],
    /// ESLint's `filename`, absolute.
    pub filename: &'a [u8],
    /// JSON: `compilerOptions.experimental.async` of the Svelte configuration, or `null`.
    pub experimental_async: &'a [u8],
    /// JSON: `project`, `projectService`, `tsconfigRootDir`, `extraFileExtensions` and `projectFolderIgnoreList` of the parser
    /// options, from which typescript-eslint makes the program whose `target` TypeScript is compiled to, or `null` where the
    /// parser of the scripts makes none.
    pub program: &'a [u8],
}

impl<'a> File<'a> {
    /// `None` where nobody provides one.
    #[inline]
    pub fn svelte_compiler(&self) -> Option<Compiler<'a>> {
        self.svelte_compiler.get()
    }

    pub fn set_svelte_compiler(&self, compiler: &Compiler<'a>) {
        self.svelte_compiler.set(Some(*compiler));
    }
}
