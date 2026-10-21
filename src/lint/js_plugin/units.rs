//! Where things are for the program, which counts in UTF-16 code units of the text that it is given, without the byte order
//! mark.
//!
//! That text is the file's, or for a component of Svelte the component's: rules see the ESTree of svelte-eslint-parser, with the
//! places of the component ([`crate::estree`]'s `svelte.rs`). The nodes, tokens and references that the program of the component
//! has are where its [view](View) puts them in the component.

use crate::ast::File;
use crate::ast::view::View;
use bun_core::strings::Utf16OffsetTable;

pub(super) struct Units<'v> {
    table: Utf16OffsetTable,
    view: Option<&'v View>,
}

impl<'v> Units<'v> {
    /// For `file`, whose text the program is given, or the text of the component that it is the program of.
    pub(super) fn of<'a: 'v>(file: &'a File<'a>) -> Units<'v> {
        match (file.svelte(), file.view()) {
            (Some(component), Some(view)) => Units {
                table: Utf16OffsetTable::without_bom(component.text()),
                view: Some(view),
            },
            _ => Units {
                table: Utf16OffsetTable::without_bom(file.text()),
                view: None,
            },
        }
    }

    /// The text is that of a component.
    #[inline]
    pub(super) fn is_of_component(&self) -> bool {
        self.view.is_some()
    }

    /// Where the byte at `offset` of the file is: where a node, a token or a comment starts.
    #[inline]
    pub(super) fn to_utf16(&self, offset: u32) -> u32 {
        match self.view {
            None => self.table.to_utf16(offset),
            Some(view) => self.table.to_utf16(view.in_file(offset)),
        }
    }

    /// Where something that starts at `start` of the file ends, at `end`.
    #[inline]
    pub(super) fn end_to_utf16(&self, start: u32, end: u32) -> u32 {
        match self.view {
            None => self.table.to_utf16(end),
            Some(_) if end <= start => self.to_utf16(start),
            // The last byte that is in it, which is where it is written: what follows can be glue.
            Some(view) => self.table.to_utf16(view.in_file(end - 1) + 1),
        }
    }

    /// Where the byte at `offset` of the text that the program is given is.
    #[inline]
    pub(super) fn of_text_to_utf16(&self, offset: u32) -> u32 {
        self.table.to_utf16(offset)
    }

    /// The offset in bytes in the text that the program is given.
    #[inline]
    pub(super) fn to_bytes(&self, units: u32) -> u32 {
        self.table.to_bytes(units)
    }
}
