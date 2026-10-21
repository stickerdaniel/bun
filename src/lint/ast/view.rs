//! What rules see of a program that a file of another language is lowered to: a Svelte component, as svelte-eslint-parser
//! presents it.
//!
//! The program has every byte of the component once and in order, as code or in block comments of markup, and code that the
//! lowering makes up around it: glue. A line of the program is the line of the component. The binder, the scopes and the
//! references see all of it. Rules see less:
//! - A node that starts in glue is hidden, and its children take its place: the call of the helper around an expression of
//!   the markup, the callback of an `{#each}`, the function of a `{#snippet}`. Their children have the nearest node that is
//!   not hidden as their parent, the file for an expression of the markup.
//! - A node that svelte-eslint-parser has as a node of its own is no node of the kind that it is here: `$: x = 1` is no
//!   labeled statement. It is still the parent of what is in it.
//! - Glue is no token, and the comments of glue are no comments. The markup is tokens, as svelte-eslint-parser makes them.
//! - The references are repaired the way svelte-eslint-parser repairs them: see [`Adjustment`].

use crate::span::Span;
use crate::tokens::{RawToken, TokenKind};

/// What is made of a part of the program.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    /// It is the bytes of the file at `from` and on.
    Original,
    /// It is made up, where the file is at `from`.
    Glue,
    /// It is made up as a copy of the bytes of the file at `from` and on, with a space for each byte of a line break.
    Copy,
    /// It is made up in the place of as many bytes of the file at `from` and on, which rules read: the `/` of a `*/` in a line
    /// comment that glue holds in a block comment.
    StandIn,
}

/// A part of the program that is all of one [`Piece`].
#[derive(Copy, Clone, Debug)]
pub struct Segment {
    /// Where it starts in the program.
    pub at: u32,
    pub len: u32,
    pub piece: Piece,
    pub from: u32,
}

impl Segment {
    #[inline]
    pub fn end(&self) -> u32 {
        self.at + self.len
    }

    /// Where the byte at `offset` of the program, which is in it, is in the file.
    #[inline]
    pub fn place_of(&self, offset: u32) -> u32 {
        match self.piece {
            Piece::Glue => self.from,
            Piece::Original | Piece::Copy | Piece::StandIn => self.from + (offset - self.at),
        }
    }
}

/// A repair of the references that svelte-eslint-parser makes once the scopes are analyzed (`analyze-scope.ts`).
#[derive(Copy, Clone, Debug)]
pub enum Adjustment {
    /// The variable whose first declaration starts at `at` is read or written there as well, where nothing is written: an
    /// exported prop, a `$bindable()` prop, a snippet that is given to a component. The reference is not one of a value.
    Add { at: u32, read: bool, write: bool },
    /// The reference at `at` writes as well as reads, though nothing assigns there: the name that `bind:` binds.
    ReadWrite { at: u32 },
    /// The reference at `at` resolves, but its variable does not have it: what `$: x = ..` assigns.
    Hide { at: u32 },
    /// The name at `at` declares nothing: a snippet that is given to a component and named nowhere else
    /// (`removeIdentifierVariable`).
    Undeclare { at: u32 },
}

/// See the [module](self).
pub struct View {
    segments: Vec<Segment>,
    /// The file.
    original: Box<[u8]>,
    /// Where glue starts in which a node is seen: the `const ` of `{@const x = 1}`, whose declaration svelte-eslint-parser has.
    /// Sorted.
    shown: Vec<u32>,
    /// Where nodes start that are of another kind for svelte-eslint-parser: the `$:` of a reactive statement. Sorted.
    retyped: Vec<u32>,
    /// From here on, everything is hidden: what the lowering adds at the end.
    trailer: u32,
    /// The tokens of the markup. Sorted.
    tokens: Vec<RawToken>,
    /// Line comments that end a script, which glue holds in a block comment.
    line_comments: Vec<Span>,
    adjustments: Vec<Adjustment>,
    /// Where the names of [`Adjustment::Undeclare`] are. Sorted.
    undeclared: Vec<u32>,
    /// Whether a segment is a [`Piece::StandIn`].
    has_stand_ins: bool,
}

impl View {
    /// Of the program that `segments` make of the file `original`.
    pub fn new(original: &[u8], segments: Vec<Segment>) -> View {
        View {
            trailer: segments.last().map_or(0, Segment::end),
            has_stand_ins: segments.iter().any(|it| it.piece == Piece::StandIn),
            segments,
            original: original.into(),
            shown: Vec::new(),
            retyped: Vec::new(),
            tokens: Vec::new(),
            line_comments: Vec::new(),
            adjustments: Vec::new(),
            undeclared: Vec::new(),
        }
    }

    /// A node that starts in the glue at `at` is seen.
    pub fn show_at(&mut self, at: u32) {
        insert_sorted(&mut self.shown, at);
    }

    /// A node that starts at `at` is of another kind for svelte-eslint-parser: no listener is called with it, and lists leave
    /// it out, but what is in it has it as its parent.
    pub fn retype_at(&mut self, at: u32) {
        insert_sorted(&mut self.retyped, at);
    }

    /// Everything from `at` on is hidden.
    pub fn hide_from(&mut self, at: u32) {
        self.trailer = self.trailer.min(at);
    }

    /// A token of the markup at `span`.
    pub fn add_token(&mut self, span: Span, kind: TokenKind) {
        let token = RawToken {
            start: span.start,
            end: span.end,
            kind,
        };
        let at = self.tokens.partition_point(|it| it.start < span.start);
        self.tokens.insert(at, token);
    }

    /// The line comment at `span` ends a script, and glue holds it.
    pub fn add_line_comment(&mut self, span: Span) {
        self.line_comments.push(span);
    }

    pub fn adjust(&mut self, adjustment: Adjustment) {
        if let Adjustment::Undeclare { at } = adjustment {
            insert_sorted(&mut self.undeclared, at);
        }
        self.adjustments.push(adjustment);
    }

    pub fn adjustments(&self) -> &[Adjustment] {
        &self.adjustments
    }

    /// Whether the name at `at` declares nothing: [`Adjustment::Undeclare`].
    pub(crate) fn undeclares(&self, at: u32) -> bool {
        self.undeclared.binary_search(&at).is_ok()
    }

    fn segment_at(&self, offset: u32) -> Option<&Segment> {
        let index = self.segments.partition_point(|it| it.end() <= offset);
        self.segments.get(index)
    }

    fn piece_at(&self, offset: u32) -> Option<Piece> {
        self.segment_at(offset).map(|it| it.piece)
    }

    /// Whether a node that starts at `start` is hidden from rules, and its children take its place.
    pub fn hides(&self, start: u32) -> bool {
        start >= self.trailer
            || (self.piece_at(start) == Some(Piece::Glue)
                && self.shown.binary_search(&start).is_err())
    }

    /// Whether no listener is called with a node that starts at `start`, and lists leave it out: it is hidden, or of
    /// another kind.
    pub(crate) fn leaves_out(&self, start: u32) -> bool {
        self.hides(start) || self.is_retyped(start)
    }

    /// Whether a node that starts at `start` is of another kind for svelte-eslint-parser: [`View::retype_at`].
    pub(crate) fn is_retyped(&self, start: u32) -> bool {
        self.retyped.binary_search(&start).is_ok()
    }

    /// What rules read at `span` where a [`Piece::StandIn`] is in it: the bytes of the file. `None`: the program, as there is no
    /// stand-in, or glue.
    pub(crate) fn text_of(&self, span: Span) -> Option<&[u8]> {
        if !self.has_stand_ins || span.is_empty() {
            return None;
        }
        let first = self.segments.partition_point(|it| it.end() <= span.start);
        let segments = self
            .segments
            .get(first..)?
            .iter()
            .take_while(|it| it.at < span.end);
        let mut has_stand_in = false;
        for segment in segments {
            match segment.piece {
                Piece::Original => {}
                Piece::StandIn => has_stand_in = true,
                Piece::Glue | Piece::Copy => return None,
            }
        }
        let start = self.segment_at(span.start)?.place_of(span.start);
        let end = start.checked_add(span.len())?;
        self.original
            .get(start as usize..end as usize)
            .filter(|_| has_stand_in)
    }

    /// Where the byte at `offset` of the file is in the program: [`in_program`].
    pub fn in_program(&self, offset: u32) -> u32 {
        in_program(&self.segments, offset)
    }

    /// Where the program has the pieces of the code at `span` of the file: those that are written there, and those that are
    /// copied, each the part of `span` that one segment has, in the order of the program.
    pub(crate) fn pieces_in_program(&self, span: Span) -> [Vec<Span>; 2] {
        [Piece::Original, Piece::Copy].map(|piece| {
            (self.segments.iter())
                .filter(|it| it.piece == piece)
                .filter_map(|it| {
                    let start = span.start.max(it.from);
                    let end = span.end.min(it.from + it.len);
                    let at = |offset: u32| it.at + (offset - it.from);
                    (start < end).then(|| Span::new(at(start), at(end)))
                })
                .collect()
        })
    }

    /// Whether the byte at `offset` of the program is a copy of code of the file.
    pub(crate) fn is_copy(&self, offset: u32) -> bool {
        self.piece_at(offset) == Some(Piece::Copy)
    }

    /// Where the byte at `offset` of the program is in the file. A copy is where it is copied from, glue where the file is.
    pub fn in_file(&self, offset: u32) -> u32 {
        self.segment_at(offset)
            .map_or(self.original.len() as u32, |it| it.place_of(offset))
    }

    /// Whether the byte at `offset` is glue.
    pub(crate) fn is_glue(&self, offset: u32) -> bool {
        self.piece_at(offset) == Some(Piece::Glue)
    }

    /// The tokens that rules see, of `scanned`: those of what is written as code, and those of the markup.
    pub(crate) fn tokens(&self, scanned: Vec<RawToken>) -> Vec<RawToken> {
        let written = scanned.into_iter().filter(|it| {
            it.start < self.trailer && self.piece_at(it.start) == Some(Piece::Original)
        });
        merge(written, &self.tokens)
    }

    /// The tokens of `scanned` that are in copies of code of the file.
    pub(crate) fn copies(&self, scanned: &[RawToken]) -> Vec<RawToken> {
        let copied = scanned
            .iter()
            .filter(|it| it.start < self.trailer && self.is_copy(it.start));
        copied.copied().collect()
    }

    /// The comments that rules see, of `scanned`: none that glue opens, and the line comments that end scripts.
    pub(crate) fn comments(&self, scanned: Vec<RawToken>) -> Vec<RawToken> {
        let written = scanned.into_iter().filter(|it| {
            it.start < self.trailer && self.piece_at(it.start) == Some(Piece::Original)
        });
        let ending = (self.line_comments.iter()).map(|it| RawToken {
            start: it.start,
            end: it.end,
            kind: TokenKind::Line,
        });
        merge(written, &ending.collect::<Vec<_>>())
    }
}

/// Where the byte at `offset` of the file is in the program that `segments` make of it: in the segment that is written as it
/// is and has it, or else the first one that ends behind it. The end of the program, if none does. A program can have what
/// is written in another order than the file: that in which types are checked has the scripts first.
pub fn in_program(segments: &[Segment], offset: u32) -> u32 {
    let mut written = segments.iter().filter(|it| it.piece == Piece::Original);
    let has = |it: &&Segment| it.from <= offset && offset < it.from + it.len;
    match written.clone().find(has) {
        Some(segment) => segment.at + (offset - segment.from),
        None => match written.find(|it| offset < it.from + it.len) {
            Some(segment) => segment.at + offset.saturating_sub(segment.from),
            None => segments.last().map_or(0, Segment::end),
        },
    }
}

fn insert_sorted(list: &mut Vec<u32>, at: u32) {
    if let Err(index) = list.binary_search(&at) {
        list.insert(index, at);
    }
}

/// `a` and `b`, which are each in order, in order.
fn merge(a: impl Iterator<Item = RawToken>, b: &[RawToken]) -> Vec<RawToken> {
    let mut out: Vec<RawToken> = Vec::with_capacity(b.len());
    let mut rest = b.iter().copied().peekable();
    for token in a {
        while let Some(before) = rest.next_if(|it| it.start < token.start) {
            out.push(before);
        }
        out.push(token);
    }
    out.extend(rest);
    out
}
