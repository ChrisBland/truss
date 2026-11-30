// Copyright Bret Taylor

//! Independently specified inline AArch64 channel operations.

use std::fmt::Write;

use crate::ir::Element;

use super::InlineChannel;

impl InlineChannel {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Send(_) => "try_send",
            Self::Receive(_) => "try_receive",
            Self::RequestClose => "request_receiver_close",
            Self::CloseSender => "close_sender",
        }
    }
}

pub(super) fn template(source: &mut String, operation: InlineChannel) -> Result<(), String> {
    source.push_str("ldr x10, [sp], #16\nldr x9, [sp], #16\n");
    match operation {
        InlineChannel::Send(element) => send(source, Layout::check(element)?),
        InlineChannel::Receive(element) => receive(source, Layout::check(element)?),
        InlineChannel::RequestClose | InlineChannel::CloseSender => {
            let flag = if operation == InlineChannel::CloseSender {
                16
            } else {
                24
            };
            writeln!(source, "movz x13, #1\nadd x8, x9, #{flag}\nstlr x13, [x8]").unwrap();
        }
    }
    Ok(())
}

struct Layout {
    stride: usize,
    words: usize,
    access: usize,
}

impl Layout {
    fn check(element: Element) -> Result<Self, String> {
        let stride = element.bytes().ok_or("invalid approved channel stride")?;
        let words = element.ty().words();
        let access = match element {
            Element::Unsigned(_) | Element::Signed(_) => stride,
            _ => 8,
        };
        if words == 0 || words * access != stride {
            return Err("invalid approved channel payload layout".into());
        }
        Ok(Self {
            stride,
            words,
            access,
        })
    }

    fn address(&self, source: &mut String) {
        writeln!(
            source,
            "movz x8, #{}\nmul x11, x11, x8\nadd x11, x9, x11\nadd x11, x11, #32",
            self.stride
        )
        .unwrap();
    }

    // Every scalar access has its exact element size. Aggregates copy
    // consecutive ABI words at offsets 0, 8, ... through one full slot.
    fn access(&self, source: &mut String, load: bool, word: usize, register: usize) {
        let instruction = if load { "ldr" } else { "str" };
        let (suffix, register_size) = match self.access {
            1 => ("b", "w"),
            2 => ("h", "w"),
            4 => ("", "w"),
            8 => ("", "x"),
            _ => unreachable!("approved channel access width"),
        };
        let offset = word * self.access;
        writeln!(
            source,
            "{instruction}{suffix} {register_size}{register}, [x11, #{offset}]"
        )
        .unwrap();
    }
}

fn next_index(source: &mut String) {
    source.push_str("add x12, x11, #1\ncmp x12, x10\ncsel x12, xzr, x12, eq\n");
}

fn push_zeros(source: &mut String, words: usize) {
    for _ in 0..words {
        source.push_str("str xzr, [sp, #-16]!\n");
    }
}

fn send(source: &mut String, payload: Layout) {
    source.push_str("add x13, x9, #24\nldar x13, [x13]\ncbnz x13, Lclosed\nldr x11, [x9, #8]\n");
    next_index(source);
    source.push_str("ldar x13, [x9]\ncmp x12, x13\nb.eq Lfull\n");
    payload.address(source);
    for word in 0..payload.words {
        writeln!(source, "ldr x8, [sp, #{}]", 16 * (payload.words - 1 - word)).unwrap();
        payload.access(source, false, word, 8);
    }
    source.push_str("add x8, x9, #8\nstlr x12, [x8]\n");
    writeln!(source, "add sp, sp, #{}", 16 * payload.words).unwrap();
    push_zeros(source, payload.words + 1);
    source.push_str("cbz xzr, Ldone\nLclosed:\nmovz x15, #2\ncbz xzr, Lreject\nLfull:\nmovz x15, #1\nLreject:\n");
    for word in (0..payload.words).rev() {
        writeln!(source, "ldr x{word}, [sp], #16").unwrap();
    }
    source.push_str("str x15, [sp, #-16]!\n");
    for word in 0..payload.words {
        writeln!(source, "str x{word}, [sp, #-16]!").unwrap();
    }
    source.push_str("Ldone:\n");
}

fn receive(source: &mut String, payload: Layout) {
    source.push_str(
        "add x14, x9, #16\nldar x14, [x14]\nadd x13, x9, #8\nldar x13, [x13]\n\
         ldr x11, [x9]\ncmp x11, x13\nb.eq Lempty\n",
    );
    next_index(source);
    payload.address(source);
    for word in 0..payload.words {
        payload.access(source, true, word, word);
    }
    source.push_str("stlr x12, [x9]\nstr xzr, [sp, #-16]!\n");
    for word in 0..payload.words {
        writeln!(source, "str x{word}, [sp, #-16]!").unwrap();
    }
    source.push_str("cbz xzr, Ldone\nLempty:\nadd x14, x14, #1\nstr x14, [sp, #-16]!\n");
    push_zeros(source, payload.words);
    source.push_str("Ldone:\n");
}
