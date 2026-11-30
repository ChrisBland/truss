// Copyright Bret Taylor

//! Exact, target-independent unsigned remainder to low-mask choice.

use truss::digest::sha256;

use crate::ir::{Binary, ExprKind, Function, Program, Ty};

pub(crate) const SITE: u32 = 2;
const DOMAIN: &[u8] = b"truss-package-unsigned-remainder-mask-v1\0";

#[derive(Clone, Copy)]
pub(crate) struct Lowering {
    pub(crate) function: usize,
    pub(crate) width: u8,
    pub(crate) argument: u32,
}

impl Lowering {
    // Common canonical instructions for this profile, in evaluation order:
    // unsigned parameter load, unsigned constant, unsigned remainder. The
    // verifier may add a ghost result local, which has no runtime instruction.
    pub(crate) fn at(function: usize, f: &Function) -> Option<Self> {
        let Ty::Unsigned(width @ (8 | 16 | 32 | 64)) = f.result else {
            return None;
        };
        if f.host_io
            || f.provider_specialization
                .as_ref()
                .is_some_and(|specialization| !specialization.arguments.is_empty())
            || f.parameters != 1
            || f.locals.first() != Some(&f.result)
            || !f.body.statements.is_empty()
        {
            return None;
        }
        let tail = f.body.tail.as_deref()?;
        let ExprKind::Binary {
            op: Binary::Modulo,
            left,
            right,
            ..
        } = &tail.kind
        else {
            return None;
        };
        let ExprKind::Local(0) = left.kind else {
            return None;
        };
        let ExprKind::Number(divisor) = right.kind else {
            return None;
        };
        if tail.ty != f.result
            || left.ty != f.result
            || right.ty != f.result
            || divisor < 2
            || !divisor.is_power_of_two()
        {
            return None;
        }
        let argument = divisor.trailing_zeros();
        (argument < u32::from(width)).then_some(Self {
            function,
            width,
            argument,
        })
    }

    pub(crate) fn subject(self, source: &[u8; 32], owner: &str, name: &str) -> [u8; 32] {
        let mut bytes = DOMAIN.to_vec();
        bytes.extend_from_slice(source);
        for label in [owner, name] {
            bytes.extend_from_slice(&(label.len() as u32).to_le_bytes());
            bytes.extend_from_slice(label.as_bytes());
        }
        bytes.extend_from_slice(&SITE.to_le_bytes());
        bytes.extend_from_slice(&self.argument.to_le_bytes());
        bytes.push(self.width);
        bytes.extend_from_slice(&(1_u64 << self.argument).to_le_bytes());
        *sha256(&bytes).as_bytes()
    }

    pub(crate) fn apply(self, program: &mut Program) {
        let tail = program.functions[self.function]
            .body
            .tail
            .as_deref_mut()
            .unwrap();
        let ExprKind::Binary {
            op, right, checked, ..
        } = &mut tail.kind
        else {
            unreachable!()
        };
        // Unsigned x % 2^k is the low k bits of x. The literal is
        // positive, in range, and the mask can never overflow.
        *op = Binary::BitAnd;
        right.kind = ExprKind::Number((1_u64 << self.argument) - 1);
        *checked = false;
    }
}
