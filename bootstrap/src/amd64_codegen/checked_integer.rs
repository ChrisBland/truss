// Copyright Bret Taylor

use super::{Binary, Expr, Ty, Writer};
use crate::ir::{ArithmeticError, CheckedOperation};

impl Writer<'_> {
    pub(super) fn checked_integer(
        &mut self,
        operation: CheckedOperation,
        target: Ty,
        args: &[Expr],
        depth: usize,
    ) -> Result<(), String> {
        let source = match (operation, args) {
            (CheckedOperation::Convert, [value]) => {
                self.scalar(value, depth)?;
                value.ty
            }
            (CheckedOperation::Binary(_), [left, right]) => {
                self.scalar(left, depth)?;
                self.save();
                self.scalar(right, depth)?;
                self.restore(0x59); // rcx = left, rax = right
                left.ty
            }
            _ => return Err("invalid amd64 checked integer operands".into()),
        };

        let zero = matches!(
            operation,
            CheckedOperation::Binary(Binary::Divide | Binary::Modulo)
        )
        .then(|| {
            self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax (divisor)
            self.branch(&[0x0f, 0x84])
        });

        // Argument evaluation already used the normal failure target. Only
        // the guards emitted by this operation produce its recoverable error.
        let guard_start = self.traps.len();
        let error = match operation {
            CheckedOperation::Convert => {
                self.cast(source, target, true)?;
                ArithmeticError::ConversionOutOfRange
            }
            CheckedOperation::Binary(op) => {
                self.binary_operation(op, source, target, true)?;
                ArithmeticError::Overflow
            }
        };
        let failures = self.traps.split_off(guard_start);
        self.emit(&[0x48, 0x89, 0xc2, 0x31, 0xc0]); // mov rdx, rax; xor eax, eax (Success)
        if zero.is_none() && failures.is_empty() {
            return Ok(());
        }

        let done = self.branch(&[0xe9]);
        let zero_done = if let Some(site) = zero {
            self.here(site)?;
            self.integer_error(ArithmeticError::DivisionByZero);
            Some(self.branch(&[0xe9]))
        } else {
            None
        };
        if !failures.is_empty() {
            for site in failures {
                self.here(site)?;
            }
            self.integer_error(error);
        }
        if let Some(site) = zero_done {
            self.here(site)?;
        }
        self.here(done)
    }

    fn integer_error(&mut self, error: ArithmeticError) {
        self.emit(&[0xba]); // mov edx, error discriminant
        self.emit(&(error as u32).to_le_bytes());
        self.emit(&[0xb8, 1, 0, 0, 0]); // Error
    }
}
