// Copyright Bret Taylor

//! Type and check a contract's immutable block digest relation before a
//! provider supplies its deterministic compression operation.
use super::super::{Check, Signature};
use crate::{
    ir::{Element, Ty},
    linear::Linear,
    proof::{
        BlockDigestOperation, BlockDigestSpec, ByteWindow, Comparison, FunctionProof, Predicate,
        Term,
    },
};

#[derive(Default)]
pub(super) struct Declarations {
    slots: std::collections::BTreeMap<String, (u8, u64, usize)>,
}

impl Declarations {
    pub(super) fn conflicting_name(
        &self,
        operations: &std::collections::BTreeSet<&str>,
    ) -> Option<&str> {
        self.slots
            .keys()
            .map(String::as_str)
            .find(|name| operations.contains(name))
    }

    pub(super) fn check(
        &mut self,
        signature: &Signature,
        proof: &FunctionProof,
        uses: usize,
    ) -> Check<bool> {
        if uses == 0 {
            return Ok(false);
        }
        let mut premises = Vec::new();
        for (index, ty) in signature.args.iter().enumerate() {
            if byte_slice(*ty, true) || byte_slice(*ty, false) {
                premises.push(Linear::symbol(index));
                premises.push(Linear::constant(i128::from(u64::MAX)).sub(Linear::symbol(index))?);
            }
        }
        for requirement in &proof.requires {
            collect_premises(&mut premises, signature, requirement)?;
        }
        let mut pending = vec![
            &proof
                .ensures
                .as_ref()
                .ok_or("block digest requires a postcondition")?
                .1,
        ];
        let mut checked = 0;
        while let Some(node) = pending.pop() {
            match node {
                Predicate::And(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                Predicate::BlockDigest(digest) => {
                    let BlockDigestOperation::Declaration(slot) = &digest.config.operation else {
                        return Err(
                            "block digest declaration selected an executable compressor".into()
                        );
                    };
                    let shape = (
                        digest.config.bits,
                        digest.config.width,
                        digest.config.seed.len(),
                    );
                    if let Some(previous) = self.slots.insert(slot.clone(), shape)
                        && previous != shape
                    {
                        return Err(format!("inconsistent block digest compressor {slot}").into());
                    }
                    check_relation(signature, digest, &premises)?;
                    checked += 1;
                }
                _ => {}
            }
        }
        if checked != uses {
            return Err(
                "block_digest requires a positive top-level declaration postcondition".into(),
            );
        }
        Ok(true)
    }
}

fn byte_slice(ty: Ty, write: bool) -> bool {
    ty == (Ty::Slice {
        element: Element::Unsigned(8),
        mutable: write,
    })
}

fn scalar(signature: &Signature, term: &Term) -> Check<Linear> {
    let lower = |term| scalar(signature, term);
    Ok(match term {
        Term::Constant(value) => Linear::constant(*value),
        Term::Length(slot)
            if signature
                .args
                .get(*slot)
                .is_some_and(|ty| byte_slice(*ty, true) || byte_slice(*ty, false)) =>
        {
            Linear::symbol(*slot)
        }
        Term::Add(left, right) => lower(left)?.add(lower(right)?)?,
        Term::Subtract(left, right) => lower(left)?.sub(lower(right)?)?,
        _ => return Err("unsupported block digest declaration window expression".into()),
    })
}

fn collect_premises(
    premises: &mut Vec<Linear>,
    signature: &Signature,
    clause: &Predicate,
) -> Check<()> {
    if let Predicate::And(left, right) = clause {
        collect_premises(premises, signature, left)?;
        collect_premises(premises, signature, right)?;
    } else if let Predicate::Compare(compare, left, right) = clause
        && let (Ok(left), Ok(right)) = (scalar(signature, left), scalar(signature, right))
    {
        use Comparison::*;
        let difference = right.sub(left)?;
        match compare {
            Equal => premises.extend([difference.clone(), difference.scale(-1)?]),
            Less => premises.push(difference.add(Linear::constant(-1))?),
            LessEqual => premises.push(difference),
            Greater => premises.push(difference.scale(-1)?.add(Linear::constant(-1))?),
            GreaterEqual => premises.push(difference.scale(-1)?),
            NotEqual => {}
        }
    }
    Ok(())
}

fn check_relation(
    signature: &Signature,
    digest: &BlockDigestSpec,
    premises: &[Linear],
) -> Check<()> {
    if signature.result != Ty::Unit || digest.output.sequence.local == digest.input.sequence.local {
        return Err("block digest declaration requires distinct output and input slices".into());
    }
    let output = checked_window(signature, &digest.output, true, premises)?;
    let input = checked_window(signature, &digest.input, false, premises)?;
    let expected = i128::from(digest.config.bits / 8) * digest.config.seed.len() as i128;
    let expected = Linear::constant(expected);
    if !proves(premises, &output.clone().sub(expected.clone())?)
        || !proves(premises, &expected.sub(output)?)
    {
        return Err(
            "block digest declaration output extent differs from the packed seed size".into(),
        );
    }
    let maximum = ((1_i128 << (8 * digest.config.trailer)) - 1) / i128::from(digest.config.scale);
    if !proves(premises, &Linear::constant(maximum).sub(input)?) {
        return Err("block digest declaration input length can overflow its trailer".into());
    }
    Ok(())
}

fn checked_window(
    signature: &Signature,
    window: &ByteWindow,
    write: bool,
    premises: &[Linear],
) -> Check<Linear> {
    let operand = &window.sequence;
    if operand.old
        || operand.capture.is_some()
        || operand.file_image
        || operand.region_offset.is_some()
        || operand.inline_bytes.is_some()
        || operand.storage
        || signature
            .args
            .get(operand.local)
            .is_none_or(|ty| !byte_slice(*ty, write))
        || signature
            .access
            .get(operand.local)
            .is_none_or(|access| if write { !access.write } else { !access.read })
    {
        return Err(
            "block digest declaration requires a typed entry byte window and its effect".into(),
        );
    }
    let start = scalar(signature, &window.start)?;
    let count = scalar(signature, &window.length)?;
    let remainder = Linear::symbol(operand.local)
        .sub(start.clone())?
        .sub(count.clone())?;
    if [&start, &count, &remainder]
        .into_iter()
        .any(|goal| !proves(premises, goal))
    {
        return Err("block digest declaration window may exceed its byte view".into());
    }
    Ok(count)
}

// Bounds in the direct profile must follow from a checked literal or a
// single source inequality with the same coefficients.
fn proves(premises: &[Linear], goal: &Linear) -> bool {
    (goal.terms.is_empty() && goal.constant >= 0)
        || premises
            .iter()
            .any(|known| known.terms == goal.terms && known.constant <= goal.constant)
}
