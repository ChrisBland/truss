// Copyright Bret Taylor

use super::{
    Builder, ByteParts, ByteWindow, Check, Comparison, Expr, Predicate, PredicateContext,
    ProofSequence, Scope, Term,
};

impl ByteParts {
    fn length(&self) -> Term {
        match &self.last {
            Some(last) => add(&self.first.length, &last.length),
            None => self.first.length.clone(),
        }
    }
}

const CAPTURE_SLOTS: u64 = 8;

impl<'a> Builder<'a, '_> {
    pub(crate) fn capture_slot(&self, source: &Expr) -> Check<usize> {
        let Expr::Name(name) = source else {
            return Err("erased byte bindings require a name".into());
        };
        let mut names = self.erased_names.borrow_mut();
        if let Some(slot) = names.get(name) {
            return Ok(*slot);
        }
        let slot = names.len();
        if slot >= CAPTURE_SLOTS as usize {
            return Err("erased byte binding capacity exceeded".into());
        }
        names.insert(name.clone(), slot);
        Ok(slot)
    }

    pub(super) fn parse_capture_bytes(
        &self,
        expression: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Option<Predicate>> {
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = expression
        else {
            return Ok(None);
        };
        if !type_arguments.is_empty() {
            return Ok(None);
        }
        if path == &["project_bytes"] {
            let [slot, Expr::Number(divisor)] = args.as_slice() else {
                return Err("project_bytes needs a slot and a positive literal divisor".into());
            };
            if *divisor == 0 {
                return Err("project_bytes requires a positive divisor".into());
            }
            return Ok(Some(Predicate::CaptureProjection {
                slot: self.capture_slot(slot)?,
                divisor: *divisor,
            }));
        }
        if path != &["capture_bytes"] {
            return Ok(None);
        }
        let [slot, source] = args.as_slice() else {
            return Err("capture_bytes requires a slot and a byte sequence".into());
        };
        let source = if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && path == &["captured_bytes"]
            && type_arguments.is_empty()
        {
            let [from] = args.as_slice() else {
                return Err("captured_bytes requires one slot".into());
            };
            crate::proof::ByteCapture::Alias(self.capture_slot(from)?)
        } else if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && path == &["arbitrary_bytes"]
            && type_arguments.is_empty()
        {
            let [length] = args.as_slice() else {
                return Err("arbitrary_bytes requires a length".into());
            };
            let length = self.proof_term_inner(length, scope, context)?;
            if length.is_lex_rank() {
                return Err("arbitrary byte sequence length must be an integer".into());
            }
            context.uses_indexed_reads |= length.contains_index();
            crate::proof::ByteCapture::Arbitrary(length)
        } else {
            crate::proof::ByteCapture::Windows(self.parse_byte_parts(source, scope, context)?)
        };
        Ok(Some(Predicate::CaptureBytes {
            slot: self.capture_slot(slot)?,
            source: Box::new(source),
        }))
    }

    pub(super) fn parse_capture_signature(
        &self,
        expression: &'a Expr,
        scope: &Scope<'a>,
        clause: super::ProofClause,
        context: &mut PredicateContext<'a>,
    ) -> Check<Option<Predicate>> {
        use super::ProofClause;
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = expression
        else {
            return Ok(None);
        };
        if !type_arguments.is_empty() {
            return Ok(None);
        }
        let marker = match (clause, path.as_slice()) {
            (ProofClause::Invariant, [name]) if name == "capture_extent" => 0,
            (ProofClause::Requirement, [name]) if name == "erased_byte_argument" => 1,
            (ProofClause::Guarantee, [name]) if name == "erased_byte_result" => 2,
            _ => return Ok(None),
        };
        let (slot, length, guarantee) = match args.as_slice() {
            [slot] if marker == 1 => (slot, None, None),
            [slot, length] if marker != 2 => (slot, Some(length), None),
            [slot, guarantee] if marker == 2 => (slot, None, Some(guarantee)),
            [slot, length, guarantee] if marker == 2 => (slot, Some(length), Some(guarantee)),
            _ => return Err("invalid erased byte history declaration".into()),
        };
        let slot = self.capture_slot(slot)?;
        let (length, divisor) = match length {
            Some(Expr::Call {
                path,
                type_arguments,
                args,
                ..
            }) if path == &["block_width"] && type_arguments.is_empty() && marker != 0 => {
                let [Expr::Number(divisor)] = args.as_slice() else {
                    return Err("block_width requires a positive literal divisor".into());
                };
                if *divisor == 0 {
                    return Err("block_width requires a positive literal divisor".into());
                }
                (None, Some(*divisor))
            }
            other => (
                other.map(|term| self.proof_term(term, scope)).transpose()?,
                None,
            ),
        };
        context.uses_indexed_reads |= length.as_ref().is_some_and(Term::contains_index);
        if let Some(steps) = self.caller_steps {
            steps.erased_declaration(marker, slot, length.as_ref(), divisor);
        }
        Ok(Some(match guarantee {
            Some(guarantee) => Predicate::And(
                Box::new(Predicate::CaptureResult {
                    slot,
                    length,
                    divisor,
                }),
                Box::new(self.elaborate_proof_predicate(guarantee, scope, context)?),
            ),
            None if marker == 1 => Predicate::CaptureArgument {
                slot,
                length,
                divisor,
            },
            None => Predicate::CaptureExtent {
                slot,
                length: length.ok_or("capture_extent needs an extent")?,
            },
        }))
    }

    fn byte_window_source(
        &self,
        sequence: &'a Expr,
        scope: &Scope<'a>,
        context: &PredicateContext<'a>,
    ) -> Check<ProofSequence> {
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = sequence
            && path == &["captured_bytes"]
            && type_arguments.is_empty()
        {
            let [slot] = args.as_slice() else {
                return Err("captured_bytes requires a slot".into());
            };
            if !context.allow_captured_bytes {
                return Err(
                    "captured_bytes requires an assertion or declared loop invariant".into(),
                );
            }
            return Ok(ProofSequence {
                capture: Some(self.capture_slot(slot)?),
                file_image: false,
                local: 0,
                region_offset: None,
                inline_bytes: None,
                storage: false,
                old: false,
            });
        }
        self.proof_sequence(sequence, scope)
    }

    fn parse_byte_window(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<ByteWindow> {
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
        else {
            return Err("expected byte_window(source, start, length)".into());
        };
        let [sequence, start, length] = args.as_slice() else {
            return Err("byte_window requires a source, start and length".into());
        };
        if path != &["byte_window"] || !type_arguments.is_empty() {
            return Err("expected byte_window(source, start, length)".into());
        }
        let start = self.proof_term_inner(start, scope, context)?;
        let length = self.proof_term_inner(length, scope, context)?;
        if start.is_lex_rank() || length.is_lex_rank() {
            return Err("byte window bounds require integer terms".into());
        }
        context.uses_indexed_reads |= start.contains_index() || length.contains_index();
        Ok(ByteWindow {
            sequence: self.byte_window_source(sequence, scope, context)?,
            start,
            length,
        })
    }

    pub(super) fn parse_byte_parts(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<ByteParts> {
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && path == &["byte_concat"]
            && type_arguments.is_empty()
        {
            let [first, last] = args.as_slice() else {
                return Err("byte_concat requires two byte windows".into());
            };
            return Ok(ByteParts {
                first: self.parse_byte_window(first, scope, context)?,
                last: Some(self.parse_byte_window(last, scope, context)?),
            });
        }
        Ok(ByteParts {
            first: self.parse_byte_window(source, scope, context)?,
            last: None,
        })
    }

    pub(super) fn proof_byte_sequence_equality(
        &self,
        args: &'a [Expr],
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        let [left, right] = args else {
            return Err("same_sequence requires two byte sequences".into());
        };
        let left = self.parse_byte_parts(left, scope, context)?;
        let right = self.parse_byte_parts(right, scope, context)?;
        let equal_length = Predicate::Compare(Comparison::Equal, left.length(), right.length());
        let matching_bytes = match (&left.last, &right.last) {
            (None, None) => match_window(&left.first, &right.first, right.first.start.clone()),
            (Some(last), None) => match_contiguous(&left.first, last, &right.first),
            (None, Some(last)) => match_contiguous(&right.first, last, &left.first),
            (Some(left_last), Some(right_last)) => {
                context.conditionals = context
                    .conditionals
                    .checked_sub(1)
                    .ok_or("proof conditional budget exhausted")?;
                Predicate::Conditional {
                    condition: Box::new(Predicate::Compare(
                        Comparison::LessEqual,
                        left.first.length.clone(),
                        right.first.length.clone(),
                    )),
                    then_predicate: Box::new(compare_parts(
                        &left.first,
                        left_last,
                        &right.first,
                        right_last,
                    )),
                    else_predicate: Box::new(compare_parts(
                        &right.first,
                        right_last,
                        &left.first,
                        left_last,
                    )),
                }
            }
        };
        Ok(and(equal_length, matching_bytes))
    }
}

fn add(left: &Term, right: &Term) -> Term {
    Term::Add(Box::new(left.clone()), Box::new(right.clone()))
}

fn and(left: Predicate, right: Predicate) -> Predicate {
    Predicate::And(Box::new(left), Box::new(right))
}

fn range(left: &ByteWindow, at: Term, right: &ByteWindow, offset: Term, count: Term) -> Predicate {
    Predicate::SameBytes {
        destination: left.sequence,
        at,
        source: right.sequence,
        offset,
        count,
    }
}

fn match_window(left: &ByteWindow, right: &ByteWindow, offset: Term) -> Predicate {
    range(left, left.start.clone(), right, offset, left.length.clone())
}

fn match_contiguous(first: &ByteWindow, last: &ByteWindow, whole: &ByteWindow) -> Predicate {
    and(
        match_window(first, whole, whole.start.clone()),
        match_window(last, whole, add(&whole.start, &first.length)),
    )
}

// Divide the equal-length sequences at both cut positions. Each resulting
// window fits within one source on each side and uses that source's content.
fn compare_parts(
    early: &ByteWindow,
    early_last: &ByteWindow,
    late: &ByteWindow,
    late_last: &ByteWindow,
) -> Predicate {
    let between = Term::Subtract(
        Box::new(late.length.clone()),
        Box::new(early.length.clone()),
    );
    let prefix = match_window(early, late, late.start.clone());
    let middle = range(
        early_last,
        early_last.start.clone(),
        late,
        add(&late.start, &early.length),
        between.clone(),
    );
    let suffix = range(
        early_last,
        add(&early_last.start, &between),
        late_last,
        late_last.start.clone(),
        late_last.length.clone(),
    );
    and(prefix, and(middle, suffix))
}
