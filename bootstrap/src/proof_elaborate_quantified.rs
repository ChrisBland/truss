// Copyright Bret Taylor

//! Elaborate the compositional bounded-forall fragment with scoped binders.

use super::{Builder, Check, Local, ModelBody, PredicateContext, Scope, lookup, proof_branch};
use crate::{
    ir::{Binary, Element, Ty},
    proof::{
        Comparison, Predicate, QuantifiedAction, QuantifiedArgument, QuantifiedBody,
        QuantifiedClaim, QuantifiedPlace, QuantifiedSequence, QuantifiedTerm, Term,
    },
    syntax::{Expr, Op, Type},
};

const MAX_BINDERS: usize = 8;
const BINDER_SLOT: usize = usize::MAX - MAX_BINDERS;
const HINT_SLOT: usize = BINDER_SLOT - MAX_BINDERS;
type Binders<'a> = Vec<Option<&'a str>>;
type SourceTerm = QuantifiedTerm<Term, QuantifiedPlace>;
type SourceBody = QuantifiedBody<Term, QuantifiedPlace>;
type SourceSequence = QuantifiedSequence<Term, QuantifiedPlace>;

pub(super) fn is_mathematical_index(local: &Local) -> bool {
    local.id >= HINT_SLOT
}

fn quantifier(expression: &Expr) -> Option<(&str, &[Expr])> {
    let Expr::Call {
        path,
        type_arguments,
        args,
        ..
    } = expression
    else {
        return None;
    };
    match path.as_slice() {
        [name]
            if type_arguments.is_empty()
                && (name == "forall" || name == "exists" && args.len() == 3) =>
        {
            Some((name, args))
        }
        _ => None,
    }
}

fn contains_quantifier(expression: &Expr) -> bool {
    if quantifier(expression).is_some() {
        return true;
    }
    match expression {
        Expr::Binary(Op::And | Op::Or, left, right, _) => {
            contains_quantifier(left) || contains_quantifier(right)
        }
        Expr::If {
            condition,
            then_block,
            else_block,
        } => {
            contains_quantifier(condition)
                || then_block.tail.as_deref().is_some_and(contains_quantifier)
                || else_block
                    .as_ref()
                    .and_then(|block| block.tail.as_deref())
                    .is_some_and(contains_quantifier)
        }
        _ => false,
    }
}

fn check_entry_binders(source: &Expr, binders: &[Option<&str>], scope: &Scope<'_>) -> Check<()> {
    let check = |value: &Expr| check_entry_binders(value, binders, scope);
    match source {
        Expr::Name(name)
            if binders.contains(&Some(name.as_str()))
                || scope.get(name).is_some_and(is_mathematical_index) =>
        {
            Err("a bounded proof index has no value at function entry".into())
        }
        // A subscript selects a position in an entry snapshot at the current binder.
        Expr::Index(base, _) | Expr::Field(base, _) | Expr::Length(base) | Expr::Negate(base) => {
            check(base)
        }
        Expr::Binary(_, left, right, _) => check(left).and_then(|()| check(right)),
        Expr::Call { args, .. } => args.iter().try_for_each(check),
        Expr::If {
            condition,
            then_block,
            else_block,
        } => {
            check(condition)?;
            if let Some(yes) = then_block.tail.as_deref() {
                check(yes)?;
            }
            if let Some(no) = else_block.as_ref().and_then(|block| block.tail.as_deref()) {
                check(no)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

pub(super) fn uses_compositional_quantifiers<'a>(
    builder: &Builder<'a, '_>,
    scope: &Scope<'a>,
    form: &str,
    args: &[Expr],
) -> bool {
    match form {
        "exists" => args.len() == 3,
        "witness" | "eliminate" | "prove_forall" => true,
        "forall" | "instantiate" => args.get(1..3).is_some_and(|parts| {
            let [extent, body] = parts else { return false };
            sequence_observation(extent, scope)
                || sequence_observation(body, scope)
                || builder.has_ranked_model_expression(extent, scope)
                || builder.has_ranked_model_expression(body, scope)
                || contains_quantifier(body)
                || matches!(body, Expr::Call {path, type_arguments, ..}
                if type_arguments.is_empty()
                    && builder.resolve_model(path, scope).is_ok_and(|(_, _, model)|
                        matches!(model.body, ModelBody::Predicate(_)) && model.refinement.is_none())
            )
        }),
        _ => false,
    }
}

impl<'a> Builder<'a, '_> {
    pub(super) fn has_compositional_model_predicate(
        &self,
        source: &Expr,
        scope: &Scope<'a>,
    ) -> bool {
        matches!(source, Expr::Call { path, type_arguments, .. }
            if type_arguments.is_empty()
                && self.resolve_model(path, scope).is_ok_and(|(_, _, model)|
                    matches!(model.body, ModelBody::Predicate(_))
                    && model.refinement.is_none()
                    && !model.sequences.is_empty()))
    }

    pub(super) fn compositional_quantifiers(
        &self,
        form: &str,
        args: &'a [Expr],
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        if matches!(
            form,
            "instantiate" | "witness" | "eliminate" | "prove_forall"
        ) && !context.allow_instantiation
        {
            return Err("quantifier proof directives require an assertion".into());
        }
        let [binder, extent, body, trailing @ ..] = args else {
            return Err("a bounded quantifier needs an index, extent and predicate".into());
        };
        let action = match (form, trailing) {
            ("forall" | "exists", []) => QuantifiedAction::Claim,
            ("instantiate", [_, ..]) => QuantifiedAction::Instantiate(
                trailing
                    .iter()
                    .map(|witness| self.proof_term(witness, scope))
                    .collect::<Check<_>>()?,
            ),
            ("witness", [witness]) => QuantifiedAction::Witness(self.proof_term(witness, scope)?),
            ("eliminate", [conclusion]) => {
                let conclusion = self.elaborate_proof_predicate(conclusion, scope, context)?;
                conclusion.check_range_placement(true)?;
                QuantifiedAction::Eliminate(Box::new(conclusion))
            }
            ("eliminate", [conclusion, hints]) => {
                let conclusion = self.elaborate_proof_predicate(conclusion, scope, context)?;
                conclusion.check_range_placement(true)?;
                let (slot, hints) = self.quantified_hints(binder, hints, scope, context)?;
                QuantifiedAction::OpenExists {
                    slot,
                    conclusion: Box::new(conclusion),
                    hints,
                }
            }
            ("prove_forall", [hints]) => {
                let (slot, hints) = self.quantified_hints(binder, hints, scope, context)?;
                QuantifiedAction::Generalize { slot, hints }
            }
            _ => return Err("invalid bounded quantifier or proof directive arguments".into()),
        };
        let formula = self.quantified_binder(
            matches!(form, "exists" | "witness" | "eliminate"),
            [binder, extent, body],
            scope,
            &mut Vec::new(),
            context,
        )?;
        context.uses_indexed_reads = true;
        let claim = QuantifiedClaim { formula, action };
        if let Some(trace) = self.caller_steps {
            trace.quantified(&claim)?;
        }
        Ok(Predicate::Quantified(Box::new(claim)))
    }

    fn quantified_hints(
        &self,
        binder: &'a Expr,
        hints: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<(usize, Box<Predicate>)> {
        let Expr::Name(name) = binder else {
            return Err("bounded proof index must be a name".into());
        };
        if context.quantified_slots == MAX_BINDERS {
            return Err("proof resource budget exhausted (scoped quantifier hints)".into());
        }
        let slot = HINT_SLOT + context.quantified_slots;
        let mut opened = scope.clone();
        opened.insert(
            name,
            Local {
                id: slot,
                ty: Ty::Unsigned(64),
                mutable: false,
                proof_offset: None,
                proof_entry: false,
            },
        );
        context.quantified_slots += 1;
        let result = self.elaborate_proof_predicate(hints, &opened, context);
        context.quantified_slots -= 1;
        let hints = result?;
        hints.check_range_placement(true)?;
        Ok((slot, Box::new(hints)))
    }

    fn quantified_binder(
        &self,
        existential: bool,
        [binder, extent, body]: [&'a Expr; 3],
        scope: &Scope<'a>,
        binders: &mut Binders<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<SourceBody> {
        let Expr::Name(name) = binder else {
            return Err("bounded proof index must be a name".into());
        };
        if scope.contains_key(name)
            || binders.contains(&Some(name.as_str()))
            || scope.proof_model.is_none() && self.types.constant(name).is_some()
            || matches!(
                name.as_str(),
                "_" | "result"
                    | "old"
                    | "forall"
                    | "instantiate"
                    | "exists"
                    | "witness"
                    | "eliminate"
                    | "prove_forall"
            )
        {
            return Err("bounded proof index must use a fresh name".into());
        }
        if binders.len() == MAX_BINDERS {
            return Err("proof resource budget exhausted (quantified binders)".into());
        }
        let extent = self.quantified_term(extent, scope, binders)?;
        binders.push(Some(name));
        let inner = self.quantified_body(body, scope, binders, context);
        binders.pop();
        Ok(SourceBody::Quantify {
            existential,
            extent,
            body: Box::new(inner?),
        })
    }

    pub(super) fn quantified_body(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        binders: &mut Binders<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<SourceBody> {
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && path == &["old"]
            && type_arguments.is_empty()
        {
            let [value] = args.as_slice() else {
                return Err("old requires one proof proposition".into());
            };
            if scope.proof_model.is_some() {
                return Err("old belongs at the use site of a model predicate".into());
            }
            check_entry_binders(value, binders, scope)?;
            return Ok(self
                .quantified_body(value, &scope.entry_snapshot(), binders, context)?
                .entry_observation());
        }
        if let Some((name, args)) = quantifier(source) {
            let [binder, extent, body] = args else {
                return Err("a bounded quantifier needs an index, extent and predicate".into());
            };
            return self.quantified_binder(
                name == "exists",
                [binder, extent, body],
                scope,
                binders,
                context,
            );
        }
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && type_arguments.is_empty()
            && let Ok((binding, name, model)) = self.resolve_model(path, scope)
        {
            let ModelBody::Predicate(body) = model.body else {
                return Err("expected a transparent model predicate in quantified formula".into());
            };
            if model.refinement.is_some() {
                return Err("quantified formulas require transparent model predicates".into());
            }
            if context.active_models.contains(&(binding, name)) {
                return Err(format!("recursive model predicate {name}").into());
            }
            if context.model_expansions == 0
                || context.active_models.len() == super::proof_models::MAX_MODEL_DEPTH
            {
                return Err("model expansion exceeds proof checker capacity".into());
            }

            // Bind the named arguments at the call site. Hidden caller
            // spellings cannot be resolved by the model body's lexical scope.
            let mut caller = scope.clone();
            for (index, binder) in binders.iter().enumerate() {
                if let Some(binder) = binder {
                    caller.insert(
                        binder,
                        Local {
                            id: BINDER_SLOT + index,
                            ty: Ty::Unsigned(64),
                            mutable: false,
                            proof_offset: None,
                            proof_entry: false,
                        },
                    );
                }
            }
            let scope = self.bind_model(
                binding,
                name,
                model,
                args,
                &caller,
                context.allow_result_match,
            )?;
            self.record_model_step((binding, name), model, &scope, false, None)?;
            context.model_expansions -= 1;
            context.active_models.push((binding, name));
            let result =
                self.quantified_body(body, &scope, &mut vec![None; binders.len()], context);
            context.active_models.pop();
            return result;
        }
        if let Expr::Binary(op @ (Op::Equal | Op::NotEqual), left, right, _) = source
            && (sequence_value(left, scope) || sequence_value(right, scope))
        {
            let left = self.quantified_sequence(left, scope, binders)?;
            let right = self.quantified_sequence(right, scope, binders)?;
            let equal = self.logical_sequence_equality(left, right, binders.len())?;
            return Ok(if *op == Op::Equal {
                equal
            } else {
                SourceBody::If(
                    Box::new(equal),
                    Box::new(SourceBody::Truth(false)),
                    Box::new(SourceBody::Truth(true)),
                )
            });
        }
        let mut recurse = |expression| {
            self.quantified_body(expression, scope, binders, context)
                .map(Box::new)
        };
        Ok(match source {
            Expr::Bool(value) => SourceBody::Truth(*value),
            Expr::Binary(Op::And, left, right, _) => {
                SourceBody::And(recurse(left)?, recurse(right)?)
            }
            Expr::Binary(Op::Or, left, right, _) => SourceBody::Or(recurse(left)?, recurse(right)?),
            Expr::If {
                condition,
                then_block,
                else_block,
            } => {
                let else_block = else_block
                    .as_ref()
                    .ok_or("quantified conditional requires an else branch")?;
                SourceBody::If(
                    recurse(condition)?,
                    recurse(proof_branch(then_block)?)?,
                    recurse(proof_branch(else_block)?)?,
                )
            }
            Expr::Binary(op, left, right, _) => {
                let comparison = match op {
                    Op::Equal => Comparison::Equal,
                    Op::NotEqual => Comparison::NotEqual,
                    Op::Less => Comparison::Less,
                    Op::LessEqual => Comparison::LessEqual,
                    Op::Greater => Comparison::Greater,
                    Op::GreaterEqual => Comparison::GreaterEqual,
                    _ => return Err("expected a quantified comparison".into()),
                };
                SourceBody::Compare(
                    comparison,
                    self.quantified_term(left, scope, binders)?,
                    self.quantified_term(right, scope, binders)?,
                )
            }
            _ => return Err("expected a comparison or connective in the quantified body".into()),
        })
    }

    fn quantified_place(&self, source: &'a Expr, scope: &Scope<'a>) -> Check<QuantifiedPlace> {
        if let Expr::Name(name) = source {
            let local = lookup(scope, name)?;
            if let Ty::Storage { element } = local.ty {
                return Ok(QuantifiedPlace {
                    local: local.id,
                    field: local.proof_offset,
                    element,
                    old: false,
                });
            }
            if let Some(element) = local.ty.sequence_element()
                && local.proof_offset.is_none()
            {
                return Ok(QuantifiedPlace {
                    local: local.id,
                    field: None,
                    element,
                    old: false,
                });
            }
        }
        let (place, element) = self.proof_storage("quantified read", source, scope)?;
        Ok(QuantifiedPlace {
            local: place.local,
            field: place.offset,
            element,
            old: place.old,
        })
    }

    fn quantified_projection(mut source: &'a Expr) -> Check<(&'a Expr, &'a Expr, Vec<&'a str>)> {
        let mut fields = Vec::new();
        loop {
            match source {
                Expr::Field(parent, field) => {
                    fields.push(field.as_str());
                    source = parent;
                }
                Expr::Length(parent) => {
                    fields.push("len");
                    source = parent;
                }
                _ => break,
            }
        }
        let Expr::Index(sequence, index) = source else {
            return Err("quantified projection requires an indexed record".into());
        };
        Ok((sequence, index, fields))
    }

    pub(super) fn quantified_sequence(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        binders: &[Option<&str>],
    ) -> Check<SourceSequence> {
        if let Expr::Name(name) = source
            && let Some(value) = scope.logical_sequences.get(name.as_str())
        {
            return Ok(value.as_ref().clone());
        }
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && let [name] = path.as_slice()
            && matches!(name.as_str(), "empty" | "singleton")
        {
            let [element] = type_arguments.as_slice() else {
                return Err("a proof sequence constructor needs one explicit element type".into());
            };
            let element = self.logical_constructor_element(element)?;
            return match (name.as_str(), args.as_slice()) {
                ("empty", []) => Ok(SourceSequence::Empty { element }),
                ("singleton", [value]) if element.ty().integer_bits().is_some() => {
                    Ok(SourceSequence::Singleton {
                        element,
                        value: Box::new(self.quantified_term(value, scope, binders)?),
                    })
                }
                _ => Err("singleton needs one integer value and empty takes no arguments".into()),
            };
        }
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = source
            && type_arguments.is_empty()
        {
            let sequence = |value| {
                self.quantified_sequence(value, scope, binders)
                    .map(Box::new)
            };
            let term = |value| self.quantified_term(value, scope, binders).map(Box::new);
            match (
                path.as_slice().first().map(String::as_str),
                path.len(),
                args.as_slice(),
            ) {
                (Some("snapshot"), 1, [view]) => {
                    return self.quantified_sequence(view, scope, binders);
                }
                (Some("old"), 1, [view]) if scope.proof_model.is_none() => {
                    check_entry_binders(view, binders, scope)?;
                    return Ok(self
                        .quantified_sequence(view, &scope.entry_snapshot(), binders)?
                        .entry_observation());
                }
                (Some("update"), 1, [source, index, value]) => {
                    let source = sequence(source)?;
                    if source.element().ty().integer_bits().is_none() {
                        return Err("proof sequence update requires an integer element".into());
                    }
                    return Ok(SourceSequence::Update {
                        sequence: source,
                        index: term(index)?,
                        value: term(value)?,
                    });
                }
                (Some("slice"), 1, [source, first, end]) => {
                    return Ok(SourceSequence::Slice {
                        sequence: sequence(source)?,
                        first: term(first)?,
                        end: term(end)?,
                    });
                }
                (Some("concat"), 1, [left, right]) => {
                    let left = sequence(left)?;
                    let right = sequence(right)?;
                    if left.element() != right.element() {
                        return Err(
                            "proof sequence concatenation requires equal element types".into()
                        );
                    }
                    return Ok(SourceSequence::Concat { left, right });
                }
                _ => {}
            }
        }
        let place = self.quantified_place(source, scope)?;
        Ok(SourceSequence::View {
            place,
            element: place.element,
        })
    }

    fn logical_constructor_element(&self, source: &Type) -> Check<Element> {
        let ty = match source {
            Type::UInt8 => Ty::Unsigned(8),
            Type::UInt16 => Ty::Unsigned(16),
            Type::UnsignedWord => Ty::Unsigned(64),
            Type::Named(name) => match name.as_str() {
                "UInt32" => Ty::Unsigned(32),
                "UInt64" => Ty::Unsigned(64),
                "Int8" => Ty::Signed(8),
                "Int16" => Ty::Signed(16),
                "Int32" => Ty::Signed(32),
                "Int64" => Ty::Signed(64),
                name => self
                    .types
                    .named_layout(name)
                    .ok_or("unknown proof sequence element type")?,
            },
            _ => return Err("proof sequence constructor needs a copyable element type".into()),
        };
        let element = self.types.resolved_storage_element(ty)?;
        if element.owned() {
            return Err("proof sequence constructor needs a copyable element type".into());
        }
        Ok(element)
    }

    fn logical_sequence_equality(
        &self,
        left: SourceSequence,
        right: SourceSequence,
        binder: usize,
    ) -> Check<SourceBody> {
        let element = left.element();
        if element != right.element() {
            return Err("proof sequence equality requires the same element type".into());
        }
        let ty = element.ty();
        let old_len = SourceTerm::SequenceLength(Box::new(left.clone()));
        let new_len = SourceTerm::SequenceLength(Box::new(right.clone()));
        let mut fields = Vec::new();
        self.logical_equality_fields(ty, 0, &mut fields)?;
        let projection = matches!(element, Element::Record { .. }).then_some(ty);
        let mut comparisons = fields.into_iter().map(|(offset, ty)| {
            let field = projection.map(|record| (record, offset));
            let left = sequence_read(left.clone(), Box::new(SourceTerm::Bound(binder)), ty, field);
            let right = sequence_read(
                right.clone(),
                Box::new(SourceTerm::Bound(binder)),
                ty,
                field,
            );
            SourceBody::Compare(Comparison::Equal, left, right)
        });
        let body = comparisons
            .next()
            .ok_or("proof sequence equality requires a scalar field")?;
        let body = comparisons.fold(body, |first, other| {
            SourceBody::And(Box::new(first), Box::new(other))
        });
        Ok(SourceBody::And(
            Box::new(SourceBody::Compare(
                Comparison::Equal,
                old_len.clone(),
                new_len,
            )),
            Box::new(SourceBody::Quantify {
                existential: false,
                extent: old_len,
                body: Box::new(body),
            }),
        ))
    }

    fn logical_equality_fields(
        &self,
        ty: Ty,
        offset: usize,
        fields: &mut Vec<(usize, Ty)>,
    ) -> Check<()> {
        if ty.integer_bits().is_some() {
            fields.push((offset, ty));
            return Ok(());
        }
        for field in self.types.record(ty)?.values() {
            self.logical_equality_fields(field.ty, offset + field.offset, fields)?;
        }
        Ok(())
    }

    pub(super) fn proof_sequence_proposition(
        &self,
        expression: &'a Expr,
        scope: &Scope<'a>,
        context: &mut PredicateContext<'a>,
    ) -> Check<Predicate> {
        if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = expression
            && path == &["unfold"]
            && type_arguments.is_empty()
        {
            let [call] = args.as_slice() else {
                return Err("unfold needs one ranked model application".into());
            };
            if !context.allow_instantiation {
                return Err("unfold is supported only in a proof assertion".into());
            }
            let term = self.quantified_term(call, scope, &[])?;
            if !matches!(term, SourceTerm::RankedCall { .. }) {
                return Err("unfold requires a ranked model application".into());
            }
            context.uses_indexed_reads = true;
            let claim = QuantifiedClaim {
                formula: SourceBody::Compare(Comparison::Equal, term.clone(), term),
                action: QuantifiedAction::Unfold,
            };
            if let Some(trace) = self.caller_steps {
                trace.quantified(&claim)?;
            }
            return Ok(Predicate::Quantified(Box::new(claim)));
        }
        let formula = self.quantified_body(expression, scope, &mut Vec::new(), context)?;
        context.uses_indexed_reads = true;
        Ok(Predicate::Quantified(Box::new(QuantifiedClaim {
            formula,
            action: QuantifiedAction::Claim,
        })))
    }

    pub(super) fn quantified_term(
        &self,
        source: &'a Expr,
        scope: &Scope<'a>,
        binders: &[Option<&str>],
    ) -> Check<SourceTerm> {
        let recurse = |expression| {
            self.quantified_term(expression, scope, binders)
                .map(Box::new)
        };
        Ok(match source {
            Expr::Name(name)
                if let Some(index) = binders
                    .iter()
                    .position(|bound| *bound == Some(name.as_str())) =>
            {
                SourceTerm::Bound(index)
            }
            Expr::Name(name) if let Some(value) = scope.logical_integers.get(name.as_str()) => {
                value.as_ref().clone()
            }
            Expr::Name(name)
                if let Some(local) = scope.get(name)
                    && local.id >= BINDER_SLOT =>
            {
                SourceTerm::Bound(local.id - BINDER_SLOT)
            }
            Expr::Number(_) | Expr::Name(_) => SourceTerm::Free(self.proof_term(source, scope)?),
            Expr::Negate(term) => SourceTerm::Subtract(
                Box::new(SourceTerm::Free(Term::Constant(0))),
                recurse(term)?,
            ),
            Expr::Length(_) | Expr::Field(..) if is_index_projection(source) => {
                let (base, index, fields) = Self::quantified_projection(source)?;
                let sequence = self.quantified_sequence(base, scope, binders)?;
                let element @ Element::Record { .. } = sequence.element() else {
                    return Err("quantified projection requires a copyable record".into());
                };
                let record = element.ty();
                let mut ty = record;
                let mut offset = 0;
                for name in fields.into_iter().rev() {
                    let field = self.field(ty, name)?;
                    ty = field.ty;
                    offset += field.offset;
                }
                if ty.integer_bits().is_none() {
                    return Err("quantified projection requires an integer field".into());
                }
                sequence_read(sequence, recurse(index)?, ty, Some((record, offset)))
            }
            Expr::Length(value) if sequence_observation(value, scope) => {
                SourceTerm::SequenceLength(Box::new(
                    self.quantified_sequence(value, scope, binders)?,
                ))
            }
            Expr::Length(_) | Expr::Field(..) => SourceTerm::Free(self.proof_term(source, scope)?),
            Expr::Index(sequence, index) => {
                let sequence = self.quantified_sequence(sequence, scope, binders)?;
                let ty = sequence.element().ty();
                if ty.integer_bits().is_none() {
                    return Err(
                        "quantified read requires an integer element or a record field".into(),
                    );
                }
                sequence_read(sequence, recurse(index)?, ty, None)
            }
            Expr::Binary(Op::Add, left, right, _) => {
                SourceTerm::Add(recurse(left)?, recurse(right)?)
            }
            Expr::Binary(Op::Subtract, left, right, _) => {
                SourceTerm::Subtract(recurse(left)?, recurse(right)?)
            }
            Expr::Binary(Op::Multiply, left, right, _) => {
                SourceTerm::Multiply(recurse(left)?, recurse(right)?)
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty()
                && let Ok((binding, name, model)) = self.resolve_model(path, scope)
                && matches!(model.body, ModelBody::Ranked(_)) =>
            {
                if let Some((owner, current, can_recurse)) = scope.ranked_model
                    && (!can_recurse || owner != binding || current != name)
                {
                    return Err("ranked models allow direct recursion only in their body".into());
                }
                if model.params.len() != args.len() {
                    return Err("ranked application has the wrong number of arguments".into());
                }
                let arguments = model
                    .params
                    .iter()
                    .zip(args)
                    .map(|((_, ty), term)| {
                        if let Ty::Slice { element, .. } = ty {
                            let sequence = self.quantified_sequence(term, scope, binders)?;
                            if *element != sequence.element() {
                                return Err(
                                    "ranked model sequence argument has the wrong element type"
                                        .into(),
                                );
                            }
                            Ok(QuantifiedArgument::Sequence(sequence))
                        } else {
                            Ok(QuantifiedArgument::Integer(
                                self.quantified_term(term, scope, binders)?,
                            ))
                        }
                    })
                    .collect::<Check<Vec<_>>>()?;
                if let Some(trace) = self.caller_steps {
                    let operands = arguments.iter().map(|operand| match operand {
                        QuantifiedArgument::Integer(value) => {
                            crate::caller_derivation::ModelArgument::Integer(value)
                        }
                        QuantifiedArgument::Sequence(value) => {
                            crate::caller_derivation::ModelArgument::Sequence(value)
                        }
                    });
                    trace.model(binding, name, operands, false, None)?;
                }
                SourceTerm::RankedCall {
                    binding,
                    name: name.to_owned(),
                    arguments,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if let Some(operator) = proof_word_operator(path) => {
                let ([width], [left, right]) = (type_arguments.as_slice(), args.as_slice()) else {
                    return Err(
                        "proof word operation needs one unsigned type and two operands".into(),
                    );
                };
                let Element::Unsigned(width) = self.logical_constructor_element(width)? else {
                    return Err("proof word operation needs an unsigned word type".into());
                };
                SourceTerm::WordOperation {
                    operator,
                    width,
                    left: recurse(left)?,
                    right: recurse(right)?,
                }
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path == &["to_natural"] && type_arguments.is_empty() => {
                let [value] = args.as_slice() else {
                    return Err("to_natural requires one argument".into());
                };
                return self.quantified_term(value, scope, binders);
            }
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if path == &["old"] && type_arguments.is_empty() => {
                let [value] = args.as_slice() else {
                    return Err("old requires one proof value".into());
                };
                if scope.proof_model.is_some() {
                    return Err("old belongs at the use site of a model predicate".into());
                }
                check_entry_binders(value, binders, scope)?;
                self.quantified_term(value, &scope.entry_snapshot(), binders)?
                    .entry_observation()
            }
            _ => return Err("unsupported term in quantified proof".into()),
        })
    }
}

fn is_index_projection(mut expression: &Expr) -> bool {
    while let Expr::Field(base, _) | Expr::Length(base) = expression {
        expression = base;
    }
    matches!(expression, Expr::Index(..))
}

fn sequence_read(
    sequence: SourceSequence,
    index: Box<SourceTerm>,
    ty: Ty,
    projection: Option<(Ty, usize)>,
) -> SourceTerm {
    match sequence {
        SourceSequence::View { place, .. } => SourceTerm::Read {
            sequence: place,
            index,
            ty,
            projection,
        },
        dependent => SourceTerm::SequenceRead {
            sequence: Box::new(dependent),
            index,
            ty,
            projection,
        },
    }
}

fn sequence_value(source: &Expr, scope: &Scope<'_>) -> bool {
    match source {
        Expr::Name(name) => scope.logical_sequences.contains_key(name.as_str()),
        Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } => {
            matches!(path.as_slice(), [name] if
                matches!(name.as_str(), "empty" | "singleton")
                    || type_arguments.is_empty()
                        && matches!(name.as_str(), "snapshot" | "update" | "slice" | "concat"))
                || path == &["old"]
                    && type_arguments.is_empty()
                    && args.len() == 1
                    && sequence_value(&args[0], scope)
        }
        _ => false,
    }
}

fn proof_word_operator(path: &[String]) -> Option<Binary> {
    let [name] = path else { return None };
    match name.as_str() {
        "bitwise_xor" => Some(Binary::BitXor),
        "wrapping_multiply" => Some(Binary::Multiply),
        "word_remainder" => Some(Binary::Modulo),
        _ => None,
    }
}

pub(super) fn sequence_observation(source: &Expr, scope: &Scope<'_>) -> bool {
    let contains = |value: &Expr| sequence_observation(value, scope);
    if sequence_value(source, scope) {
        return true;
    }
    match source {
        Expr::Name(name) => scope.logical_integers.contains_key(name.as_str()),
        Expr::Call {
            path,
            type_arguments,
            ..
        } if !type_arguments.is_empty() => proof_word_operator(path).is_some(),
        Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } if path == &["old"] && type_arguments.is_empty() => args.iter().any(contains),
        Expr::Length(value) | Expr::Field(value, _) | Expr::Negate(value) => contains(value),
        Expr::Index(left, right) | Expr::Binary(_, left, right, _) => {
            contains(left) || contains(right)
        }
        _ => false,
    }
}
