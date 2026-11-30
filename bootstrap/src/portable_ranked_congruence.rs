// Copyright Bret Taylor

//! Scoped congruence for total ranked model applications and unsigned words.

use super::{Check, Checker, Formula, STEPS, Scope, Source, Value, View, compare, unsigned};
use crate::{
    ir::{Binary, Function, Stmt, Ty},
    portable_affine::Judgment,
    proof::{
        Comparison, Predicate, QuantifiedAction, QuantifiedArgument, QuantifiedBody,
        QuantifiedPlace, QuantifiedTerm, RankedDefinition, Term,
    },
};

const OUTSIDE: &str = "lemma is outside portable ranked model congruence";
type TypedTerm = QuantifiedTerm<Term, QuantifiedPlace>;

#[derive(Clone)]
enum Actual {
    Scalar(Value),
    View(usize),
}

enum Expression<'a> {
    Scalar(Value),
    Call(&'a RankedDefinition, Vec<Actual>),
    Word(Binary, u8, Box<Self>, Box<Self>),
}

struct Congruence<'a, 's> {
    checker: Checker<'a, 's>,
    models: &'a [Function],
}

impl Congruence<'_, '_> {
    fn width(&mut self, scope: &Scope, expression: &Expression<'_>, width: u8) -> Check<()> {
        match expression {
            Expression::Scalar(value) => {
                let lower = compare(Comparison::LessEqual, Value::Integer(0), value.clone());
                let upper = compare(
                    Comparison::LessEqual,
                    value.clone(),
                    Value::Integer((1i128 << width) - 1),
                );
                self.checker.require_forward(scope, &lower)?;
                self.checker.require_forward(scope, &upper)
            }
            Expression::Call(model, _) if unsigned(model.result.ok_or(OUTSIDE)?)? <= width => {
                Ok(())
            }
            Expression::Word(_, bits, _, _) if *bits <= width => Ok(()),
            _ => Err(OUTSIDE.into()),
        }
    }

    fn term<'a>(
        &mut self,
        scope: &Scope,
        models: &'a [Function],
        term: &TypedTerm,
    ) -> Check<Expression<'a>> {
        self.checker.step()?;
        match term {
            QuantifiedTerm::RankedCall {
                binding,
                name,
                arguments,
            } => {
                let mut definitions = models
                    .iter()
                    .filter_map(|function| function.proof.ranked_definition.as_deref())
                    .filter(|definition| {
                        definition.binding == *binding && &definition.name == name
                    });
                let definition = definitions.next().ok_or(OUTSIDE)?;
                if definitions.next().is_some() || definition.parameters.len() != arguments.len() {
                    return Err(OUTSIDE.into());
                }
                let mut actuals = Vec::new();
                for (ty, argument) in definition.parameters.iter().zip(arguments) {
                    actuals.push(match argument {
                        QuantifiedArgument::Sequence(sequence) => {
                            let View::Argument(slot) =
                                self.checker.source.sequence(sequence, scope, 0)?
                            else {
                                return Err(OUTSIDE.into());
                            };
                            if self.checker.source.argument(slot)? != *ty {
                                return Err(OUTSIDE.into());
                            }
                            Actual::View(slot)
                        }
                        QuantifiedArgument::Integer(term) => {
                            let value = self.term(scope, models, term)?;
                            self.width(scope, &value, unsigned(*ty)?)?;
                            let Expression::Scalar(value) = value else {
                                return Err(OUTSIDE.into());
                            };
                            Actual::Scalar(value)
                        }
                    });
                }
                self.check_domain(definition, scope, &actuals)?;
                Ok(Expression::Call(definition, actuals))
            }
            QuantifiedTerm::WordOperation {
                operator,
                width,
                left,
                right,
            } if matches!(operator, Binary::BitXor | Binary::Multiply | Binary::Modulo)
                && matches!(width, 8 | 16 | 32 | 64) =>
            {
                let left = self.term(scope, models, left)?;
                let right = self.term(scope, models, right)?;
                self.width(scope, &left, *width)?;
                self.width(scope, &right, *width)?;
                if *operator == Binary::Modulo {
                    let Expression::Scalar(divisor) = &right else {
                        return Err(OUTSIDE.into());
                    };
                    self.checker.require_forward(
                        scope,
                        &compare(Comparison::Less, Value::Integer(0), divisor.clone()),
                    )?;
                }
                Ok(Expression::Word(
                    *operator,
                    *width,
                    Box::new(left),
                    Box::new(right),
                ))
            }
            _ => {
                let value = self.checker.source.quantified_value(term, scope, 0)?;
                let value = self.checker.defined_scalar(scope, value)?;
                self.checker.linear(&value)?;
                Ok(Expression::Scalar(value))
            }
        }
    }

    fn check_domain(
        &mut self,
        definition: &RankedDefinition,
        scope: &Scope,
        actuals: &[Actual],
    ) -> Check<()> {
        let model = self
            .models
            .iter()
            .find(|function| {
                function
                    .proof
                    .ranked_definition
                    .as_deref()
                    .is_some_and(|model| std::ptr::eq(model, definition))
            })
            .ok_or(OUTSIDE)?;
        let source = Source {
            lemma: model,
            models: &[],
            records: self.checker.source.records,
            view_arguments: None,
            ranked_imports: None,
        };
        let base = Scope::default();
        let substitute = |term: &Value, _| match term {
            Value::Argument(slot) => match &actuals[*slot] {
                Actual::Scalar(value) => Some(value.clone()),
                Actual::View(_) => None,
            },
            Value::Length(view) => match view.as_ref() {
                View::Argument(slot) => match actuals[*slot] {
                    Actual::View(slot) => Some(length(slot)),
                    Actual::Scalar(_) => None,
                },
                _ => None,
            },
            _ => None,
        };
        for requirement in &definition.requirements {
            let requirement = source.formula(requirement, &base)?;
            super::ranked::validate_numeric(&requirement)?;
            self.checker
                .require_forward(scope, &requirement.map(0, &substitute))?;
        }
        let rank = source.quantified_value(&definition.rank, &base, 0)?;
        super::ranked::validate_scalar(&rank)?;
        self.checker.require_forward(
            scope,
            &compare(
                Comparison::LessEqual,
                Value::Integer(0),
                rank.map(0, &substitute),
            ),
        )
    }

    fn sequence_equal(&mut self, scope: &Scope, left: usize, right: usize) -> Check<()> {
        if left == right {
            return Ok(());
        }
        let Ty::Slice {
            mutable: false,
            element,
        } = self.checker.source.argument(left)?
        else {
            return Err(OUTSIDE.into());
        };
        if self.checker.source.argument(left)? != self.checker.source.argument(right)? {
            return Err(OUTSIDE.into());
        }
        let width = unsigned(element.ty())?;
        let read = |view| {
            Value::Read(
                Box::new(View::Argument(view)),
                Box::new(Value::Bound(0)),
                None,
                width,
            )
        };
        let left_len = length(left);
        let right_len = length(right);
        // Extensional scalar sequence equality includes every cell and the
        // lengths. A proper prefix or a distinct view cannot identify an input.
        let pointwise = [left_len.clone(), right_len.clone()]
            .into_iter()
            .any(|extent| {
                [(left, right), (right, left)].into_iter().any(|(a, b)| {
                    scope.knows(&Formula::Bounded {
                        existential: false,
                        extent: extent.clone(),
                        body: Box::new(compare(Comparison::Equal, read(a), read(b))),
                    })
                })
            });
        if !pointwise {
            return Err("ranked call lacks complete immutable sequence equality".into());
        }
        self.checker
            .require_forward(scope, &compare(Comparison::Equal, left_len, right_len))
    }

    fn equal(&mut self, scope: &Scope, left: &Expression<'_>, right: &Expression<'_>) -> Check<()> {
        self.checker.step()?;
        match (left, right) {
            (Expression::Scalar(left), Expression::Scalar(right)) => self.checker.require_forward(
                scope,
                &compare(Comparison::Equal, left.clone(), right.clone()),
            ),
            (Expression::Word(op, width, a, b), Expression::Word(other, bits, x, y))
                if op == other && width == bits =>
            {
                self.equal(scope, a, x)?;
                self.equal(scope, b, y)
            }
            (Expression::Call(model, left), Expression::Call(other, right))
                if std::ptr::eq(*model, *other) =>
            {
                for (a, b) in left.iter().zip(right) {
                    match (a, b) {
                        (Actual::Scalar(a), Actual::Scalar(b)) => self.checker.require_forward(
                            scope,
                            &compare(Comparison::Equal, a.clone(), b.clone()),
                        )?,
                        (Actual::View(a), Actual::View(b)) => self.sequence_equal(scope, *a, *b)?,
                        _ => return Err(OUTSIDE.into()),
                    }
                }
                Ok(())
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    fn prove(&mut self, scope: &Scope, predicate: &Predicate) -> Check<()> {
        match predicate {
            Predicate::And(a, b) => {
                self.prove(scope, a)?;
                self.prove(scope, b)
            }
            Predicate::Quantified(claim) if matches!(claim.action, QuantifiedAction::Claim) => {
                let QuantifiedBody::Compare(Comparison::Equal, a, b) = &claim.formula else {
                    return Err(OUTSIDE.into());
                };
                let a = self.term(scope, self.models, a)?;
                let b = self.term(scope, self.models, b)?;
                self.equal(scope, &a, &b)
            }
            _ => {
                let formula = self.checker.source.formula(predicate, scope)?;
                self.checker.require_forward(scope, &formula)
            }
        }
    }
}

fn length(slot: usize) -> Value {
    Value::Length(Box::new(View::Argument(slot)))
}

pub(crate) fn obligations(
    lemma: &Function,
    models: &[Function],
    types: &super::Types<'_>,
) -> Check<Vec<Judgment>> {
    if lemma.proof.lemma_binding.is_none()
        || lemma.result != Ty::Unit
        || lemma.body.tail.is_some()
        || !lemma.proof.no_trap
        || lemma.host_io
        || !lemma.proof.writes.is_empty()
        || !lemma.mutable_locals.is_empty()
        || !lemma.calls.is_empty()
        || lemma.proof.lemma_rank.is_some()
        || lemma.representation_scope.is_some()
    {
        return Err(OUTSIDE.into());
    }
    let (result, guarantee) = lemma.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    if *result != lemma.parameters {
        return Err(OUTSIDE.into());
    }
    let mut congruence = Congruence {
        checker: Checker {
            source: Source {
                lemma,
                records: super::Records::Declarations(types),
                view_arguments: None,
                ranked_imports: None,
                models: &[],
            },
            symbols: Default::default(),
            roots: Default::default(),
            next: 0,
            remaining: STEPS,
            forward_body: true,
            branch_requirements: false,
            logical_views: false,
        },
        models,
    };
    let mut scope = Scope::default();
    for requirement in &lemma.proof.requires {
        scope.remember(congruence.checker.source.formula(requirement, &scope)?);
    }
    for statement in &lemma.body.statements {
        let Stmt::Assert(pred) = statement else {
            return Err(OUTSIDE.into());
        };
        congruence.prove(&scope, pred)?;
    }
    congruence.prove(&scope, guarantee)?;
    Ok(congruence.checker.roots.into_values().collect())
}
