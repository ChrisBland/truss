// Copyright Bret Taylor

//! Check totality of a public ranked definition over immutable entry views.

use super::{Check, Checker, Formula, STEPS, Scope, Source, Value, View, compare, unsigned};
use crate::{
    ir::{Binary, Function},
    portable_affine::Judgment,
    proof::{
        Comparison, QuantifiedArgument, QuantifiedBody, QuantifiedPlace, QuantifiedTerm,
        RankedDefinition, RankedExpression, Term,
    },
};

const OUTSIDE: &str = "model definition is outside the portable ranked fragment";

enum CheckedValue {
    Affine(Value),
    // Unsigned results of total word primitives and well-founded calls.
    // The result width gives no equation about the value itself.
    Word(u8),
}

enum Actual {
    Word(Value),
    Sequence(usize),
}

struct Ranked<'a, 's> {
    checker: Checker<'a, 's>,
    definition: &'a RankedDefinition,
    domain: Vec<Formula>,
    rank: Value,
}

impl Ranked<'_, '_> {
    fn require(&mut self, scope: &Scope, cmp: Comparison, left: Value, right: Value) -> Check<()> {
        self.checker
            .require_forward(scope, &compare(cmp, left, right))
    }

    fn nonnegative(&mut self, scope: &Scope, value: Value) -> Check<()> {
        self.require(scope, Comparison::LessEqual, Value::Integer(0), value)
    }

    fn word(&mut self, scope: &Scope, value: CheckedValue, width: u8) -> Check<()> {
        match value {
            CheckedValue::Word(bits) if bits <= width => Ok(()),
            CheckedValue::Affine(value) => {
                self.nonnegative(scope, value.clone())?;
                self.require(
                    scope,
                    Comparison::LessEqual,
                    value,
                    Value::Integer((1_i128 << width) - 1),
                )
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    fn term(
        &mut self,
        scope: &Scope,
        source: &QuantifiedTerm<Term, QuantifiedPlace>,
    ) -> Check<CheckedValue> {
        self.checker.step()?;
        match source {
            QuantifiedTerm::WordOperation {
                operator,
                width,
                left,
                right,
            } if matches!(operator, Binary::BitXor | Binary::Multiply | Binary::Modulo)
                && matches!(width, 8 | 16 | 32 | 64) =>
            {
                let left = self.term(scope, left)?;
                let right = self.term(scope, right)?;
                if *operator == Binary::Modulo {
                    let CheckedValue::Affine(divisor) = &right else {
                        return Err(OUTSIDE.into());
                    };
                    self.require(scope, Comparison::Less, Value::Integer(0), divisor.clone())?;
                }
                self.word(scope, left, *width)?;
                self.word(scope, right, *width)?;
                Ok(CheckedValue::Word(*width))
            }
            QuantifiedTerm::RankedCall {
                binding,
                name,
                arguments,
            } if *binding == self.definition.binding && name == &self.definition.name => {
                self.recurse(scope, arguments)
            }
            _ => {
                let value = self.checker.source.quantified_value(source, scope, 0)?;
                let value = self.checker.defined_scalar(scope, value)?;
                self.checker.linear(&value)?;
                Ok(CheckedValue::Affine(value))
            }
        }
    }

    fn recurse(
        &mut self,
        scope: &Scope,
        arguments: &[QuantifiedArgument<Term, QuantifiedPlace>],
    ) -> Check<CheckedValue> {
        if arguments.len() != self.definition.parameters.len() {
            return Err(OUTSIDE.into());
        }
        let mut actuals = Vec::with_capacity(arguments.len());
        for (argument, ty) in arguments.iter().zip(&self.definition.parameters) {
            actuals.push(match argument {
                QuantifiedArgument::Integer(value) => {
                    let CheckedValue::Affine(value) = self.term(scope, value)? else {
                        return Err(OUTSIDE.into());
                    };
                    self.word(scope, CheckedValue::Affine(value.clone()), unsigned(*ty)?)?;
                    Actual::Word(value)
                }
                QuantifiedArgument::Sequence(sequence) => {
                    let View::Argument(slot) = self.checker.source.sequence(sequence, scope, 0)?
                    else {
                        return Err(OUTSIDE.into());
                    };
                    if self.checker.source.argument(slot)? != *ty {
                        return Err(OUTSIDE.into());
                    }
                    Actual::Sequence(slot)
                }
            });
        }
        let replace = |value: &Value, _| match value {
            Value::Argument(slot) => match &actuals[*slot] {
                Actual::Word(word) => Some(word.clone()),
                Actual::Sequence(_) => None,
            },
            Value::Length(view) => match view.as_ref() {
                View::Argument(slot) => match actuals[*slot] {
                    Actual::Sequence(actual) => {
                        Some(Value::Length(Box::new(View::Argument(actual))))
                    }
                    Actual::Word(_) => None,
                },
                _ => None,
            },
            _ => None,
        };
        for premise in &self.domain {
            self.checker
                .require_forward(scope, &premise.map(0, &replace))?;
        }
        let next = self.rank.map(0, &replace);
        self.nonnegative(scope, next.clone())?;
        self.require(scope, Comparison::Less, next, self.rank.clone())?;
        Ok(CheckedValue::Word(unsigned(
            self.definition.result.ok_or(OUTSIDE)?,
        )?))
    }

    fn guard(
        &mut self,
        scope: &Scope,
        body: &QuantifiedBody<Term, QuantifiedPlace>,
    ) -> Check<Formula> {
        let formula = self.checker.source.quantified(body, scope, 0)?;
        validate_numeric(&formula)?;
        Ok(formula)
    }

    fn body(&mut self, scope: &Scope, expression: &RankedExpression, width: u8) -> Check<()> {
        self.checker.step()?;
        match expression {
            RankedExpression::Term(value) => {
                let value = self.term(scope, value)?;
                self.word(scope, value, width)
            }
            RankedExpression::If(condition, yes, no) => {
                let guard = self.guard(scope, condition)?;
                for (truth, body) in [(true, yes), (false, no)] {
                    for path in self.checker.when(scope, &guard, truth)? {
                        self.body(&path, body, width)?;
                    }
                }
                Ok(())
            }
        }
    }
}

pub(super) fn validate_scalar(value: &Value) -> Check<()> {
    match value {
        Value::Integer(_) | Value::Argument(_) => Ok(()),
        Value::Length(view) if matches!(view.as_ref(), View::Argument(_)) => Ok(()),
        Value::Add(left, right) | Value::Subtract(left, right) => {
            validate_scalar(left)?;
            validate_scalar(right)
        }
        Value::Scale(value, _) => validate_scalar(value),
        _ => Err(OUTSIDE.into()),
    }
}

pub(super) fn validate_numeric(formula: &Formula) -> Check<()> {
    match formula {
        Formula::Truth(_) => Ok(()),
        Formula::Compare(_, left, right) => {
            validate_scalar(left)?;
            validate_scalar(right)
        }
        Formula::And(left, right) => {
            validate_numeric(left)?;
            validate_numeric(right)
        }
        _ => Err(OUTSIDE.into()),
    }
}

pub(crate) fn obligations(function: &Function, types: &super::Types<'_>) -> Check<Vec<Judgment>> {
    let definition = function.proof.ranked_definition.as_deref().ok_or(OUTSIDE)?;
    let width = unsigned(definition.result.ok_or(OUTSIDE)?)?;
    if function.parameters != definition.parameters.len()
        || function.locals.get(..function.parameters) != Some(definition.parameters.as_slice())
        || function.proof.lemma_binding != Some(definition.binding)
        || !function.proof.no_trap
        || function.host_io
        || !function.proof.writes.is_empty()
        || function.representation_scope.is_some()
    {
        return Err(OUTSIDE.into());
    }
    let source = Source {
        lemma: function,
        models: &[],
        records: super::Records::Declarations(types),
        view_arguments: None,
        ranked_imports: None,
    };
    let mut scope = Scope::default();
    let rank = source.quantified_value(&definition.rank, &scope, 0)?;
    validate_scalar(&rank)?;
    let domain = definition
        .requirements
        .iter()
        .map(|premise| {
            let premise = source.formula(premise, &scope)?;
            validate_numeric(&premise)?;
            Ok(premise)
        })
        .collect::<Check<Vec<_>>>()?;
    for premise in &domain {
        scope.remember(premise.clone());
    }
    let mut ranked = Ranked {
        checker: Checker {
            source,
            symbols: Default::default(),
            roots: Default::default(),
            next: 0,
            remaining: STEPS,
            forward_body: true,
            branch_requirements: false,
            logical_views: false,
        },
        definition,
        domain,
        rank: rank.clone(),
    };
    ranked.nonnegative(&scope, rank)?;
    ranked.body(&scope, &definition.body, width)?;
    Ok(ranked.checker.roots.into_values().collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        elaborate::{Functions, LocalFunctions, proof_models},
        parser::parse_source,
    };

    fn prove(text: &str) -> Check<Vec<[u8; 32]>> {
        let source = parse_source(text)?;
        let mut types =
            super::super::Types::for_contract_declarations(&source).map_err(String::from)?;
        types.set_scope(Some(0));
        types.set_interface(true);
        let [contract] = source.contracts.as_slice() else {
            return Err(OUTSIDE.into());
        };
        let models = [proof_models::collect(contract, None, &mut types).map_err(String::from)?];
        let functions = super::super::super::check_standalone_models(
            &mut types,
            &models,
            &mut Functions::default(),
            &LocalFunctions::new(),
            &super::super::super::DeclarationLinks::default(),
        )
        .map_err(String::from)?;
        let [function] = functions.as_slice() else {
            return Err(OUTSIDE.into());
        };
        obligations(function, &types)?
            .into_iter()
            .map(|judgment| {
                judgment.replay(&judgment.prove()?)?;
                Ok(judgment.key)
            })
            .collect()
    }

    #[test]
    fn proves_the_real_ranked_fingerprint_definition() {
        let word_counts = include_str!("../../library/collections/word-counts/word_counts.truss");
        let (_, definition) = word_counts.split_once("contract WordCounts {").unwrap();
        let (definition, _) = definition
            .split_once("    model lemma same_key_home")
            .unwrap();
        let source = format!("contract WordCounts {{{definition} }}");
        let roots = prove(&source).unwrap();
        assert!(!roots.is_empty());
        for (old, new) in [
            ("key[length - 1]", "key[length]"),
            (
                "key_fingerprint(key, length - 1)",
                "key_fingerprint(key, length)",
            ),
            ("decreases length", "decreases to_natural(length) - 1"),
            ("wrapping_multiply<UInt64>", "wrapping_multiply<UInt8>"),
            ("wrapping_multiply<UInt64>", "word_remainder<UInt64>"),
        ] {
            let mut changed = source.replace(old, new);
            if new.starts_with("word_remainder") {
                changed = changed.replace("1099511628211", "0");
            }
            assert_ne!(source, changed);
            assert!(
                prove(&changed).is_err(),
                "accepted invalid ranked term {new}"
            );
        }
    }

    #[test]
    fn checks_the_domain_of_a_substituted_sequence_argument() {
        let text = r#"contract Pair {
            model function common(left: Seq<UInt8>, right: Seq<UInt8>, n: UInt64) -> UInt8
                requires n <= left.len and right.len == left.len
                decreases n
            { if n == 0 { 0 } else { bitwise_xor<UInt8>(common(right, left, n - 1), left[n - 1]) } }
        }"#;
        assert!(!prove(text).unwrap().is_empty());
        let changed = text.replace(" and right.len == left.len", "");
        assert!(prove(&changed).is_err());
    }
}
