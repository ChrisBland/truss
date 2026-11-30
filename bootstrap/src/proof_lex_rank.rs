// Copyright Bret Taylor

//! Abstract lexicographic order on descriptor spellings in a fixed byte view.

use crate::{ir::Ty, linear::Linear};

use super::{
    Check, Checker, Comparison, Predicate, Prop, RangeEquality, Sequence, State, Term, Word,
};

pub(crate) fn exact_lex_bool(slot: usize, guarantee: &Predicate) -> Option<&Predicate> {
    let Predicate::EqualBool(left, right, true) = guarantee else {
        return None;
    };
    for (result, comparison) in [(left, right), (right, left)] {
        if matches!(result.as_ref(), Predicate::Boolean(output) if *output == slot)
            && matches!(comparison.as_ref(), Predicate::Compare(_, left, right)
                if left.is_lex_rank() && right.is_lex_rank())
        {
            return Some(comparison);
        }
    }
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LexRankSpec {
    pub keys: usize,
    pub bytes: usize,
    pub record: Ty,
    pub fields: [usize; 3],
}

#[derive(Debug)]
pub struct LexWitnessSpec {
    pub view: LexRankSpec,
    pub left: Term,
    pub right: Term,
    pub matched: Term,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct LexArena {
    arena_version: usize,
    arena_start: Linear,
    arena_length: Linear,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct LexRankValue {
    arena: LexArena,
    descriptor: [Linear; 3],
}

impl LexArena {
    pub(super) fn new(state: &State, arena: &Sequence, old: bool) -> Check<Self> {
        let origin = state
            .sequence_point(arena, Linear::constant(0), old)?
            .ok_or("lex_rank requires a tracked byte arena")?;
        Ok(Self {
            arena_version: origin.version,
            arena_start: origin.index,
            arena_length: arena.length.clone(),
        })
    }
}

impl Checker<'_> {
    pub(super) fn lex_rank_at(
        &mut self,
        state: &mut State,
        spec: LexRankSpec,
        index: &Term,
        old: bool,
    ) -> Check<Linear> {
        let (keys, index) = self.bounded_index(state, spec.keys, index, old, old)?;
        let arena = LexArena::new(
            state,
            &state.local_at(spec.bytes, old)?.sequence_view()?,
            old,
        )?;
        let words = self.read_lex_record(state, &keys, index, spec.record, old)?;
        let descriptor = Self::lex_fields(&words, spec.fields)?;
        self.lex_rank(&arena, descriptor)
    }

    fn lex_descriptor(
        &mut self,
        state: &mut State,
        keys: &Sequence,
        index: Linear,
        spec: LexRankSpec,
        old: bool,
    ) -> Check<[Linear; 3]> {
        let words = self.read_lex_record(state, keys, index, spec.record, old)?;
        let [offset, length, index] = Self::lex_fields(&words, spec.fields)?;
        for value in [&offset, &length, &index] {
            state.range(value, i128::from(u64::MAX))?;
        }
        Ok([offset, length, index])
    }

    pub(super) fn read_lex_record(
        &mut self,
        state: &mut State,
        keys: &Sequence,
        index: Linear,
        record: Ty,
        old: bool,
    ) -> Check<Vec<Word>> {
        if let Some(point) = state.sequence_point(keys, index.clone(), old)?
            && let Some(reads) = self.record_reads.get(&point.version)
            && !reads.contains_key(&point.index)
        {
            let candidates: Vec<_> = reads.keys().cloned().collect();
            for observed in candidates {
                let difference = point.index.clone().sub(observed.clone())?;
                if state.facts.contains(&difference) && state.facts.contains(&difference.scale(-1)?)
                {
                    state.observed_index_versions.insert(point.version);
                    return Ok(self.record_reads[&point.version][&observed].clone());
                }
            }
        }
        self.read_record_sequence(state, keys, index, record, old)
    }

    pub(super) fn lex_fields(words: &[super::Word], fields: [usize; 3]) -> Check<[Linear; 3]> {
        let read = |at: usize| -> Check<Linear> {
            match words.get(at) {
                Some(Word::Integer(value) | Word::Unknown(value, _)) => Ok(value.clone()),
                _ => Err("byte key field is not an integer word".into()),
            }
        };
        let [offset, length, index] = fields;
        Ok([read(offset)?, read(length)?, read(index)?])
    }

    pub(super) fn existing_lex_rank(
        &self,
        arena: &LexArena,
        descriptor: [Linear; 3],
    ) -> Option<Linear> {
        self.lex_ranks
            .get(&LexRankValue {
                arena: arena.clone(),
                descriptor,
            })
            .cloned()
    }

    pub(super) fn lex_rank(&mut self, arena: &LexArena, descriptor: [Linear; 3]) -> Check<Linear> {
        let value = LexRankValue {
            arena: arena.clone(),
            descriptor,
        };
        if let Some(symbol) = self.lex_ranks.get(&value) {
            return Ok(symbol.clone());
        }
        let symbol = Linear::symbol(self.next_symbol);
        self.next_symbol += 1;
        self.lex_ranks.insert(value, symbol.clone());
        Ok(symbol)
    }

    pub(super) fn apply_lex_witness(
        &mut self,
        mut state: State,
        spec: &LexWitnessSpec,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let rank = spec.view;
        let arena = state.local_at(rank.bytes, old)?.sequence_view()?;
        let (keys, left) = self.bounded_index(&mut state, rank.keys, &spec.left, old, old)?;
        let (_, right) = self.bounded_index(&mut state, rank.keys, &spec.right, old, old)?;
        let a = self.lex_descriptor(&mut state, &keys, left, rank, old)?;
        let b = self.lex_descriptor(&mut state, &keys, right, rank, old)?;
        let matched = self.proof_term(&mut state, &spec.matched, old)?;
        let lengths = a[1].clone().sub(b[1].clone())?;
        let ties = a[2].clone().sub(b[2].clone())?;
        let left_more = a[1].clone().sub(matched.clone())?;
        let right_more = b[1].clone().sub(matched.clone())?;
        for obligation in [
            matched.clone(),
            left_more.clone(),
            right_more.clone(),
            arena.length.clone().sub(a[0].clone())?.sub(a[1].clone())?,
            arena.length.clone().sub(b[0].clone())?.sub(b[1].clone())?,
        ] {
            if !self.cache.search_implication(&state.facts, &obligation)? {
                return Ok(vec![state]);
            }
        }
        let Some(left_start) = state.sequence_point(&arena, a[0].clone(), old)? else {
            return Ok(vec![state]);
        };
        let Some(right_start) = state.sequence_point(&arena, b[0].clone(), old)? else {
            return Ok(vec![state]);
        };
        let range = RangeEquality::bytes(left_start, right_start, matched.clone());
        if !self.range_holds(&state, &range)? {
            return Ok(vec![state]);
        }
        let order_arena = LexArena::new(&state, &arena, old)?;
        let ranks = self
            .lex_rank(&order_arena, a.clone())?
            .sub(self.lex_rank(&order_arena, b.clone())?)?;
        let interior = Prop::And(
            Box::new(Prop::Compare(Comparison::Greater, left_more)),
            Box::new(Prop::Compare(Comparison::Greater, right_more)),
        );
        let mut results = Vec::new();
        for cut in self.assume(state.clone(), &interior, true)? {
            let mut cut = cut;
            if self
                .cache
                .search_implication(&cut.facts, &Linear::constant(-1))?
            {
                continue;
            }
            let left = self.read_sequence(
                &mut cut,
                &arena,
                a[0].clone().add(matched.clone())?,
                Ty::Unsigned(8),
                old,
            )?;
            let right = self.read_sequence(
                &mut cut,
                &arena,
                b[0].clone().add(matched.clone())?,
                Ty::Unsigned(8),
                old,
            )?;
            let next = left.sub(right)?;
            let different = Prop::Compare(Comparison::NotEqual, next.clone());
            if !truth {
                results.extend(self.assume(cut, &different, false)?);
            } else {
                for cut in self.assume(cut, &different, true)? {
                    results.extend(self.lex_order(cut, &ranks, &next, None)?);
                }
            }
        }
        if truth {
            for endpoint in self.assume(state, &interior, false)? {
                results.extend(self.lex_order(endpoint, &ranks, &lengths, Some(&ties))?);
            }
        }
        super::path_limit(&mut results)?;
        Ok(results)
    }

    fn lex_order(
        &mut self,
        state: State,
        ranks: &Linear,
        discriminator: &Linear,
        tie: Option<&Linear>,
    ) -> Check<Vec<State>> {
        let mut branches = Vec::new();
        for direction in [Comparison::Less, Comparison::Greater, Comparison::Equal] {
            let order = Prop::Compare(direction, discriminator.clone());
            for state in self.assume(state.clone(), &order, true)? {
                if direction == Comparison::Equal {
                    if let Some(tie) = tie {
                        branches.extend(self.lex_order(state, ranks, tie, None)?);
                    } else {
                        branches.extend(self.assume(
                            state,
                            &Prop::Compare(Comparison::Equal, ranks.clone()),
                            true,
                        )?);
                    }
                } else {
                    branches.extend(self.assume(
                        state,
                        &Prop::Compare(direction, ranks.clone()),
                        true,
                    )?);
                }
            }
        }
        Ok(branches)
    }
}
