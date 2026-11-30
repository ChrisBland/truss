// Copyright Bret Taylor

// A point fact records the checked value at one content version. It neither
// moves the element nor introduces another handle to an owned resource.
use super::*;

const ELEMENT_FACT_LIMIT: usize = 32;

#[derive(Clone)]
struct ElementWord {
    word: Word,
    region_version: Option<usize>,
}

#[derive(Clone)]
pub(super) struct StoredElement {
    point: SequencePoint,
    element: Element,
    value: Vec<ElementWord>,
}

#[derive(Clone)]
pub(super) struct ElementValueEquality {
    element: Element,
    left: Vec<ElementWord>,
    right: Vec<ElementWord>,
}

impl Checker<'_> {
    pub(super) fn record_stored_element(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: &Linear,
        element: Element,
        value: Value,
    ) -> Check<()> {
        if state.stored_elements.len() < ELEMENT_FACT_LIMIT
            && let Some(point) = state.sequence_point(view, index.clone(), false)?
        {
            let value = self.pack_words(value, element.ty())?;
            let value = freeze_element_words(state, value, false)?;
            state.stored_elements.push(StoredElement {
                point,
                element,
                value,
            });
        }
        Ok(())
    }

    pub(super) fn apply_stored_element(
        &mut self,
        mut state: State,
        owner: ProofStorage,
        index: &Term,
        value: ProofStorage,
        element: Element,
        assume: bool,
    ) -> Check<Vec<State>> {
        let storage = state.storage_owner(owner, element)?;
        let index = self.proof_term(&mut state, index, false)?;
        let upper = storage
            .initialized
            .length
            .clone()
            .sub(index.clone())?
            .sub(Linear::constant(1))?;
        let bounds = [index.clone(), upper];
        if assume {
            for bound in bounds {
                let Some(bounded) = state.add_fact(bound) else {
                    return Ok(Vec::new());
                };
                state = bounded;
            }
        } else {
            for bound in bounds {
                self.prove_nonnegative(&state, &bound, "stored_element index must be initialized")?;
            }
        }
        let Some(point) = state.sequence_point(&storage.initialized, index.clone(), owner.old)?
        else {
            return Ok(vec![state]);
        };
        let words = self.element_words(&state, value, element)?;
        if assume {
            if state.stored_elements.len() < ELEMENT_FACT_LIMIT {
                state.stored_elements.push(StoredElement {
                    point,
                    element,
                    value: words,
                });
            }
            return Ok(vec![state]);
        }
        for known in &state.stored_elements {
            if known.element == element
                && known.point.version == point.version
                && self.equal_index(&state, &known.point.index, &point.index)?
                && self.same_stored_words(&state, &words, &known.value)?
            {
                return Ok(Vec::new());
            }
        }
        let actual = if element.owned() {
            let mut actual = None;
            for (at, value) in &storage.owned_elements {
                if self.equal_index(&state, at, &index)? {
                    actual = Some(self.pack_words(value.clone(), element.ty())?);
                    break;
                }
            }
            actual
        } else if matches!(element, Element::Record { .. }) {
            Some(self.read_record_point(&mut state, point, element.ty())?)
        } else {
            let value = self.read_sequence(
                &mut state,
                &storage.initialized,
                index,
                element.ty(),
                owner.old,
            )?;
            Some(vec![Word::Integer(value)])
        };
        if let Some(actual) = actual {
            let actual = freeze_element_words(&state, actual, owner.old)?;
            if self.same_stored_words(&state, &words, &actual)? {
                return Ok(Vec::new());
            }
        }
        Ok(vec![state])
    }

    pub(super) fn apply_element_value(
        &mut self,
        mut state: State,
        left: ProofStorage,
        right: ProofStorage,
        element: Element,
        assume: bool,
    ) -> Check<Vec<State>> {
        let left = self.element_words(&state, left, element)?;
        let right = self.element_words(&state, right, element)?;
        if assume {
            if state.element_values.len() < ELEMENT_FACT_LIMIT {
                state.element_values.push(ElementValueEquality {
                    element,
                    left,
                    right,
                });
            }
            return Ok(vec![state]);
        }
        if self.same_stored_words(&state, &left, &right)? {
            return Ok(Vec::new());
        }
        for fact in &state.element_values {
            if fact.element == element
                && (self.same_stored_words(&state, &left, &fact.left)?
                    && self.same_stored_words(&state, &right, &fact.right)?
                    || self.same_stored_words(&state, &left, &fact.right)?
                        && self.same_stored_words(&state, &right, &fact.left)?)
            {
                return Ok(Vec::new());
            }
        }
        Ok(vec![state])
    }

    fn element_words(
        &mut self,
        state: &State,
        value: ProofStorage,
        element: Element,
    ) -> Check<Vec<ElementWord>> {
        let words = if let Some(offset) = value.offset {
            (offset..offset + element.ty().words())
                .map(|offset| state.field_word(value.local, offset, value.old))
                .collect::<Check<_>>()?
        } else {
            self.pack_words(state.local_at(value.local, value.old)?, element.ty())?
        };
        freeze_element_words(state, words, value.old)
    }

    fn same_stored_words(
        &mut self,
        state: &State,
        left: &[ElementWord],
        right: &[ElementWord],
    ) -> Check<bool> {
        if left.len() != right.len() {
            return Ok(false);
        }
        for (left, right) in left.iter().zip(right) {
            if left.region_version != right.region_version {
                return Ok(false);
            }
            let same = match (&left.word, &right.word) {
                (Word::Unknown(left, left_id), Word::Unknown(right, right_id)) => {
                    left_id == right_id && left == right
                }
                (Word::Integer(left), Word::Integer(right)) => {
                    self.equal_index(state, left, right)?
                }
                (Word::Boolean(left), Word::Boolean(right)) => {
                    let equal =
                        Prop::EqualBool(Box::new(left.clone()), Box::new(right.clone()), true);
                    self.assume(state.clone(), &equal, false)?.is_empty()
                }
                (Word::Region(left), Word::Region(right)) => {
                    left.stable.is_some()
                        && left.stable == right.stable
                        && self.equal_index(state, &left.length, &right.length)?
                }
                (Word::TypedStorage(left), Word::TypedStorage(right)) => {
                    left.initialized.stable.is_some()
                        && left.initialized.stable == right.initialized.stable
                        && self.equal_index(
                            state,
                            &left.initialized.length,
                            &right.initialized.length,
                        )?
                        && self.equal_index(state, &left.capacity, &right.capacity)?
                }
                _ => false,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

// Some private packed arrays are represented by a region descriptor. An
// unchanged descriptor alone does not establish the packed value after a write.
fn freeze_element_words(state: &State, words: Vec<Word>, old: bool) -> Check<Vec<ElementWord>> {
    words
        .into_iter()
        .map(|word| {
            let region_version = if let Word::Region(view) = &word {
                state
                    .sequence_point(view, Linear::constant(0), old)?
                    .map(|point| point.version)
            } else {
                None
            };
            Ok(ElementWord {
                word,
                region_version,
            })
        })
        .collect()
}
