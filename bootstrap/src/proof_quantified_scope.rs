// Copyright Bret Taylor

//! Resolve free operands of the typed bounded logic in a proof world.

use super::{
    QuantifiedArgument, QuantifiedBody, QuantifiedPlace, QuantifiedSequence, QuantifiedTerm, Term,
};
use crate::linear::Linear;

pub(crate) enum ResolvedSequence<View> {
    View(View),
    Substituted(QuantifiedSequence<Linear, View>),
}

pub(crate) trait QuantifiedScope {
    type View;
    type Error;

    fn charge(&mut self) -> Result<(), Self::Error>;
    fn free(&mut self, term: &Term) -> Result<Linear, Self::Error>;
    fn view(&mut self, place: QuantifiedPlace)
    -> Result<ResolvedSequence<Self::View>, Self::Error>;

    fn index(&mut self, index: usize) -> Result<QuantifiedTerm<Linear, Self::View>, Self::Error> {
        Ok(QuantifiedTerm::Bound(index))
    }

    fn sequence_length(
        &mut self,
        sequence: QuantifiedSequence<Linear, Self::View>,
    ) -> QuantifiedTerm<Linear, Self::View> {
        QuantifiedTerm::SequenceLength(Box::new(sequence))
    }

    fn resolved_term(
        &mut self,
        term: QuantifiedTerm<Linear, Self::View>,
    ) -> Result<QuantifiedTerm<Linear, Self::View>, Self::Error> {
        Ok(term)
    }

    fn term(
        &mut self,
        source: &QuantifiedTerm<Term, QuantifiedPlace>,
    ) -> Result<QuantifiedTerm<Linear, Self::View>, Self::Error> {
        use QuantifiedTerm as T;
        self.charge()?;
        let mut term =
            |source: &QuantifiedTerm<Term, QuantifiedPlace>| self.term(source).map(Box::new);
        let value = match source {
            T::Free(value) => T::Free(self.free(value)?),
            T::Bound(index) => self.index(*index)?,
            T::Read {
                sequence,
                index,
                ty,
                projection,
            } => match self.view(*sequence)? {
                ResolvedSequence::View(view) => T::Read {
                    sequence: view,
                    index: Box::new(self.term(index)?),
                    ty: *ty,
                    projection: *projection,
                },
                ResolvedSequence::Substituted(sequence) => T::SequenceRead {
                    sequence: Box::new(sequence),
                    index: Box::new(self.term(index)?),
                    ty: *ty,
                    projection: *projection,
                },
            },
            T::SequenceRead {
                sequence,
                index,
                ty,
                projection,
            } => T::SequenceRead {
                sequence: Box::new(self.sequence(sequence)?),
                index: Box::new(self.term(index)?),
                ty: *ty,
                projection: *projection,
            },
            T::SequenceLength(sequence) => {
                let view = self.sequence(sequence)?;
                self.sequence_length(view)
            }
            T::WordArgument { value, ty } => T::WordArgument {
                value: term(value)?,
                ty: *ty,
            },
            T::RankedCall {
                binding,
                name,
                arguments,
            } => T::RankedCall {
                binding: *binding,
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|arg| {
                        Ok(match arg {
                            QuantifiedArgument::Integer(value) => {
                                QuantifiedArgument::Integer(self.term(value)?)
                            }
                            QuantifiedArgument::Sequence(value) => {
                                QuantifiedArgument::Sequence(self.sequence(value)?)
                            }
                        })
                    })
                    .collect::<Result<_, Self::Error>>()?,
            },
            T::WordOperation {
                operator,
                width,
                left,
                right,
            } => T::WordOperation {
                operator: *operator,
                width: *width,
                left: term(left)?,
                right: term(right)?,
            },
            T::Add(left, right) => T::Add(term(left)?, term(right)?),
            T::Subtract(left, right) => T::Subtract(term(left)?, term(right)?),
            T::Multiply(left, right) => T::Multiply(term(left)?, term(right)?),
        };
        self.resolved_term(value)
    }

    fn sequence(
        &mut self,
        source: &QuantifiedSequence<Term, QuantifiedPlace>,
    ) -> Result<QuantifiedSequence<Linear, Self::View>, Self::Error> {
        use QuantifiedSequence as S;
        self.charge()?;
        Ok(match source {
            S::View { place, element } => match self.view(*place)? {
                ResolvedSequence::View(place) => S::View {
                    place,
                    element: *element,
                },
                ResolvedSequence::Substituted(value) => value,
            },
            S::Empty { element } => S::Empty { element: *element },
            S::Singleton { element, value } => S::Singleton {
                element: *element,
                value: Box::new(self.term(value)?),
            },
            S::Update {
                sequence,
                index,
                value,
            } => S::Update {
                sequence: Box::new(self.sequence(sequence)?),
                index: Box::new(self.term(index)?),
                value: Box::new(self.term(value)?),
            },
            S::Slice {
                sequence,
                first,
                end,
            } => S::Slice {
                sequence: Box::new(self.sequence(sequence)?),
                first: Box::new(self.term(first)?),
                end: Box::new(self.term(end)?),
            },
            S::Concat { left, right } => S::Concat {
                left: Box::new(self.sequence(left)?),
                right: Box::new(self.sequence(right)?),
            },
        })
    }

    fn formula(
        &mut self,
        source: &QuantifiedBody<Term, QuantifiedPlace>,
    ) -> Result<QuantifiedBody<Linear, Self::View>, Self::Error> {
        use QuantifiedBody as B;
        self.charge()?;
        let mut body =
            |source: &QuantifiedBody<Term, QuantifiedPlace>| self.formula(source).map(Box::new);
        Ok(match source {
            B::Truth(value) => B::Truth(*value),
            B::Compare(comparison, left, right) => {
                B::Compare(*comparison, self.term(left)?, self.term(right)?)
            }
            B::And(left, right) => B::And(body(left)?, body(right)?),
            B::Or(left, right) => B::Or(body(left)?, body(right)?),
            B::If(guard, yes, no) => B::If(body(guard)?, body(yes)?, body(no)?),
            B::Quantify {
                existential,
                extent,
                body,
            } => B::Quantify {
                existential: *existential,
                extent: self.term(extent)?,
                body: Box::new(self.formula(body)?),
            },
        })
    }
}
