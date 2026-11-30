// Copyright Bret Taylor

//! Symbolically evaluate the decoder model emitted by verification/CacheStep.lean.

use super::{
    Boundary, Budget, Check, Execution, Linear, MAX_STEPS, Path, Relation, Writes, check_width,
    limit, number, restrict,
};

const MODEL: &str = include_str!("../../../verification/cache-step.model");

#[derive(Clone, Copy)]
enum Operand {
    Constant(u64),
    Input(usize),
    Remaining,
    Byte(u64),
    U16(u64),
}

impl Operand {
    fn read(tokens: &mut std::str::SplitAsciiWhitespace<'_>) -> Check<Self> {
        let kind = tokens.next().ok_or("incomplete cache step model operand")?;
        let mut value = || {
            tokens
                .next()
                .and_then(|token| token.parse::<u64>().ok())
                .ok_or_else(|| "invalid cache step model operand value".to_owned())
        };
        match kind {
            "constant" => Ok(Self::Constant(value()?)),
            "length" => Ok(Self::Input(0)),
            "cursor" => Ok(Self::Input(1)),
            "limit" => Ok(Self::Input(2)),
            "index" => Ok(Self::Input(3)),
            "remaining" => Ok(Self::Remaining),
            "byte" => Ok(Self::Byte(value()?)),
            "u16" => Ok(Self::U16(value()?)),
            _ => Err("unknown cache step model operand".into()),
        }
    }

    fn eval(
        self,
        parameters: &[Linear; 4],
        path: &mut Path,
        boundary: &mut Boundary,
    ) -> Check<Linear> {
        let read = |path: &mut Path, boundary: &mut Boundary, offset: i128| {
            let position = parameters[1].clone().add(number(offset))?;
            boundary.check_view(path, &position, &number(1))?;
            boundary.initial_byte(path, position)
        };
        match self {
            Self::Constant(value) => Ok(number(i128::from(value))),
            Self::Input(index) => Ok(parameters[index].clone()),
            Self::Remaining => {
                let difference = parameters[2].clone().sub(parameters[1].clone())?;
                check_width(path, &difference, 64)?;
                Ok(difference)
            }
            Self::Byte(offset) => read(path, boundary, i128::from(offset)),
            Self::U16(offset) => {
                let low = read(path, boundary, i128::from(offset))?;
                let high = read(path, boundary, i128::from(offset) + 1)?;
                low.add(high.scale(256)?)
            }
        }
    }
}

enum Decision {
    Return([Operand; 4]),
    Branch {
        left: Operand,
        right: Operand,
        relation: Relation,
        yes: Box<Self>,
        no: Box<Self>,
    },
}

impl Decision {
    fn read(tokens: &mut std::str::SplitAsciiWhitespace<'_>, depth: usize) -> Check<Self> {
        if depth == 0 {
            return Err("cache step model exceeds its decision depth".into());
        }
        let operation = tokens
            .next()
            .ok_or("incomplete cache step model decision")?;
        let left = Operand::read(tokens)?;
        let right = Operand::read(tokens)?;
        let relation = match operation {
            "return" => {
                return Ok(Self::Return([
                    left,
                    right,
                    Operand::read(tokens)?,
                    Operand::read(tokens)?,
                ]));
            }
            "less" => Relation::Lt,
            "equal" => Relation::Eq,
            _ => return Err("unknown cache step model decision".into()),
        };
        Ok(Self::Branch {
            left,
            right,
            relation,
            yes: Box::new(Self::read(tokens, depth - 1)?),
            no: Box::new(Self::read(tokens, depth - 1)?),
        })
    }

    fn execute(
        &self,
        parameters: &[Linear; 4],
        mut path: Path,
        boundary: &mut Boundary,
        budget: &mut Budget,
        outcomes: &mut Vec<Execution>,
    ) -> Check<()> {
        budget.step()?;
        match self {
            Self::Return(fields) => {
                let words = fields
                    .iter()
                    .map(|field| field.eval(parameters, &mut path, boundary))
                    .collect::<Check<Vec<_>>>()?;
                outcomes.push(Execution {
                    path,
                    result: Some(words),
                    writes: Writes::new(),
                    slice_writes: Vec::new(),
                    calls: Vec::new(),
                });
                limit(outcomes)
            }
            Self::Branch {
                left,
                right,
                relation,
                yes,
                no,
            } => {
                let left = left.eval(parameters, &mut path, boundary)?;
                let right = right.eval(parameters, &mut path, boundary)?;
                let difference = left.sub(right)?;
                for (relation, decision) in [(*relation, yes), (relation.negate(), no)] {
                    for path in restrict(&path, &difference, relation)? {
                        decision.execute(parameters, path, boundary, budget, outcomes)?;
                    }
                }
                Ok(())
            }
        }
    }
}

pub(super) fn execute(
    parameters: &[Linear],
    path: Path,
    boundary: &mut Boundary,
) -> Check<Vec<Execution>> {
    let parameters = parameters
        .try_into()
        .map_err(|_| "invalid cache step model signature")?;
    let mut tokens = MODEL.split_ascii_whitespace();
    let model = Decision::read(&mut tokens, 16)?;
    if tokens.next().is_some() {
        return Err("trailing tokens in cache step model".into());
    }
    let mut outcomes = Vec::new();
    model.execute(
        parameters,
        path,
        boundary,
        &mut Budget(MAX_STEPS),
        &mut outcomes,
    )?;
    Ok(outcomes)
}
