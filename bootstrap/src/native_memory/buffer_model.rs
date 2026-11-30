// Copyright Bret Taylor

//! Check a bounded buffer's public observations against its concrete typed body.

use super::{
    Boundary, Budget, Check, Execution, Linear, MAX_REGION_BYTES, MAX_STEPS, Path, RegionLayout,
    Relation, check_width, constrain_width, equal, implies, number, possible, restrict, source,
};
use crate::ir::{BufferModel, Program, Ty};

struct Dimensions {
    path: Path,
    capacity: Linear,
    length: Linear,
}

struct Read {
    path: Path,
    present: Linear,
    value: Linear,
    initialized: Linear,
}

#[derive(Clone, Copy)]
enum Update {
    Grow,
    Append,
}

struct Checker<'a> {
    program: &'a Program,
    model: &'a BufferModel,
    boundary: Boundary,
    budget: Budget,
}

pub(super) fn verify(program: &Program, model: &BufferModel) -> Check<()> {
    let words = check_signatures(program, model)?;
    let mut checker = Checker {
        program,
        model,
        boundary: Boundary {
            layout: RegionLayout::Record {
                words,
                cells: Default::default(),
                arrays: Some(Vec::new()),
            },
            read: false,
            write: false,
            slice_reads: Default::default(),
        },
        budget: Budget(MAX_STEPS),
    };
    checker.check_observations()?;
    checker.check_update(Update::Grow)?;
    checker.check_update(Update::Append)
}

fn check_signatures(program: &Program, model: &BufferModel) -> Check<u8> {
    let capacity = program
        .functions
        .get(model.capacity)
        .ok_or("buffer model has no capacity function")?;
    let Some(&Ty::RecordRef { id, words, .. }) = capacity.locals.first() else {
        return Err("buffer model requires an opaque owner record".into());
    };
    let scope = program
        .opaque_types
        .get(&id)
        .copied()
        .ok_or("buffer model requires an opaque owner record")?;
    if !(1..=MAX_REGION_BYTES as u8 / 8).contains(&words) {
        return Err("buffer owner layout exceeds the checker capacity".into());
    }
    for (function, mutable, argument, result) in [
        (model.capacity, false, None, Some(Ty::Unsigned(64))),
        (model.length, false, None, Some(Ty::Unsigned(64))),
        (model.read, false, Some(Ty::Unsigned(64)), None),
        (model.grow, true, Some(Ty::Unsigned(64)), Some(Ty::Bool)),
        (model.append, true, Some(Ty::Unsigned(8)), Some(Ty::Bool)),
    ] {
        let function = program
            .functions
            .get(function)
            .ok_or("buffer model references an unknown function")?;
        let owner = Ty::RecordRef { id, words, mutable };
        let mut parameters = vec![owner];
        parameters.extend(argument);
        if function.representation_scope != Some(scope)
            || function.host_io
            || function.locals.len() > 80
            || !function.proof.requires.is_empty()
            || (!mutable && !function.proof.writes.is_empty())
            || function.locals.get(..function.parameters) != Some(parameters.as_slice())
            || match result {
                Some(ty) => function.result != ty,
                None => !matches!(function.result, Ty::Aggregate { words: 3, .. }),
            }
        {
            return Err(format!(
                "unsupported buffer model signature for {}",
                function.name
            ));
        }
    }
    Ok(words)
}

impl Checker<'_> {
    fn run(
        &mut self,
        id: usize,
        argument: Option<&Linear>,
        path: Path,
        previous: Option<&Execution>,
    ) -> Check<Vec<Execution>> {
        let function = &self.program.functions[id];
        self.boundary.read = function.reads.contains(&0);
        self.boundary.write = function.proof.writes.contains(&0);
        let mut locals = vec![None; function.locals.len()];
        locals[0] = Some(source::Value::Record);
        if let Some(argument) = argument {
            locals[1] = Some(source::Value::number(argument.clone()));
        }
        let outcomes = source::execute_with_memory(
            function,
            locals,
            path,
            &mut self.boundary,
            &self.program.functions,
            previous,
            &mut self.budget,
        )
        .map_err(|error| format!("buffer model execution of {}: {error}", function.name))?;
        if outcomes.is_empty() {
            return Err(format!(
                "buffer model found no outcome for {}",
                function.name
            ));
        }
        Ok(outcomes)
    }

    fn dimensions(&mut self, path: Path, previous: Option<&Execution>) -> Check<Vec<Dimensions>> {
        let mut dimensions = Vec::new();
        for capacity in self.run(self.model.capacity, None, path, previous)? {
            let capacity_word = result_word(&capacity, "capacity")?;
            for length in self.run(self.model.length, None, capacity.path.clone(), previous)? {
                let length_word = result_word(&length, "length")?;
                let path = length.path;
                let upper = number(i128::from(self.model.limit)).sub(capacity_word.clone())?;
                let fits = capacity_word.clone().sub(length_word.clone())?;
                if !implies(&path, &upper)? || !implies(&path, &fits)? {
                    return Err("buffer dimensions exceed the declared capacity limit".into());
                }
                dimensions.push(Dimensions {
                    path,
                    capacity: capacity_word.clone(),
                    length: length_word,
                });
                super::limit(&dimensions)?;
            }
        }
        Ok(dimensions)
    }

    fn read(
        &mut self,
        index: &Linear,
        path: Path,
        previous: Option<&Execution>,
    ) -> Check<Vec<Read>> {
        self.run(self.model.read, Some(index), path, previous)?
            .into_iter()
            .map(|execution| {
                let Some([present, value, initialized]) = execution.result.as_deref() else {
                    return Err("buffer read must return its three observation fields".into());
                };
                check_width(&execution.path, present, 1)?;
                check_width(&execution.path, value, 8)?;
                check_width(&execution.path, initialized, 64)?;
                Ok(Read {
                    path: execution.path,
                    present: present.clone(),
                    value: value.clone(),
                    initialized: initialized.clone(),
                })
            })
            .collect()
    }

    fn check_observations(&mut self) -> Check<()> {
        let index = Linear::symbol(0);
        let mut path = Path::new();
        constrain_width(&mut path, &index, 64)?;
        for dimensions in self.dimensions(path, None)? {
            let relative = index.clone().sub(dimensions.length.clone())?;
            for read in self.read(&index, dimensions.path, None)? {
                if !equal(&read.path, &read.initialized, &dimensions.length)? {
                    return Err("buffer read extent differs from observed length".into());
                }
                for (relation, expected) in [(Relation::Lt, 1), (Relation::Ge, 0)] {
                    for path in restrict(&read.path, &relative, relation)? {
                        if !equal(&path, &read.present, &number(expected))? {
                            return Err(
                                "buffer read presence disagrees with the initialized prefix".into(),
                            );
                        }
                        if expected == 0 && !equal(&path, &read.value, &number(0))? {
                            return Err("absent buffer read exposes a byte value".into());
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn check_update(&mut self, update: Update) -> Check<()> {
        let (id, width, name) = match update {
            Update::Grow => (self.model.grow, 64, "grow"),
            Update::Append => (self.model.append, 8, "append"),
        };
        let argument = Linear::symbol(1);
        let mut path = Path::new();
        constrain_width(&mut path, &argument, width)?;
        for execution in self.run(id, Some(&argument), path, None)? {
            let result = result_word(&execution, name)?;
            check_width(&execution.path, &result, 1)?;
            if execution.wrote() && !restrict(&execution.path, &result, Relation::Eq)?.is_empty() {
                return Err(format!("failed buffer {name} writes to the owner"));
            }
            let success = result.sub(number(1))?;
            for path in restrict(&execution.path, &success, Relation::Eq)? {
                for before in self.dimensions(path, None)? {
                    for after in self.dimensions(before.path.clone(), Some(&execution))? {
                        self.check_success(update, &argument, &execution, &before, after)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn check_success(
        &mut self,
        update: Update,
        argument: &Linear,
        execution: &Execution,
        before: &Dimensions,
        after: Dimensions,
    ) -> Check<()> {
        let path = after.path;
        match update {
            Update::Grow => {
                if !implies(&path, &after.capacity.sub(argument.clone())?)? {
                    return Err("successful grow capacity is below the request".into());
                }
                if !equal(&path, &before.length, &after.length)? {
                    return Err("successful grow changes initialized length".into());
                }
            }
            Update::Append => {
                if !equal(&path, &before.capacity, &after.capacity)? {
                    return Err("successful append changes buffer capacity".into());
                }
                let expected = before.length.clone().add(number(1))?;
                if !equal(&path, &expected, &after.length)? {
                    return Err("successful append does not increment initialized length".into());
                }
                for mut appended in self.read(&before.length, path.clone(), Some(execution))? {
                    self.boundary.reconcile_reads(&mut appended.path)?;
                    if possible(&appended.path)?
                        && (!equal(&appended.path, &appended.present, &number(1))?
                            || !equal(&appended.path, &appended.value, argument)?)
                    {
                        return Err("successful append does not store the supplied byte".into());
                    }
                }
            }
        }

        let index = Linear::symbol(0);
        let mut path = path;
        constrain_width(&mut path, &index, 64)?;
        let relative = index.clone().sub(before.length.clone())?;
        for path in restrict(&path, &relative, Relation::Lt)? {
            for old in self.read(&index, path, None)? {
                for mut new in self.read(&index, old.path.clone(), Some(execution))? {
                    self.boundary.reconcile_reads(&mut new.path)?;
                    if possible(&new.path)?
                        && (!equal(&new.path, &new.present, &number(1))?
                            || !equal(&new.path, &old.value, &new.value)?)
                    {
                        let name = match update {
                            Update::Grow => "grow",
                            Update::Append => "append",
                        };
                        return Err(format!("successful {name} changes an initialized byte"));
                    }
                }
            }
        }
        Ok(())
    }
}

fn result_word(execution: &Execution, name: &str) -> Check<Linear> {
    match execution.result.as_deref() {
        Some([word]) => Ok(word.clone()),
        _ => Err(format!("buffer {name} must return a scalar result")),
    }
}
