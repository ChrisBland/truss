// Copyright Bret Taylor

//! Resolve source types and generic record bodies with heap continuations.

use super::*;

struct Context {
    aliases: BTreeMap<String, usize>,
    parameters: BTreeMap<String, Ty>,
    scope: Option<usize>,
    interface: bool,
}

struct RecordBuilder<'a> {
    id: usize,
    template: usize,
    source: &'a Record,
    context: usize,
    next: usize,
    offset: usize,
    fields: BTreeMap<&'a str, Field>,
}

enum Job<'a, 'request> {
    Type(&'request Type, usize),
    Array(usize, usize),
    Slice(bool, usize),
    Reference(bool, usize),
    Storage(usize),
    Channel(&'request str, usize),
    Mutex(usize),
    Option(usize),
    Result(usize),
    Generic(usize, usize, usize),
    Record(RecordBuilder<'a>),
    Field(RecordBuilder<'a>),
}

impl<'a> Types<'a> {
    pub(super) fn resolve_type<'request>(
        &mut self,
        root: &'request Type,
        aliases: &TypeAliases<'_>,
        parameters: &TypeParameters<'_>,
    ) -> Check<Ty>
    where
        'a: 'request,
    {
        let original_scope = self.scope;
        let original_interface = self.interface;
        let mut contexts = vec![Context {
            aliases: aliases
                .iter()
                .map(|(name, &value)| ((*name).to_owned(), value))
                .collect(),
            parameters: parameters
                .iter()
                .map(|(name, &value)| ((*name).to_owned(), value))
                .collect(),
            scope: self.scope,
            interface: self.interface,
        }];
        let mut opened = Vec::new();
        let result = (|| -> Check<_> {
            let mut values = Vec::<Ty>::new();
            let mut pending = vec![Job::Type(root, 0)];
            while let Some(job) = pending.pop() {
                let context = match &job {
                    Job::Type(_, context)
                    | Job::Array(_, context)
                    | Job::Slice(_, context)
                    | Job::Reference(_, context)
                    | Job::Storage(context)
                    | Job::Channel(_, context)
                    | Job::Mutex(context)
                    | Job::Option(context)
                    | Job::Result(context)
                    | Job::Generic(_, _, context) => *context,
                    Job::Record(record) | Job::Field(record) => record.context,
                };
                self.scope = contexts[context].scope;
                self.interface = contexts[context].interface;
                match job {
                    Job::Type(ty, context) => match ty {
                        Type::Unit => values.push(Ty::Unit),
                        Type::Bool => values.push(Ty::Bool),
                        Type::UInt8 => values.push(Ty::Unsigned(8)),
                        Type::UInt16 => values.push(Ty::Unsigned(16)),
                        Type::UnsignedWord => values.push(Ty::Unsigned(64)),
                        Type::Named(name) => {
                            values.push(match contexts[context].parameters.get(name).copied() {
                                Some(ty) => ty,
                                None => self.named(name)?,
                            })
                        }
                        Type::Associated(reference) => {
                            let id = self.context_associated(reference, &contexts[context])?;
                            values.push(self.resolve(id)?);
                        }
                        Type::Application(base, arguments) => {
                            let intrinsic = if let Type::Named(name) = base.as_ref() {
                                Some(name.as_str())
                            } else {
                                None
                            };
                            if let Some(
                                name @ ("Storage"
                                | "Mutex"
                                | "Channel"
                                | "Sender"
                                | "Receiver"
                                | "SendResult"
                                | "ReceiveResult"
                                | "ReceiverCloseResult"),
                            ) = intrinsic
                            {
                                let [argument] = arguments.as_slice() else {
                                    return Err(if name == "Storage" {
                                        "Storage expects one element type".into()
                                    } else if name == "Mutex" {
                                        "Mutex expects one state type".into()
                                    } else {
                                        format!("{name} expects one channel element type").into()
                                    });
                                };
                                pending.push(match name {
                                    "Storage" => Job::Storage(context),
                                    "Mutex" => Job::Mutex(context),
                                    _ => Job::Channel(name, context),
                                });
                                pending.push(Job::Type(argument, context));
                            } else {
                                let template = match base.as_ref() {
                                    Type::Named(name)
                                        if !contexts[context].parameters.contains_key(name) =>
                                    {
                                        self.type_id(name)
                                            .ok_or_else(|| format!("unknown generic type {name}"))?
                                    }
                                    Type::Associated(reference) => {
                                        self.context_associated(reference, &contexts[context])?
                                    }
                                    _ => {
                                        return Err(
                                            "type application requires a named generic record"
                                                .into(),
                                        );
                                    }
                                };
                                pending.push(Job::Generic(template, arguments.len(), context));
                                pending.extend(
                                    arguments
                                        .iter()
                                        .rev()
                                        .map(|argument| Job::Type(argument, context)),
                                );
                            }
                        }
                        Type::Array(element, count) => {
                            pending.push(Job::Array(*count, context));
                            pending.push(Job::Type(element, context));
                        }
                        Type::NamedArray(element, count) => {
                            let count = self.constant_length(count)?;
                            pending.push(Job::Array(count, context));
                            pending.push(Job::Type(element, context));
                        }
                        Type::Ref(inner) | Type::MutableRef(inner) => {
                            let mutable = matches!(ty, Type::MutableRef(_));
                            if matches!(inner.as_ref(), Type::Named(name) if name == "Cancellation")
                            {
                                if mutable {
                                    return Err(
                                        "cancellation tokens only admit shared borrows".into()
                                    );
                                }
                                values.push(self.cancellation_reference());
                            } else if let Type::Slice(element) = inner.as_ref() {
                                pending.push(Job::Slice(mutable, context));
                                pending.push(Job::Type(element, context));
                            } else {
                                pending.push(Job::Reference(mutable, context));
                                pending.push(Job::Type(inner, context));
                            }
                        }
                        Type::Result(success, error) => {
                            pending.push(Job::Result(context));
                            pending.push(Job::Type(error, context));
                            pending.push(Job::Type(success, context));
                        }
                        Type::Option(element) => {
                            pending.push(Job::Option(context));
                            pending.push(Job::Type(element, context));
                        }
                        Type::Natural => return Err("unsupported executable type Natural".into()),
                        Type::Slice(_) => return Err("unsupported executable type Slice".into()),
                    },
                    Job::Array(len, _) => {
                        let element = self.copyable_element(values.pop().unwrap())?;
                        values.push(Ty::Array { element, len });
                    }
                    Job::Slice(mutable, _) => {
                        let element = self.copyable_element(values.pop().unwrap())?;
                        values.push(Ty::Slice { element, mutable });
                    }
                    Job::Reference(mutable, _) => {
                        let record = values.pop().unwrap();
                        if !self.is_record(record) {
                            return Err("only slices and records may be borrowed".into());
                        }
                        if self.owns_fields(record) {
                            return Err(
                                "a record containing an owner cannot be borrowed yet".into()
                            );
                        }
                        let Ty::Aggregate { id, words } = record else {
                            unreachable!()
                        };
                        values.push(Ty::RecordRef { id, words, mutable });
                    }
                    Job::Storage(_) => {
                        let element = self.resolved_storage_element(values.pop().unwrap())?;
                        values.push(Ty::Storage { element });
                    }
                    Job::Channel(name, _) => {
                        let element = self.resolved_storage_element(values.pop().unwrap())?;
                        if element.ty().words() > 7 {
                            return Err("a channel payload may occupy up to seven words".into());
                        }
                        values.push(self.channel_type(name, element)?);
                    }
                    Job::Mutex(_) => {
                        let state = values.pop().unwrap();
                        values.push(self.mutex_type(state)?);
                    }
                    Job::Option(_) => {
                        let element = values.pop().unwrap();
                        values.push(self.option(element)?);
                    }
                    Job::Result(_) => {
                        let error = values.pop().unwrap();
                        let success = values.pop().unwrap();
                        values.push(self.result(success, error)?);
                    }
                    Job::Generic(template, count, _) => {
                        let arguments = values.split_off(values.len() - count);
                        let Declaration::Record(record) = self.declarations[template] else {
                            return Err("only generic records accept type arguments".into());
                        };
                        if arguments.is_empty() || arguments.len() != record.type_parameters.len() {
                            return Err(format!(
                                "record {} expects {} type arguments",
                                record.name,
                                record.type_parameters.len()
                            )
                            .into());
                        }
                        if arguments
                            .iter()
                            .any(|ty| ty.borrow_mutability().is_some() || *ty == Ty::Unit)
                        {
                            return Err(
                                "generic records require non-borrowed value type arguments".into(),
                            );
                        }
                        if let Some(&id) = self
                            .specialization_index
                            .get(&(template, arguments.clone()))
                        {
                            let layout = self.layouts[id].as_ref().ok_or_else(|| {
                                format!("recursive executable layout for {}", record.name)
                            })?;
                            values.push(Ty::Aggregate {
                                id,
                                words: layout.words,
                            });
                            continue;
                        }
                        if !self.visiting_templates.insert(template) {
                            return Err(
                                format!("recursive executable layout for {}", record.name).into()
                            );
                        }
                        if record.fields.is_empty() {
                            return Err(format!(
                                "record {} requires at least one field",
                                record.name
                            )
                            .into());
                        }
                        let id = self.layouts.len();
                        self.specialization_index
                            .insert((template, arguments.clone()), id);
                        self.specialization_by_id
                            .insert(id, self.specializations.len());
                        self.specializations.push((template, arguments.clone(), id));
                        self.layouts.push(None);
                        self.visiting.insert(id);
                        opened.push((id, template));
                        let scope = self.scopes.get(&template).copied();
                        let context = contexts.len();
                        contexts.push(Context {
                            aliases: BTreeMap::new(),
                            parameters: record
                                .type_parameters
                                .iter()
                                .cloned()
                                .zip(arguments)
                                .collect(),
                            scope,
                            interface: scope.is_some() && !self.private_records.contains(&template),
                        });
                        pending.push(Job::Record(RecordBuilder {
                            id,
                            template,
                            source: record,
                            context,
                            next: 0,
                            offset: 0,
                            fields: BTreeMap::new(),
                        }));
                    }
                    Job::Record(record) => {
                        if record.next == record.source.fields.len() {
                            let words = Self::words(&record.source.name, record.offset)?;
                            self.layouts[record.id] = Some(Layout {
                                name: &record.source.name,
                                words,
                                shape: Shape::Record(record.fields),
                            });
                            self.visiting.remove(&record.id);
                            self.visiting_templates.remove(&record.template);
                            values.push(Ty::Aggregate {
                                id: record.id,
                                words,
                            });
                        } else {
                            let source = &record.source.fields[record.next].ty;
                            let context = record.context;
                            pending.push(Job::Field(record));
                            pending.push(Job::Type(source, context));
                        }
                    }
                    Job::Field(mut record) => {
                        let ty = values.pop().unwrap();
                        let field = &record.source.fields[record.next];
                        let value = self.field(ty, &mut record.offset, true)?;
                        if record.fields.insert(field.name.as_str(), value).is_some() {
                            return Err(format!(
                                "duplicate record field {}.{}",
                                record.source.name, field.name
                            )
                            .into());
                        }
                        record.next += 1;
                        pending.push(Job::Record(record));
                    }
                }
            }
            Ok(values.pop().unwrap())
        })();
        self.scope = original_scope;
        self.interface = original_interface;
        for (id, template) in opened {
            self.visiting.remove(&id);
            self.visiting_templates.remove(&template);
        }
        result
    }

    fn context_associated(&self, reference: &AssociatedType, context: &Context) -> Check<usize> {
        let scope = context
            .aliases
            .get(&reference.alias)
            .copied()
            .ok_or_else(|| {
                format!(
                    "unknown import alias {} in associated type {}.{}",
                    reference.alias, reference.alias, reference.name
                )
            })?;
        self.scoped_names
            .get(&(scope, reference.name.as_str()))
            .copied()
            .filter(|id| !self.private_records.contains(id))
            .ok_or_else(|| {
                format!(
                    "unknown associated type {}.{}",
                    reference.alias, reference.name
                )
                .into()
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_deep_type_arguments_without_native_recursion() {
        let source = crate::parser::parse_source(
            "record Phantom<Element> { tag: UInt8 } function main() -> UInt8 { 0 }",
        )
        .unwrap();
        let mut types = Types::new(&source, &[], &BindingScopes::new()).unwrap();
        let mut ty = Type::UInt8;
        for _ in 0..20_000 {
            ty = Type::Application(Box::new(Type::Named("Phantom".into())), vec![ty]);
        }
        let resolved = types.ty(&ty, &TypeAliases::new()).unwrap();
        assert!(matches!(resolved, Ty::Aggregate { words: 1, .. }));
        assert_eq!(types.specializations.len(), 20_000);
        let diagnostic = types.describe(resolved);
        assert!(diagnostic.starts_with("Phantom<Phantom<Phantom<Aggregate"));
        assert!(diagnostic.len() < 100);
    }

    #[test]
    fn resolves_long_generic_record_body_families_without_native_recursion() {
        let mut source = String::new();
        for index in 0..4096 {
            source.push_str(&format!(
                "record Layer{index}<Element> {{ next: Layer{}<Element> }}\n",
                index + 1
            ));
        }
        source.push_str("record Layer4096<Element> { tag: UInt8 } function main() -> UInt8 { 0 }");
        let source = crate::parser::parse_source(&source).unwrap();
        let mut types = Types::new(&source, &[], &BindingScopes::new()).unwrap();
        let ty = Type::Application(Box::new(Type::Named("Layer0".into())), vec![Type::UInt8]);
        assert!(matches!(
            types.ty(&ty, &TypeAliases::new()).unwrap(),
            Ty::Aggregate { words: 1, .. }
        ));
        assert_eq!(types.specializations.len(), 4097);
    }

    #[test]
    fn deep_layout_metadata_uses_heap_worklists() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut source = String::new();
                for index in 0..20_000 {
                    source.push_str(&format!(
                        "record Layer{index} {{ next: Layer{} }}\n",
                        index + 1
                    ));
                }
                source.push_str("record Layer20000 { tag: UInt8 }\n");
                let source = crate::parser::parse_source(&source).unwrap();
                let mut types = Types::new(&source, &[], &BindingScopes::new()).unwrap();
                let ty = types.named_layout("Layer0").unwrap();
                assert!(types.task_transferable(ty));
                assert!(types.flat_record_element(ty));
                assert!(types.copyable_element(ty).is_ok());
                let tail = types.type_id("Layer20000").unwrap();
                let Shape::Record(fields) = &mut types.layouts[tail].as_mut().unwrap().shape else {
                    unreachable!()
                };
                fields.get_mut("tag").unwrap().ty = Ty::RecordRef {
                    id: tail,
                    words: 1,
                    mutable: false,
                };
                assert!(!types.task_transferable(ty));
                assert!(!types.flat_record_element(ty));
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
