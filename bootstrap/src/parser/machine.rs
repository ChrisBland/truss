// Copyright Bret Taylor

//! Explicit parser continuations. The legacy recursive parser is retained only
//! in tests as a grammar/evaluation-order oracle during the stack migration.

use super::*;

type ParsedValues = (Vec<Parsed<Expr>>, Vec<Parsed<Block>>);

enum TypeJob {
    Parse,
    Reference(bool),
    Array,
    Unary(&'static str),
    ResultFirst,
    ResultLast(Type),
    Arguments(Type, Vec<Type>),
    Argument(Type, Vec<Type>),
}

#[derive(Default)]
struct BlockBuilder {
    statements: Vec<Statement>,
    depth: usize,
}
struct CallBuilder {
    path: Vec<String>,
    types: Vec<Type>,
    args: Vec<Expr>,
    depth: usize,
    position: Position,
    start: usize,
}
struct ArrayBuilder {
    values: Vec<Expr>,
    depth: usize,
    position: Position,
}
struct RecordBuilder {
    qualifier: Option<String>,
    name: String,
    fields: Vec<(String, Expr)>,
    depth: usize,
    position: Position,
}
struct MatchBuilder {
    value: Parsed<Expr>,
    arms: Vec<(Pattern, Block)>,
    depth: usize,
    position: Position,
}
struct WhileBuilder {
    block: BlockBuilder,
    condition: Expr,
    invariants: Vec<Expr>,
    decreases: Option<Expr>,
    locations: Option<Box<LoopLocations>>,
    depth: usize,
}

enum Job {
    Expression(u8),
    Rest(u8, usize),
    Binary(u8, usize, Op, Parsed<Expr>, Position),
    Operand,
    Unary(&'static str, Position, usize),
    Primary,
    Postfix(usize),
    Parenthesized,
    Index(Parsed<Expr>, Position, usize),
    Slice(Parsed<Expr>, Parsed<Expr>, Position, usize),
    CallNext(CallBuilder),
    CallArgument(CallBuilder),
    ArrayFirst(Position),
    ArrayNext(ArrayBuilder),
    ArrayValue(ArrayBuilder),
    RecordNext(RecordBuilder),
    RecordValue(RecordBuilder, String),
    IfCondition(Position),
    IfThen(Parsed<Expr>, Position),
    IfElse(Parsed<Expr>, Parsed<Block>, Position),
    IfElseIf(Parsed<Expr>, Parsed<Block>, Position),
    MatchValue(Position),
    MatchNext(MatchBuilder),
    MatchBlock(MatchBuilder, Pattern),
    MatchExpression(MatchBuilder, Pattern),
    Block,
    BlockNext(BlockBuilder),
    Let(BlockBuilder, String, Option<Type>, bool),
    Return(BlockBuilder, usize),
    Statement(BlockBuilder, Position),
    Assignment(BlockBuilder, Parsed<Expr>),
    WhileCondition(BlockBuilder, usize, usize),
    WhileClauses(WhileBuilder),
    WhileInvariant(WhileBuilder, usize),
    WhileDecreases(WhileBuilder, usize),
    WhileBody(WhileBuilder),
    Proof(BlockBuilder, bool),
}

impl Parser {
    fn machine_parent(
        &self,
        value: Expr,
        depth: usize,
        position: Position,
    ) -> Result<Parsed<Expr>, String> {
        let depth = depth
            .checked_add(1)
            .ok_or_else(|| position.error("expression depth exceeds the address space"))?;
        Ok(Parsed { value, depth })
    }

    pub(super) fn iterative_type(&mut self) -> Result<Type, String> {
        let mut pending = vec![TypeJob::Parse];
        let mut values = Vec::<Type>::new();
        while let Some(job) = pending.pop() {
            match job {
                TypeJob::Parse => {
                    if self.take("&") {
                        let mutable = self.take("mutable");
                        pending.push(TypeJob::Reference(mutable));
                        pending.push(TypeJob::Parse);
                    } else if self.take("(") {
                        self.expect(")")?;
                        values.push(Type::Unit);
                    } else if self.take("[") {
                        pending.push(TypeJob::Array);
                        pending.push(TypeJob::Parse);
                    } else {
                        let name = self.identifier()?;
                        if self.take(".") {
                            let base = Type::Associated(self.associated_type(name)?);
                            if self.take("<") {
                                pending.push(TypeJob::Arguments(base, Vec::new()));
                            } else {
                                values.push(base);
                            }
                            continue;
                        }
                        match name.as_str() {
                            "UInt8" => values.push(Type::UInt8),
                            "UInt16" => values.push(Type::UInt16),
                            "UnsignedWord" => values.push(Type::UnsignedWord),
                            "Natural" => values.push(Type::Natural),
                            "Bool" => values.push(Type::Bool),
                            "Slice" | "Option" => {
                                self.expect("<")?;
                                pending.push(TypeJob::Unary(if name == "Slice" {
                                    "Slice"
                                } else {
                                    "Option"
                                }));
                                pending.push(TypeJob::Parse);
                            }
                            "Result" => {
                                self.expect("<")?;
                                pending.push(TypeJob::ResultFirst);
                                pending.push(TypeJob::Parse);
                            }
                            _ => {
                                let base = Type::Named(name);
                                if self.take("<") {
                                    pending.push(TypeJob::Arguments(base, Vec::new()));
                                } else {
                                    values.push(base);
                                }
                            }
                        }
                    }
                }
                TypeJob::Reference(mutable) => {
                    let ty = values.pop().unwrap();
                    values.push(if mutable {
                        Type::MutableRef(Box::new(ty))
                    } else {
                        Type::Ref(Box::new(ty))
                    });
                }
                TypeJob::Array => {
                    let ty = values.pop().unwrap();
                    self.expect(";")?;
                    let count = self.array_count()?;
                    self.expect("]")?;
                    values.push(match count {
                        ArrayCount::Literal(count) => Type::Array(Box::new(ty), count),
                        ArrayCount::Named(count) => Type::NamedArray(Box::new(ty), count),
                    });
                }
                TypeJob::Unary(kind) => {
                    let ty = values.pop().unwrap();
                    self.expect(">")?;
                    values.push(if kind == "Slice" {
                        Type::Slice(Box::new(ty))
                    } else {
                        Type::Option(Box::new(ty))
                    });
                }
                TypeJob::ResultFirst => {
                    let ty = values.pop().unwrap();
                    self.expect(",")?;
                    pending.push(TypeJob::ResultLast(ty));
                    pending.push(TypeJob::Parse);
                }
                TypeJob::ResultLast(success) => {
                    let failure = values.pop().unwrap();
                    self.expect(">")?;
                    values.push(Type::Result(Box::new(success), Box::new(failure)));
                }
                TypeJob::Arguments(base, arguments) => {
                    if self.take(">") {
                        self.finish_type_arguments(base, arguments, &mut values)?;
                    } else {
                        pending.push(TypeJob::Argument(base, arguments));
                        pending.push(TypeJob::Parse);
                    }
                }
                TypeJob::Argument(base, mut arguments) => {
                    arguments.push(values.pop().unwrap());
                    if self.take(",") {
                        pending.push(TypeJob::Arguments(base, arguments));
                    } else {
                        self.expect(">")?;
                        self.finish_type_arguments(base, arguments, &mut values)?;
                    }
                }
            }
        }
        Ok(values.pop().unwrap())
    }

    fn finish_type_arguments(
        &self,
        base: Type,
        arguments: Vec<Type>,
        values: &mut Vec<Type>,
    ) -> Result<(), String> {
        if arguments.is_empty() || arguments.len() > 8 {
            return Err(self
                .current()
                .position
                .error("a type application needs one to eight type arguments"));
        }
        values.push(Type::Application(Box::new(base), arguments));
        Ok(())
    }

    pub(super) fn iterative_expression(&mut self, precedence: u8) -> Result<Parsed<Expr>, String> {
        let (mut expressions, _) = self.syntax_machine(Job::Expression(precedence))?;
        Ok(expressions.pop().unwrap())
    }

    pub(super) fn iterative_block(&mut self) -> Result<Parsed<Block>, String> {
        let (_, mut blocks) = self.syntax_machine(Job::Block)?;
        Ok(blocks.pop().unwrap())
    }

    fn complete_call(
        &self,
        call: CallBuilder,
        values: &mut Vec<Parsed<Expr>>,
    ) -> Result<(), String> {
        values.push(self.machine_parent(
            Expr::Call {
                path: call.path,
                type_arguments: call.types,
                args: call.args,
                span: self.source_span(call.start).map(Arc::new),
            },
            call.depth,
            call.position,
        )?);
        Ok(())
    }
    fn complete_array(
        &self,
        array: ArrayBuilder,
        values: &mut Vec<Parsed<Expr>>,
    ) -> Result<(), String> {
        values.push(self.machine_parent(Expr::Array(array.values), array.depth, array.position)?);
        Ok(())
    }
    fn complete_record(
        &self,
        record: RecordBuilder,
        values: &mut Vec<Parsed<Expr>>,
    ) -> Result<(), String> {
        values.push(self.machine_parent(
            Expr::Record {
                qualifier: record.qualifier,
                name: record.name,
                fields: record.fields,
            },
            record.depth,
            record.position,
        )?);
        Ok(())
    }
    fn complete_match(
        &self,
        value: MatchBuilder,
        values: &mut Vec<Parsed<Expr>>,
    ) -> Result<(), String> {
        values.push(self.machine_parent(
            Expr::Match {
                value: Box::new(value.value.value),
                arms: value.arms,
            },
            value.depth,
            value.position,
        )?);
        Ok(())
    }
    fn complete_block(
        &self,
        block: BlockBuilder,
        tail: Option<Expr>,
        blocks: &mut Vec<Parsed<Block>>,
    ) -> Result<(), String> {
        blocks.push(Parsed {
            value: Block {
                statements: block.statements,
                tail: tail.map(Box::new),
            },
            depth: block.depth,
        });
        Ok(())
    }

    fn syntax_machine(&mut self, root: Job) -> Result<ParsedValues, String> {
        let mut pending = vec![root];
        let mut values = Vec::<Parsed<Expr>>::new();
        let mut blocks = Vec::<Parsed<Block>>::new();
        while let Some(job) = pending.pop() {
            match job {
                Job::Expression(precedence) => {
                    pending.push(Job::Rest(precedence, self.cursor));
                    pending.push(Job::Operand);
                }
                Job::Rest(minimum, start) => {
                    let left = values.pop().unwrap();
                    if let Some((operation, precedence)) = self
                        .binary_operator()
                        .filter(|(_, precedence)| *precedence >= minimum)
                    {
                        let position = self.advance().position;
                        pending.push(Job::Binary(minimum, start, operation, left, position));
                        pending.push(Job::Expression(precedence + 1));
                    } else {
                        values.push(left);
                    }
                }
                Job::Binary(minimum, start, operation, left, position) => {
                    let right = values.pop().unwrap();
                    let depth = left.depth.max(right.depth);
                    values.push(self.machine_parent(
                        Expr::Binary(
                            operation,
                            Box::new(left.value),
                            Box::new(right.value),
                            self.binary_source_range(start),
                        ),
                        depth,
                        position,
                    )?);
                    pending.push(Job::Rest(minimum, start));
                }
                Job::Operand => {
                    let position = self.current().position;
                    let start = self.current().bytes.start;
                    let unary = if self.take("try") {
                        Some("try")
                    } else if self.take("-") {
                        Some("-")
                    } else if self.take("&") {
                        Some(if self.take("mutable") {
                            "&mutable"
                        } else {
                            "&"
                        })
                    } else {
                        None
                    };
                    if let Some(unary) = unary {
                        pending.push(Job::Unary(unary, position, start));
                        pending.push(Job::Operand);
                    } else {
                        pending.push(Job::Postfix(self.current().bytes.start));
                        pending.push(Job::Primary);
                    }
                }
                Job::Unary(unary, position, start) => {
                    let operand = values.pop().unwrap();
                    let value = match unary {
                        "try" => Expr::Try(
                            Box::new(operand.value),
                            self.source_span(start).map(Arc::new),
                        ),
                        "-" => Expr::Negate(Box::new(operand.value)),
                        "&mutable" => Expr::BorrowMutable(Box::new(operand.value)),
                        _ => Expr::Borrow(Box::new(operand.value)),
                    };
                    values.push(self.machine_parent(value, operand.depth, position)?);
                }
                Job::Primary => {
                    let position = self.current().position;
                    let start = self.current().bytes.start;
                    if self.take("if") {
                        pending.push(Job::IfCondition(position));
                        pending.push(Job::Expression(0));
                    } else if self.take("match") {
                        pending.push(Job::MatchValue(position));
                        pending.push(Job::Expression(0));
                    } else if self.take("true") {
                        values.push(Parsed::leaf(Expr::Bool(true)));
                    } else if self.take("false") {
                        values.push(Parsed::leaf(Expr::Bool(false)));
                    } else if self.take("(") {
                        if self.take(")") {
                            values.push(Parsed::leaf(Expr::Unit));
                        } else {
                            pending.push(Job::Parenthesized);
                            pending.push(Job::Expression(0));
                        }
                    } else if self.take("[") {
                        if self.take("]") {
                            values.push(Parsed::leaf(Expr::Array(Vec::new())));
                        } else {
                            pending.push(Job::ArrayFirst(position));
                            pending.push(Job::Expression(0));
                        }
                    } else {
                        match &self.current().kind {
                            Kind::Number(_) => {
                                values.push(Parsed::leaf(Expr::Number(self.number()?)))
                            }
                            Kind::String(_) => {
                                let bytes = self.string()?.into_bytes();
                                let depth = usize::from(!bytes.is_empty());
                                let bytes = bytes
                                    .into_iter()
                                    .map(|byte| Expr::Number(byte.into()))
                                    .collect();
                                values.push(self.machine_parent(
                                    Expr::Array(bytes),
                                    depth,
                                    position,
                                )?);
                            }
                            Kind::Word(name) if name != "_" && !keyword(name) => {
                                let name = self.identifier()?;
                                if let Some(types) = self.call_start()? {
                                    pending.push(Job::CallNext(CallBuilder {
                                        path: vec![name],
                                        types,
                                        args: Vec::new(),
                                        depth: 0,
                                        position,
                                        start,
                                    }));
                                } else if self.record_starts() {
                                    self.expect("{")?;
                                    pending.push(Job::RecordNext(RecordBuilder {
                                        qualifier: None,
                                        name,
                                        fields: Vec::new(),
                                        depth: 0,
                                        position,
                                    }));
                                } else {
                                    values.push(Parsed::leaf(Expr::Name(name)));
                                }
                            }
                            _ => return Err(self.expected("an expression")),
                        }
                    }
                }
                Job::Parenthesized => self.expect(")")?,
                Job::Postfix(start) => {
                    let expression = values.pop().unwrap();
                    let position = self.current().position;
                    if self.take("[") {
                        pending.push(Job::Index(expression, position, start));
                        pending.push(Job::Expression(0));
                    } else if self.take(".") {
                        let position = self.current().position;
                        let member = self.identifier()?;
                        if let Expr::Name(qualifier) = &expression.value
                            && self.record_starts()
                        {
                            self.expect("{")?;
                            pending.push(Job::Postfix(start));
                            pending.push(Job::RecordNext(RecordBuilder {
                                qualifier: Some(qualifier.clone()),
                                name: member,
                                fields: Vec::new(),
                                depth: 0,
                                position,
                            }));
                        } else if let Expr::Name(name) = &expression.value
                            && let Some(types) = self.call_start()?
                        {
                            pending.push(Job::Postfix(start));
                            pending.push(Job::CallNext(CallBuilder {
                                path: vec![name.clone(), member],
                                types,
                                args: Vec::new(),
                                depth: 0,
                                position,
                                start,
                            }));
                        } else {
                            let depth = expression.depth;
                            let expression = if member == "len" {
                                Expr::Length(Box::new(expression.value))
                            } else {
                                Expr::Field(Box::new(expression.value), member)
                            };
                            values.push(self.machine_parent(expression, depth, position)?);
                            pending.push(Job::Postfix(start));
                        }
                    } else {
                        values.push(expression);
                    }
                }
                Job::Index(base, position, start) => {
                    let index = values.pop().unwrap();
                    if self.take("..") {
                        pending.push(Job::Slice(base, index, position, start));
                        pending.push(Job::Expression(0));
                    } else {
                        self.expect("]")?;
                        let depth = base.depth.max(index.depth);
                        values.push(self.machine_parent(
                            Expr::Index(Box::new(base.value), Box::new(index.value)),
                            depth,
                            position,
                        )?);
                        pending.push(Job::Postfix(start));
                    }
                }
                Job::Slice(base, lower, position, start) => {
                    let end = values.pop().unwrap();
                    self.expect("]")?;
                    let depth = base.depth.max(lower.depth).max(end.depth);
                    values.push(self.machine_parent(
                        Expr::SliceRange {
                            base: Box::new(base.value),
                            start: Box::new(lower.value),
                            end: Box::new(end.value),
                        },
                        depth,
                        position,
                    )?);
                    pending.push(Job::Postfix(start));
                }
                Job::CallNext(call) => {
                    if self.take(")") {
                        self.complete_call(call, &mut values)?;
                    } else {
                        pending.push(Job::CallArgument(call));
                        pending.push(Job::Expression(0));
                    }
                }
                Job::CallArgument(mut call) => {
                    let value = values.pop().unwrap();
                    call.depth = call.depth.max(value.depth);
                    call.args.push(value.value);
                    if self.take(",") {
                        pending.push(Job::CallNext(call));
                    } else {
                        self.expect(")")?;
                        self.complete_call(call, &mut values)?;
                    }
                }
                Job::ArrayFirst(position) => {
                    let first = values.pop().unwrap();
                    if self.take(";") {
                        let count = self.array_count()?;
                        self.expect("]")?;
                        let value = Box::new(first.value);
                        let expression = match count {
                            ArrayCount::Literal(count) => Expr::Repeat { value, count },
                            ArrayCount::Named(count) => Expr::RepeatNamed { value, count },
                        };
                        values.push(self.machine_parent(expression, first.depth, position)?);
                    } else {
                        let array = ArrayBuilder {
                            values: vec![first.value],
                            depth: first.depth,
                            position,
                        };
                        if self.take(",") {
                            pending.push(Job::ArrayNext(array));
                        } else {
                            self.expect("]")?;
                            self.complete_array(array, &mut values)?;
                        }
                    }
                }
                Job::ArrayNext(array) => {
                    if self.take("]") {
                        self.complete_array(array, &mut values)?;
                    } else {
                        pending.push(Job::ArrayValue(array));
                        pending.push(Job::Expression(0));
                    }
                }
                Job::ArrayValue(mut array) => {
                    let value = values.pop().unwrap();
                    array.depth = array.depth.max(value.depth);
                    array.values.push(value.value);
                    if self.take(",") {
                        pending.push(Job::ArrayNext(array));
                    } else {
                        self.expect("]")?;
                        self.complete_array(array, &mut values)?;
                    }
                }
                Job::RecordNext(record) => {
                    if self.take("}") {
                        self.complete_record(record, &mut values)?;
                    } else {
                        let name = self.identifier()?;
                        self.expect(":")?;
                        pending.push(Job::RecordValue(record, name));
                        pending.push(Job::Expression(0));
                    }
                }
                Job::RecordValue(mut record, name) => {
                    let value = values.pop().unwrap();
                    record.depth = record.depth.max(value.depth);
                    record.fields.push((name, value.value));
                    if self.take(",") {
                        pending.push(Job::RecordNext(record));
                    } else {
                        self.expect("}")?;
                        self.complete_record(record, &mut values)?;
                    }
                }
                Job::IfCondition(position) => {
                    let condition = values.pop().unwrap();
                    pending.push(Job::IfThen(condition, position));
                    pending.push(Job::Block);
                }
                Job::IfThen(condition, position) => {
                    let then = blocks.pop().unwrap();
                    if self.take("else") {
                        if self.at("if") {
                            pending.push(Job::IfElseIf(condition, then, position));
                            pending.push(Job::Primary);
                        } else {
                            pending.push(Job::IfElse(condition, then, position));
                            pending.push(Job::Block);
                        }
                    } else {
                        let depth = condition.depth.max(then.depth);
                        values.push(self.machine_parent(
                            Expr::If {
                                condition: Box::new(condition.value),
                                then_block: then.value,
                                else_block: None,
                            },
                            depth,
                            position,
                        )?);
                    }
                }
                Job::IfElse(condition, then, position) => {
                    let other = blocks.pop().unwrap();
                    let depth = condition.depth.max(then.depth).max(other.depth);
                    values.push(self.machine_parent(
                        Expr::If {
                            condition: Box::new(condition.value),
                            then_block: then.value,
                            else_block: Some(other.value),
                        },
                        depth,
                        position,
                    )?);
                }
                Job::IfElseIf(condition, then, position) => {
                    let other = values.pop().unwrap();
                    let depth = condition.depth.max(then.depth).max(other.depth);
                    let other = Block {
                        statements: Vec::new(),
                        tail: Some(Box::new(other.value)),
                    };
                    values.push(self.machine_parent(
                        Expr::If {
                            condition: Box::new(condition.value),
                            then_block: then.value,
                            else_block: Some(other),
                        },
                        depth,
                        position,
                    )?);
                }
                Job::MatchValue(position) => {
                    let value = values.pop().unwrap();
                    let depth = value.depth;
                    self.expect("{")?;
                    pending.push(Job::MatchNext(MatchBuilder {
                        value,
                        arms: Vec::new(),
                        depth,
                        position,
                    }));
                }
                Job::MatchNext(value) => {
                    if self.take("}") {
                        self.complete_match(value, &mut values)?;
                    } else {
                        let name = self.identifier()?;
                        let bindings = if self.take("(") {
                            self.comma_list(")", Self::binding)?
                        } else {
                            Vec::new()
                        };
                        let pattern = match (name.as_str(), bindings.as_slice()) {
                            ("Success", [Some(name)]) => Pattern::Success(name.clone()),
                            ("Error", [name]) => Pattern::Error(name.clone()),
                            _ => Pattern::Variant { name, bindings },
                        };
                        self.expect("=>")?;
                        if self.at("{") {
                            pending.push(Job::MatchBlock(value, pattern));
                            pending.push(Job::Block);
                        } else {
                            pending.push(Job::MatchExpression(value, pattern));
                            pending.push(Job::Expression(0));
                        }
                    }
                }
                Job::MatchExpression(mut value, pattern) => {
                    let expression = values.pop().unwrap();
                    value.depth = value.depth.max(expression.depth);
                    value.arms.push((
                        pattern,
                        Block {
                            statements: Vec::new(),
                            tail: Some(Box::new(expression.value)),
                        },
                    ));
                    if self.take(",") {
                        pending.push(Job::MatchNext(value));
                    } else {
                        self.expect("}")?;
                        self.complete_match(value, &mut values)?;
                    }
                }
                Job::MatchBlock(mut value, pattern) => {
                    let block = blocks.pop().unwrap();
                    value.depth = value.depth.max(block.depth);
                    value.arms.push((pattern, block.value));
                    if self.take(",") {
                        pending.push(Job::MatchNext(value));
                    } else {
                        self.expect("}")?;
                        self.complete_match(value, &mut values)?;
                    }
                }
                Job::Block => {
                    self.expect("{")?;
                    pending.push(Job::BlockNext(BlockBuilder::default()));
                }
                Job::BlockNext(mut block) => {
                    if self.take("}") {
                        self.complete_block(block, None, &mut blocks)?;
                    } else if self.take("let") {
                        let mutable = self.take("mutable");
                        let name = self.identifier()?;
                        let ty = if self.take(":") {
                            Some(self.ty()?)
                        } else {
                            None
                        };
                        self.expect("=")?;
                        pending.push(Job::Let(block, name, ty, mutable));
                        pending.push(Job::Expression(0));
                    } else if self.take("defer") {
                        let mut path = vec![self.identifier()?];
                        if self.take(".") {
                            path.push(self.identifier()?);
                        }
                        self.expect("(")?;
                        let owner = self.identifier()?;
                        self.take(",");
                        self.expect(")")?;
                        block.statements.push(Statement::Defer { path, owner });
                        self.take(";");
                        pending.push(Job::BlockNext(block));
                    } else if let Some(start) = self.take_at("return") {
                        if self.at(";") || self.at("}") {
                            block
                                .statements
                                .push(Statement::ReturnUnit(self.source_span(start).map(Arc::new)));
                            self.take(";");
                            pending.push(Job::BlockNext(block));
                        } else {
                            pending.push(Job::Return(block, start));
                            pending.push(Job::Expression(0));
                        }
                    } else if let Some(start) = self.take_at("while") {
                        pending.push(Job::WhileCondition(
                            block,
                            start,
                            self.current().bytes.start,
                        ));
                        pending.push(Job::Expression(0));
                    } else if self.take("proof") {
                        self.expect("{")?;
                        let apply = self.take("apply");
                        if !apply {
                            self.expect("assert")?;
                        }
                        pending.push(Job::Proof(block, apply));
                        pending.push(Job::Expression(0));
                    } else {
                        let position = self.current().position;
                        pending.push(Job::Statement(block, position));
                        pending.push(Job::Expression(0));
                    }
                }
                Job::Let(mut block, name, ty, mutable) => {
                    let value = values.pop().unwrap();
                    block.depth = block.depth.max(value.depth);
                    block.statements.push(if mutable {
                        Statement::LetMutable {
                            name,
                            ty,
                            value: value.value,
                        }
                    } else {
                        Statement::Let {
                            name,
                            ty,
                            value: value.value,
                        }
                    });
                    self.take(";");
                    pending.push(Job::BlockNext(block));
                }
                Job::Return(mut block, start) => {
                    let value = values.pop().unwrap();
                    block.depth = block.depth.max(value.depth);
                    block.statements.push(Statement::Return(
                        value.value,
                        self.source_span(start).map(Arc::new),
                    ));
                    self.take(";");
                    pending.push(Job::BlockNext(block));
                }
                Job::Statement(mut block, position) => {
                    let expression = values.pop().unwrap();
                    block.depth = block.depth.max(expression.depth);
                    if self.take("=") {
                        if !matches!(
                            expression.value,
                            Expr::Name(_) | Expr::Index(..) | Expr::Field(..) | Expr::Length(_)
                        ) {
                            return Err(
                                position.error("assignment requires a local, field, or index")
                            );
                        }
                        pending.push(Job::Assignment(block, expression));
                        pending.push(Job::Expression(0));
                    } else if self.take(";")
                        || matches!(
                            expression.value,
                            Expr::If {
                                else_block: None,
                                ..
                            }
                        )
                        || !self.at("}")
                            && self.current().position.line
                                > self.tokens[self.cursor - 1].position.line
                    {
                        block.statements.push(Statement::Expr(expression.value));
                        pending.push(Job::BlockNext(block));
                    } else {
                        self.expect("}")?;
                        self.complete_block(block, Some(expression.value), &mut blocks)?;
                    }
                }
                Job::Assignment(mut block, target) => {
                    let value = values.pop().unwrap();
                    block.depth = block.depth.max(value.depth);
                    block.statements.push(Statement::Assign {
                        target: target.value,
                        value: value.value,
                    });
                    self.take(";");
                    pending.push(Job::BlockNext(block));
                }
                Job::WhileCondition(block, start, guard_start) => {
                    let condition = values.pop().unwrap();
                    let depth = condition.depth;
                    pending.push(Job::WhileClauses(WhileBuilder {
                        block,
                        condition: condition.value,
                        invariants: Vec::new(),
                        decreases: None,
                        locations: self.source.as_ref().map(|source| {
                            Box::new(LoopLocations::new(
                                source.clone(),
                                start,
                                self.clause_span(guard_start),
                            ))
                        }),
                        depth,
                    }));
                }
                Job::WhileClauses(value) => {
                    if let Some(start) = self.take_at("invariant") {
                        pending.push(Job::WhileInvariant(value, start));
                        pending.push(Job::Expression(0));
                    } else if let Some(start) = self.take_at("decreases") {
                        pending.push(Job::WhileDecreases(value, start));
                        pending.push(Job::Expression(0));
                    } else {
                        pending.push(Job::WhileBody(value));
                        pending.push(Job::Block);
                    }
                }
                Job::WhileInvariant(mut value, start) => {
                    let invariant = values.pop().unwrap();
                    value.depth = value.depth.max(invariant.depth);
                    value.invariants.push(invariant.value);
                    if let Some(locations) = &mut value.locations {
                        locations.invariants.push(self.clause_span(start));
                    }
                    pending.push(Job::WhileClauses(value));
                }
                Job::WhileDecreases(mut value, start) => {
                    let rank = values.pop().unwrap();
                    value.depth = value.depth.max(rank.depth);
                    value.decreases = Some(rank.value);
                    if let Some(locations) = &mut value.locations {
                        locations.decreases = Some(self.clause_span(start));
                    }
                    pending.push(Job::WhileBody(value));
                    pending.push(Job::Block);
                }
                Job::WhileBody(mut value) => {
                    let body = blocks.pop().unwrap();
                    value.depth = value.depth.max(body.depth + 1);
                    value.block.depth = value.block.depth.max(value.depth);
                    value.block.statements.push(Statement::While {
                        condition: value.condition,
                        invariants: value.invariants,
                        decreases: value.decreases,
                        body: body.value,
                        locations: value.locations.map(Arc::from),
                    });
                    self.take(";");
                    pending.push(Job::BlockNext(value.block));
                }
                Job::Proof(mut block, apply) => {
                    let value = values.pop().unwrap();
                    block.depth = block.depth.max(value.depth);
                    block.statements.push(if apply {
                        Statement::Apply(value.value)
                    } else {
                        Statement::Assert(value.value)
                    });
                    self.take(";");
                    if !self.at("}") {
                        let apply = self.take("apply");
                        if !apply {
                            self.expect("assert")?;
                        }
                        pending.push(Job::Proof(block, apply));
                        pending.push(Job::Expression(0));
                    } else {
                        self.expect("}")?;
                        self.take(";");
                        pending.push(Job::BlockNext(block));
                    }
                }
            }
        }
        Ok((values, blocks))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn continuation_parser_matches_recursive_grammar_on_compiler_sources() {
        for source in [
            include_str!("../../../compiler/parse.truss"),
            include_str!("../../../compiler/proof_check.truss"),
            include_str!("../../../compiler/heap_storage.truss"),
            include_str!("../../../compiler/process.truss"),
        ] {
            let iterative = Parser::new(source).unwrap().source().unwrap();
            let mut recursive = Parser::new(source).unwrap();
            recursive.recursive_test_parser = true;
            let recursive = recursive.source().unwrap();
            assert_eq!(iterative, recursive);
        }
    }

    #[test]
    fn parses_deep_shapes_and_abandoned_trees_without_native_recursion() {
        for source in [
            format!(
                "function main() -> UInt8 {{ {}1{} }}",
                "(".repeat(20_000),
                ")".repeat(20_000)
            ),
            format!("function main() -> UInt8 {{ {}1 }}", "1 + ".repeat(20_000)),
            format!(
                "function main() -> UInt8 {{ value{} }}",
                ".field".repeat(20_000)
            ),
            format!(
                "function main() -> UInt8 {{ {}0{} }}",
                "while false { ".repeat(10_000),
                " }".repeat(10_000)
            ),
            format!(
                "function nested(value: {}UInt8{}) -> UInt8 {{ 0 }} function main() -> UInt8 {{ 0 }}",
                "Option<".repeat(20_000),
                ">".repeat(20_000)
            ),
        ] {
            let mut parser = Parser::new(&source).unwrap();
            let parsed = parser.source().unwrap();
            drop(parsed);
            let malformed = &source[..source.len() - 2];
            let mut parser = Parser::new(malformed).unwrap();
            assert!(parser.source().is_err());
        }
    }
}
