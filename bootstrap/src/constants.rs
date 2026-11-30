// Copyright Bret Taylor

//! Type-check and evaluate scalar constant declarations before executable lowering.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    elaborate::{integer_type, is_integer_literal},
    ir::Ty,
    syntax::{Constant, Expr, Op, Type},
};

type Check<T> = Result<T, String>;

#[derive(Clone, Copy)]
pub struct Value {
    pub ty: Ty,
    pub bits: u64,
}

pub type Values<'a> = BTreeMap<&'a str, Value>;

pub fn evaluate(declarations: &[Constant]) -> Check<Values<'_>> {
    let mut evaluator = Evaluator {
        declarations: BTreeMap::new(),
        values: Values::new(),
    };
    for constant in declarations {
        if evaluator
            .declarations
            .insert(&constant.name, constant)
            .is_some()
        {
            return Err(format!("duplicate constant {}", constant.name));
        }
    }
    // Resolve the declaration graph on an explicit stack. Source expressions
    // have their own shape, but a long chain of small constant declarations
    // must not consume one native stack frame per dependency.
    let mut active = BTreeSet::new();
    for constant in declarations {
        let mut pending = vec![(constant.name.as_str(), false)];
        while let Some((name, ready)) = pending.pop() {
            if evaluator.values.contains_key(name) {
                continue;
            }
            let declaration = evaluator
                .declarations
                .get(name)
                .copied()
                .ok_or_else(|| format!("unknown constant {name}"))?;
            if ready {
                active.remove(name);
                evaluator.named(name)?;
            } else {
                if !active.insert(name) {
                    return Err(format!("cycle in constant declarations at {name}"));
                }
                pending.push((name, true));
                let mut expressions = vec![&declaration.value];
                while let Some(expression) = expressions.pop() {
                    match expression {
                        Expr::Name(name) => pending.push((name.as_str(), false)),
                        Expr::Negate(value) => expressions.push(value),
                        Expr::Binary(_, left, right, ..) => {
                            expressions.push(left);
                            expressions.push(right);
                        }
                        Expr::Call { args, .. } => expressions.extend(args),
                        Expr::If {
                            condition,
                            then_block,
                            else_block: Some(else_block),
                        } if then_block.statements.is_empty()
                            && else_block.statements.is_empty() =>
                        {
                            expressions.push(condition);
                            expressions.extend(then_block.tail.as_deref());
                            expressions.extend(else_block.tail.as_deref());
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    Ok(evaluator.values)
}

struct Evaluator<'a> {
    declarations: BTreeMap<&'a str, &'a Constant>,
    values: Values<'a>,
}

struct Checked {
    root: usize,
    nodes: Vec<CheckedNode>,
}

#[derive(Clone, Copy)]
struct CheckedNode {
    ty: Ty,
    expression: Scalar,
}

#[derive(Clone, Copy)]
enum Scalar {
    Value(u64),
    Binary(Op, usize, usize),
    Cast(usize),
    Negate(usize),
    If(usize, usize, usize),
}

enum CheckTask<'a> {
    Visit(&'a Expr, Option<Ty>),
    Negate(Option<Ty>),
    Cast(Ty, Option<Ty>),
    BinaryFirst {
        op: Op,
        second: &'a Expr,
        right_first: bool,
        expected: Option<Ty>,
    },
    BinaryFinish {
        op: Op,
        first: usize,
        right_first: bool,
        expected: Option<Ty>,
    },
    IfTest {
        yes: &'a Expr,
        no: &'a Expr,
        expected: Option<Ty>,
    },
    IfYes {
        test: usize,
        no: &'a Expr,
        expected: Option<Ty>,
    },
    IfFinish {
        test: usize,
        yes: usize,
        expected: Option<Ty>,
    },
}

fn checked_node(
    nodes: &mut Vec<CheckedNode>,
    results: &mut Vec<usize>,
    ty: Ty,
    expression: Scalar,
    expected: Option<Ty>,
) -> Check<()> {
    if let Some(expected) = expected
        && ty != expected
    {
        return Err(format!(
            "expected constant of type {expected:?}, got {ty:?}"
        ));
    }
    let index = nodes.len();
    nodes.push(CheckedNode { ty, expression });
    results.push(index);
    Ok(())
}

impl Evaluator<'_> {
    fn named(&mut self, name: &str) -> Check<Value> {
        if let Some(value) = self.values.get(name) {
            return Ok(*value);
        }
        let Some(declaration) = self.declarations.get(name).copied() else {
            return Err(format!("unknown constant {name}"));
        };
        let ty = scalar_type(&declaration.ty)?;
        let value = self
            .check(&declaration.value, Some(ty))
            .and_then(|expression| expression.eval())
            .map_err(|error| format!("constant {name}: {error}"))?;
        self.values.insert(&declaration.name, value);
        Ok(value)
    }

    fn check(&mut self, source: &Expr, expected: Option<Ty>) -> Check<Checked> {
        let mut tasks = vec![CheckTask::Visit(source, expected)];
        let mut nodes = Vec::<CheckedNode>::new();
        let mut results = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                CheckTask::Visit(source, expected) => match source {
                    Expr::Number(number) => {
                        let ty = expected
                            .filter(|ty| ty.integer_bits().is_some())
                            .unwrap_or(Ty::Unsigned(64));
                        checked_node(
                            &mut nodes,
                            &mut results,
                            ty,
                            Scalar::Value(encode(ty, i128::from(*number))?),
                            expected,
                        )?;
                    }
                    Expr::Negate(value) => {
                        if let Expr::Number(magnitude) = value.as_ref() {
                            let ty = expected.unwrap_or(Ty::Signed(64));
                            if !matches!(ty, Ty::Signed(_)) {
                                return Err(
                                    "negative integer literals require a signed type".into()
                                );
                            }
                            checked_node(
                                &mut nodes,
                                &mut results,
                                ty,
                                Scalar::Value(encode(ty, -i128::from(*magnitude))?),
                                expected,
                            )?;
                        } else {
                            tasks.push(CheckTask::Negate(expected));
                            tasks.push(CheckTask::Visit(value, expected));
                        }
                    }
                    Expr::Bool(value) => checked_node(
                        &mut nodes,
                        &mut results,
                        Ty::Bool,
                        Scalar::Value(u64::from(*value)),
                        expected,
                    )?,
                    Expr::Name(name) => {
                        let value = self
                            .values
                            .get(name.as_str())
                            .ok_or_else(|| format!("unknown constant {name}"))?;
                        checked_node(
                            &mut nodes,
                            &mut results,
                            value.ty,
                            Scalar::Value(value.bits),
                            expected,
                        )?;
                    }
                    Expr::Call {
                        path,
                        type_arguments,
                        args,
                        ..
                    } => {
                        let ([name], [value]) = (path.as_slice(), args.as_slice()) else {
                            return Err("constant calls must be integer conversions".into());
                        };
                        if !type_arguments.is_empty() {
                            return Err("integer conversions do not take type arguments".into());
                        }
                        let ty = integer_type(name)
                            .ok_or("constant calls must be integer conversions")?;
                        tasks.push(CheckTask::Cast(ty, expected));
                        tasks.push(CheckTask::Visit(value, None));
                    }
                    Expr::Binary(op, left, right, ..) => {
                        let arithmetic = matches!(
                            op,
                            Op::Add | Op::Subtract | Op::Multiply | Op::Divide | Op::Modulo
                        );
                        let operand = if matches!(op, Op::And | Op::Or) {
                            Some(Ty::Bool)
                        } else {
                            expected.filter(|ty| arithmetic && ty.integer_bits().is_some())
                        };
                        let right_first = is_integer_literal(left)
                            && (!is_integer_literal(right)
                                || matches!(left.as_ref(), Expr::Number(_))
                                    && matches!(right.as_ref(), Expr::Negate(_)));
                        let (first, second) = if right_first {
                            (right.as_ref(), left.as_ref())
                        } else {
                            (left.as_ref(), right.as_ref())
                        };
                        tasks.push(CheckTask::BinaryFirst {
                            op: *op,
                            second,
                            right_first,
                            expected,
                        });
                        tasks.push(CheckTask::Visit(first, operand));
                    }
                    Expr::If {
                        condition,
                        then_block,
                        else_block: Some(else_block),
                    } if then_block.statements.is_empty() && else_block.statements.is_empty() => {
                        let yes = then_block
                            .tail
                            .as_deref()
                            .ok_or("constant branch needs a value")?;
                        let no = else_block
                            .tail
                            .as_deref()
                            .ok_or("constant branch needs a value")?;
                        tasks.push(CheckTask::IfTest { yes, no, expected });
                        tasks.push(CheckTask::Visit(condition, Some(Ty::Bool)));
                    }
                    _ => return Err("constant expressions must use pure scalar operations".into()),
                },
                CheckTask::Negate(expected) => {
                    let child = results.pop().ok_or("missing constant operand")?;
                    let ty = nodes[child].ty;
                    if !matches!(ty, Ty::Signed(_)) {
                        return Err("constant negation requires a signed integer".into());
                    }
                    checked_node(
                        &mut nodes,
                        &mut results,
                        ty,
                        Scalar::Negate(child),
                        expected,
                    )?;
                }
                CheckTask::Cast(ty, expected) => {
                    let child = results.pop().ok_or("missing constant operand")?;
                    if nodes[child].ty.integer_bits().is_none() {
                        return Err("constant conversion requires an integer".into());
                    }
                    checked_node(&mut nodes, &mut results, ty, Scalar::Cast(child), expected)?;
                }
                CheckTask::BinaryFirst {
                    op,
                    second,
                    right_first,
                    expected,
                } => {
                    let first = results.pop().ok_or("missing constant operand")?;
                    tasks.push(CheckTask::BinaryFinish {
                        op,
                        first,
                        right_first,
                        expected,
                    });
                    tasks.push(CheckTask::Visit(second, Some(nodes[first].ty)));
                }
                CheckTask::BinaryFinish {
                    op,
                    first,
                    right_first,
                    expected,
                } => {
                    let second = results.pop().ok_or("missing constant operand")?;
                    let (left, right) = if right_first {
                        (second, first)
                    } else {
                        (first, second)
                    };
                    let operand = nodes[left].ty;
                    let boolean = operand == Ty::Bool
                        && matches!(op, Op::And | Op::Or | Op::Equal | Op::NotEqual);
                    if !boolean && operand.integer_bits().is_none() {
                        return Err("constant operator requires integers or booleans".into());
                    }
                    let ty = if matches!(
                        op,
                        Op::Add | Op::Subtract | Op::Multiply | Op::Divide | Op::Modulo
                    ) {
                        operand
                    } else {
                        Ty::Bool
                    };
                    checked_node(
                        &mut nodes,
                        &mut results,
                        ty,
                        Scalar::Binary(op, left, right),
                        expected,
                    )?;
                }
                CheckTask::IfTest { yes, no, expected } => {
                    let test = results.pop().ok_or("missing constant condition")?;
                    tasks.push(CheckTask::IfYes { test, no, expected });
                    tasks.push(CheckTask::Visit(yes, expected));
                }
                CheckTask::IfYes { test, no, expected } => {
                    let yes = results.pop().ok_or("missing constant branch")?;
                    tasks.push(CheckTask::IfFinish {
                        test,
                        yes,
                        expected,
                    });
                    tasks.push(CheckTask::Visit(no, Some(nodes[yes].ty)));
                }
                CheckTask::IfFinish {
                    test,
                    yes,
                    expected,
                } => {
                    let no = results.pop().ok_or("missing constant branch")?;
                    let ty = nodes[yes].ty;
                    checked_node(
                        &mut nodes,
                        &mut results,
                        ty,
                        Scalar::If(test, yes, no),
                        expected,
                    )?;
                }
            }
        }
        let root = results.pop().ok_or("missing checked constant")?;
        if !results.is_empty() {
            return Err("invalid constant check stack".into());
        }
        Ok(Checked { root, nodes })
    }
}

enum EvalTask {
    Node(usize),
    Cast(Ty),
    Negate(Ty),
    If { yes: usize, no: usize },
    BinaryLeft { op: Op, right: usize, ty: Ty },
    BinaryRight { op: Op, left: i128, ty: Ty },
}

impl Checked {
    fn eval(self) -> Check<Value> {
        let mut tasks = vec![EvalTask::Node(self.root)];
        let mut values = Vec::<Value>::new();
        while let Some(task) = tasks.pop() {
            match task {
                EvalTask::Node(index) => {
                    let node = self.nodes[index];
                    match node.expression {
                        Scalar::Value(bits) => values.push(Value { ty: node.ty, bits }),
                        Scalar::Cast(child) => {
                            tasks.push(EvalTask::Cast(node.ty));
                            tasks.push(EvalTask::Node(child));
                        }
                        Scalar::Negate(child) => {
                            tasks.push(EvalTask::Negate(node.ty));
                            tasks.push(EvalTask::Node(child));
                        }
                        Scalar::If(test, yes, no) => {
                            tasks.push(EvalTask::If { yes, no });
                            tasks.push(EvalTask::Node(test));
                        }
                        Scalar::Binary(op, left, right) => {
                            tasks.push(EvalTask::BinaryLeft {
                                op,
                                right,
                                ty: node.ty,
                            });
                            tasks.push(EvalTask::Node(left));
                        }
                    }
                }
                EvalTask::Cast(ty) => {
                    let child = values.pop().ok_or("missing constant operand")?;
                    values.push(Value {
                        ty,
                        bits: encode(ty, mathematical(child)?)?,
                    });
                }
                EvalTask::Negate(ty) => {
                    let child = values.pop().ok_or("missing constant operand")?;
                    values.push(Value {
                        ty,
                        bits: encode(ty, -mathematical(child)?)?,
                    });
                }
                EvalTask::If { yes, no } => {
                    let test = values.pop().ok_or("missing constant condition")?;
                    tasks.push(EvalTask::Node(if test.bits != 0 { yes } else { no }));
                }
                EvalTask::BinaryLeft { op, right, ty } => {
                    let left = mathematical(values.pop().ok_or("missing constant operand")?)?;
                    if (op == Op::And && left == 0) || (op == Op::Or && left != 0) {
                        values.push(Value {
                            ty,
                            bits: encode(ty, left)?,
                        });
                    } else {
                        tasks.push(EvalTask::BinaryRight { op, left, ty });
                        tasks.push(EvalTask::Node(right));
                    }
                }
                EvalTask::BinaryRight { op, left, ty } => {
                    let right = mathematical(values.pop().ok_or("missing constant operand")?)?;
                    values.push(Value {
                        ty,
                        bits: encode(ty, compute(op, left, right)?)?,
                    });
                }
            }
        }
        let result = values.pop().ok_or("missing constant value")?;
        if !values.is_empty() {
            return Err("invalid constant evaluation stack".into());
        }
        Ok(result)
    }
}

fn compute(op: Op, left: i128, right: i128) -> Check<i128> {
    let arithmetic = match op {
        Op::Add => left.checked_add(right),
        Op::Subtract => left.checked_sub(right),
        Op::Multiply => left.checked_mul(right),
        Op::Divide => left.checked_div_euclid(right),
        Op::Modulo => left.checked_rem_euclid(right),
        Op::Equal => return Ok(i128::from(left == right)),
        Op::NotEqual => return Ok(i128::from(left != right)),
        Op::Less => return Ok(i128::from(left < right)),
        Op::LessEqual => return Ok(i128::from(left <= right)),
        Op::Greater => return Ok(i128::from(left > right)),
        Op::GreaterEqual => return Ok(i128::from(left >= right)),
        Op::And | Op::Or => return Ok(right),
    };
    arithmetic.ok_or_else(|| "constant arithmetic overflows or divides by zero".into())
}

fn encode(ty: Ty, value: i128) -> Check<u64> {
    if ty == Ty::Bool && (0..=1).contains(&value) {
        return Ok(value as u64);
    }
    ty.encode_integer(value)
        .ok_or_else(|| format!("constant {value} does not fit {ty:?}"))
}

fn mathematical(value: Value) -> Check<i128> {
    if value.ty == Ty::Bool {
        return Ok(i128::from(value.bits));
    }
    value
        .ty
        .decode_integer(value.bits)
        .ok_or_else(|| "invalid constant bit pattern".into())
}

fn scalar_type(ty: &Type) -> Check<Ty> {
    match ty {
        Type::UInt8 => Ok(Ty::Unsigned(8)),
        Type::UInt16 => Ok(Ty::Unsigned(16)),
        Type::UnsignedWord => Ok(Ty::Unsigned(64)),
        Type::Bool => Ok(Ty::Bool),
        Type::Named(name) => integer_type(name).ok_or("constant type must be scalar".into()),
        _ => Err("constant type must be scalar".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Block;

    fn constant(value: Expr, ty: Type) -> Constant {
        Constant {
            name: "VALUE".into(),
            ty,
            value,
        }
    }

    fn branch(value: Expr) -> Block {
        Block {
            statements: Vec::new(),
            tail: Some(Box::new(value)),
        }
    }

    #[test]
    fn deeply_nested_arithmetic_casts_and_lazy_branches_use_heap_worklists() {
        let depth = 20_000;
        let mut arithmetic = Expr::Number(0);
        for _ in 0..depth {
            arithmetic = Expr::Binary(
                Op::Add,
                Box::new(Expr::Number(1)),
                Box::new(arithmetic),
                None,
            );
        }
        let declarations = [constant(arithmetic, Type::UnsignedWord)];
        assert_eq!(evaluate(&declarations).unwrap()["VALUE"].bits, depth);

        let mut conversions = Expr::Negate(Box::new(Expr::Number(1)));
        for _ in 0..depth {
            conversions = Expr::Call {
                path: vec!["Int64".into()],
                type_arguments: Vec::new(),
                args: vec![conversions],
                span: None,
            };
        }
        let declarations = [constant(conversions, Type::Named("Int64".into()))];
        assert_eq!(evaluate(&declarations).unwrap()["VALUE"].bits, u64::MAX);

        let mut conditional = Expr::Number(37);
        for _ in 0..depth {
            conditional = Expr::If {
                condition: Box::new(Expr::Bool(true)),
                then_block: branch(conditional),
                else_block: Some(branch(Expr::Binary(
                    Op::Divide,
                    Box::new(Expr::Number(1)),
                    Box::new(Expr::Number(0)),
                    None,
                ))),
            };
        }
        let declarations = [constant(conditional, Type::UnsignedWord)];
        assert_eq!(evaluate(&declarations).unwrap()["VALUE"].bits, 37);
    }

    #[test]
    fn iterative_constants_keep_inference_type_checks_and_lazy_values_separate() {
        let small = Constant {
            name: "SMALL".into(),
            ty: Type::UInt8,
            value: Expr::Number(2),
        };
        let inferred = constant(
            Expr::Binary(
                Op::Less,
                Box::new(Expr::Number(1)),
                Box::new(Expr::Name("SMALL".into())),
                None,
            ),
            Type::Bool,
        );
        assert_eq!(evaluate(&[small, inferred]).unwrap()["VALUE"].bits, 1);

        let invalid = constant(
            Expr::If {
                condition: Box::new(Expr::Bool(true)),
                then_block: branch(Expr::Number(1)),
                else_block: Some(branch(Expr::Bool(false))),
            },
            Type::UnsignedWord,
        );
        assert!(evaluate(&[invalid]).is_err());

        let a = Constant {
            name: "A".into(),
            ty: Type::UnsignedWord,
            value: Expr::If {
                condition: Box::new(Expr::Bool(true)),
                then_block: branch(Expr::Number(1)),
                else_block: Some(branch(Expr::Name("B".into()))),
            },
        };
        let b = Constant {
            name: "B".into(),
            ty: Type::UnsignedWord,
            value: Expr::Name("A".into()),
        };
        assert!(matches!(evaluate(&[a, b]), Err(message) if message.contains("cycle")));
    }
}
