// Copyright Bret Taylor

//! Lower generic storage bodies to operations on typed local places.
//! Names are resolved here. Checking a path never interprets source text.

use super::{
    Check, Checker, Declarations, Position, Root, Scope, Shape, Signature, TypeId, TypeParameters,
    Types, signature,
};
use crate::{
    ir::Ty,
    portable_affine::Judgment,
    proof::Comparison,
    syntax::{Contract, Effect, Expr, Implementation, Op, Record, Statement},
};
use std::collections::BTreeMap;

#[path = "logical_storage_growth.rs"]
mod growth;
#[path = "logical_storage_transition.rs"]
mod transition;
pub(crate) use growth::{
    grow_summary, growth_judgments, push_judgments, reserve_judgments, reserve_summary,
};

const OUTSIDE: &str = "operation is outside the portable storage body fragment";

#[derive(Clone, Copy, PartialEq, Eq)]
enum StoragePlace {
    Live(usize),
    Entry(usize),
    Result,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Extent {
    Length,
    Capacity,
}

#[derive(PartialEq, Eq)]
enum Number {
    Constant(u64),
    Extent(StoragePlace, Extent),
}

enum Clause {
    Compare(Comparison, Number, Number),
    SameElements(StoragePlace, StoragePlace),
}

#[derive(Clone, Copy)]
enum Boolean {
    Local(usize),
    Literal(bool),
}

enum Instruction {
    Move {
        from: usize,
        to: usize,
    },
    SetBoolean {
        to: usize,
        value: Boolean,
    },
    Transfer {
        from: usize,
        to: usize,
        result: usize,
    },
    Assert(Boolean),
    Release(usize),
}

struct Body {
    owners: usize,
    locals: usize,
    requires: Vec<Clause>,
    ensures: Vec<Clause>,
    instructions: Vec<Instruction>,
    result: usize,
    destination: usize,
}

/// Check one private body against the contract and implementation that own
/// it. The returned judgments are mathematical obligations for the producer
/// or replay checker. Reconstructing them does not search for witnesses.
#[cfg(test)]
pub(crate) fn transfer_judgments<'a>(
    records: &'a [Record],
    contract: &'a Contract,
    provider: &'a Implementation,
    helper: usize,
) -> Check<Vec<Judgment>> {
    transfer_proof(records, contract, provider, helper).map(|(roots, _)| roots)
}

pub(crate) fn transfer_proof<'a>(
    records: &'a [Record],
    contract: &'a Contract,
    provider: &'a Implementation,
    helper: usize,
) -> Check<(Vec<Judgment>, usize)> {
    let function = provider.private_functions.get(helper).ok_or(OUTSIDE)?;
    if provider.contract != contract.name
        || function.terminates
        || function.effects != [Effect::HostIo]
    {
        return Err(OUTSIDE.into());
    }
    let mut declarations = Declarations::new(records)?;
    let Signature {
        parameters,
        mut scope,
        arguments,
        result,
    } = signature(function, &mut declarations.types)?;
    let types = &mut declarations.types;
    let Shape::Storage(element) = types.shapes[result] else {
        return Err(OUTSIDE.into());
    };
    if parameters.len() != 1
        || types.shapes[element] != Shape::Formal(0)
        || arguments.len() != 2
        || arguments.iter().any(|&ty| ty != result)
    {
        return Err(OUTSIDE.into());
    }
    let owners = arguments.len();
    let mut checker = Checker {
        types,
        arguments,
        result,
    };
    checker.specification(function, &mut scope)?;
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    for clause in &function.requires {
        lower_clause(&mut checker, &scope, true, clause, &mut requires)?;
    }
    if let Some(clause) = &function.ensures {
        lower_clause(&mut checker, &scope, false, clause, &mut ensures)?;
    }
    let destination = move_destination(&requires, &ensures)?;

    let mut lower = Lower {
        types: checker.types,
        parameters,
        element,
        contract,
        provider,
        host_io: function.effects.contains(&Effect::HostIo),
        locals: Vec::new(),
        names: BTreeMap::new(),
    };
    for param in &function.params {
        lower.declare(&param.name, LocalKind::Owner, false)?;
    }
    let block = function.body.as_ref().ok_or(OUTSIDE)?;
    let instructions = block
        .statements
        .iter()
        .map(|statement| lower.statement(statement))
        .collect::<Check<Vec<_>>>()?;
    move_body_profile(&instructions)?;
    let result = lower.owner(block.tail.as_deref().ok_or(OUTSIDE)?, false)?;
    lower.move_owner(result);
    if lower
        .locals
        .iter()
        .any(|local| local.kind == LocalKind::Owner && local.live)
    {
        return Err("storage owner would be lost on return".into());
    }
    let roots = transition::check(Body {
        owners,
        locals: lower.locals.len(),
        requires,
        ensures,
        instructions,
        result,
        destination,
    })?;
    Ok((roots, destination))
}

/// Select the transfer judgment by the roles of its typed parameters. Both
/// stages admit this same statement and then check the reconstructed body.
fn move_destination(requires: &[Clause], ensures: &[Clause]) -> Check<usize> {
    for destination in 0..2 {
        let source = 1 - destination;
        let entry = |arg, extent| Number::Extent(StoragePlace::Entry(arg), extent);
        let empty = |clause: &Clause| {
            exact_compare(
                clause,
                entry(destination, Extent::Length),
                Number::Constant(0),
                Comparison::Equal,
                Comparison::Equal,
            )
        };
        let room = |clause: &Clause| {
            exact_compare(
                clause,
                entry(source, Extent::Length),
                entry(destination, Extent::Capacity),
                Comparison::LessEqual,
                Comparison::GreaterEqual,
            )
        };
        let elements = |clause: &Clause| {
            matches!(clause,
            Clause::SameElements(StoragePlace::Result, StoragePlace::Entry(argument))
            | Clause::SameElements(StoragePlace::Entry(argument), StoragePlace::Result)
            if *argument == source)
        };
        let capacity = |clause: &Clause| {
            exact_compare(
                clause,
                Number::Extent(StoragePlace::Result, Extent::Capacity),
                entry(destination, Extent::Capacity),
                Comparison::Equal,
                Comparison::Equal,
            )
        };
        if !matches_pair(requires, empty, room) {
            continue;
        }
        let length = |clause: &Clause| {
            exact_compare(
                clause,
                Number::Extent(StoragePlace::Result, Extent::Length),
                entry(source, Extent::Length),
                Comparison::Equal,
                Comparison::Equal,
            )
        };
        let mut seen = [false; 3];
        for clause in ensures {
            let field = if elements(clause) {
                0
            } else if capacity(clause) {
                1
            } else if length(clause) {
                2
            } else {
                break;
            };
            if seen[field] {
                break;
            }
            seen[field] = true;
        }
        if seen[0] && seen[1] && seen.iter().filter(|&&seen| seen).count() == ensures.len() {
            return Ok(destination);
        }
    }
    Err("portable storage move needs an empty destination, sufficient capacity, and the returned destination prefix".into())
}

fn matches_pair(
    clauses: &[Clause],
    left: impl Fn(&Clause) -> bool,
    right: impl Fn(&Clause) -> bool,
) -> bool {
    matches!(clauses, [a, b] if (left(a) && right(b)) || (left(b) && right(a)))
}

fn exact_compare(
    clause: &Clause,
    left: Number,
    right: Number,
    op: Comparison,
    reverse: Comparison,
) -> bool {
    matches!(clause, Clause::Compare(seen, a, b)
        if (*seen == op && *a == left && *b == right)
            || (*seen == reverse && *a == right && *b == left))
}

fn move_body_profile(instructions: &[Instruction]) -> Check<()> {
    let mut transfers = 0;
    let mut assertions = 0;
    let mut releases = 0;
    for instruction in instructions {
        match instruction {
            Instruction::Transfer { .. } => transfers += 1,
            Instruction::Assert(Boolean::Local(_)) => assertions += 1,
            Instruction::Release(_) => releases += 1,
            Instruction::Move { .. }
            | Instruction::SetBoolean {
                value: Boolean::Local(_),
                ..
            } => {}
            _ => return Err(OUTSIDE.into()),
        }
    }
    if (transfers, assertions, releases) != (1, 1, 1) {
        return Err(OUTSIDE.into());
    }
    Ok(())
}

fn lower_clause(
    checker: &mut Checker<'_, '_>,
    scope: &Scope<'_>,
    entry: bool,
    expr: &Expr,
    clauses: &mut Vec<Clause>,
) -> Check<()> {
    let clause = match expr {
        Expr::Binary(Op::And, left, right, _) => {
            lower_clause(checker, scope, entry, left, clauses)?;
            return lower_clause(checker, scope, entry, right, clauses);
        }
        Expr::Binary(op, left, right, _) => {
            let comparison = match op {
                Op::Equal => Comparison::Equal,
                Op::Less => Comparison::Less,
                Op::LessEqual => Comparison::LessEqual,
                Op::Greater => Comparison::Greater,
                Op::GreaterEqual => Comparison::GreaterEqual,
                _ => return Err(OUTSIDE.into()),
            };
            Clause::Compare(
                comparison,
                number(checker, scope, entry, left)?,
                number(checker, scope, entry, right)?,
            )
        }
        Expr::Call { path, args, .. } if !entry && path == &["same_elements"] => {
            let [left, right] = args.as_slice() else {
                return Err(OUTSIDE.into());
            };
            Clause::SameElements(
                place(checker, scope, false, left)?,
                place(checker, scope, false, right)?,
            )
        }
        _ => return Err(OUTSIDE.into()),
    };
    clauses.push(clause);
    Ok(())
}

fn number(
    checker: &mut Checker<'_, '_>,
    scope: &Scope<'_>,
    entry: bool,
    expr: &Expr,
) -> Check<Number> {
    Ok(match expr {
        Expr::Number(value) => Number::Constant(*value),
        Expr::Length(owner) => Number::Extent(place(checker, scope, entry, owner)?, Extent::Length),
        Expr::Field(owner, field)
            if field == "capacity"
                && !matches!(owner.as_ref(), Expr::Call { path, .. } if path == &["old"]) =>
        {
            Number::Extent(place(checker, scope, entry, owner)?, Extent::Capacity)
        }
        Expr::Call { path, args, .. } if path == &["old"] => {
            let [value] = args.as_slice() else {
                return Err(OUTSIDE.into());
            };
            return number(checker, scope, true, value);
        }
        _ => return Err(OUTSIDE.into()),
    })
}

fn place(
    checker: &mut Checker<'_, '_>,
    scope: &Scope<'_>,
    entry: bool,
    expr: &Expr,
) -> Check<StoragePlace> {
    if let Expr::Call { path, args, .. } = expr
        && path == &["old"]
        && let [value] = args.as_slice()
    {
        return place(checker, scope, true, value);
    }
    let place = checker.place(
        expr,
        scope,
        Position {
            entry,
            allow_storage_predicates: false,
        },
    )?;
    let ty = checker.place_type(&place)?;
    if !place.projections.is_empty() || !matches!(checker.types.shapes[ty], Shape::Storage(_)) {
        return Err(OUTSIDE.into());
    }
    Ok(match place.root {
        Root::Result => StoragePlace::Result,
        Root::Parameter(id) if entry => StoragePlace::Entry(id),
        Root::Parameter(id) => StoragePlace::Live(id),
        Root::Quantified => return Err("a quantified index is not a storage place".into()),
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalKind {
    Owner,
    Boolean,
}

struct Local {
    kind: LocalKind,
    live: bool,
    mutable: bool,
}

struct Lower<'scope, 'source> {
    types: &'scope mut Types<'source>,
    parameters: TypeParameters<'source>,
    element: TypeId,
    provider: &'source Implementation,
    contract: &'source Contract,
    host_io: bool,
    locals: Vec<Local>,
    names: BTreeMap<&'source str, usize>,
}

impl<'source> Lower<'_, 'source> {
    fn declare(&mut self, name: &'source str, kind: LocalKind, mutable: bool) -> Check<usize> {
        let id = self.locals.len();
        if id == 23 || matches!(name, "result" | "_") || self.names.insert(name, id).is_some() {
            return Err(
                "storage proof local declaration is invalid or exceeds its local limit".into(),
            );
        }
        self.locals.push(Local {
            kind,
            live: true,
            mutable,
        });
        Ok(id)
    }

    fn local(&self, expr: &Expr, kind: LocalKind) -> Check<usize> {
        let Expr::Name(name) = expr else {
            return Err(OUTSIDE.into());
        };
        let &id = self.names.get(name.as_str()).ok_or(OUTSIDE)?;
        let local = &self.locals[id];
        if !local.live || local.kind != kind {
            return Err("storage proof requires a live local of the expected type".into());
        }
        Ok(id)
    }

    fn owner(&self, expr: &Expr, mutable: bool) -> Check<usize> {
        let id = self.local(expr, LocalKind::Owner)?;
        if mutable && !self.locals[id].mutable {
            return Err("transfer requires mutable storage places".into());
        }
        Ok(id)
    }

    fn move_owner(&mut self, id: usize) {
        self.locals[id].live = false;
    }

    fn boolean(&self, expr: &Expr) -> Check<Boolean> {
        match expr {
            Expr::Bool(value) => Ok(Boolean::Literal(*value)),
            _ => Ok(Boolean::Local(self.local(expr, LocalKind::Boolean)?)),
        }
    }

    fn statement(&mut self, statement: &'source Statement) -> Check<Instruction> {
        match statement {
            Statement::Let { name, ty, value } | Statement::LetMutable { name, ty, value } => {
                let mutable = matches!(statement, Statement::LetMutable { .. });
                if let Expr::Name(local) = value
                    && self
                        .names
                        .get(local.as_str())
                        .is_some_and(|&id| self.locals[id].kind == LocalKind::Owner)
                {
                    let from = self.owner(value, false)?;
                    self.annotation(ty.as_ref(), Shape::Storage(self.element))?;
                    let to = self.declare(name, LocalKind::Owner, mutable)?;
                    self.move_owner(from);
                    return Ok(Instruction::Move { from, to });
                }
                self.annotation(ty.as_ref(), Shape::Scalar(Ty::Bool))?;
                if let Expr::Call {
                    path,
                    type_arguments,
                    args,
                    ..
                } = value
                    && path == &["transfer_initialized"]
                    && type_arguments.is_empty()
                    && let [source, destination] = args.as_slice()
                {
                    let from = self.owner(source, true)?;
                    let to = self.owner(destination, true)?;
                    if from == to {
                        return Err("transfer requires distinct storage owners".into());
                    }
                    let result = self.declare(name, LocalKind::Boolean, mutable)?;
                    return Ok(Instruction::Transfer { from, to, result });
                }
                let value = self.boolean(value)?;
                let to = self.declare(name, LocalKind::Boolean, mutable)?;
                Ok(Instruction::SetBoolean { to, value })
            }
            Statement::Assert(expr) => Ok(Instruction::Assert(self.boolean(expr)?)),
            Statement::Expr(Expr::Call {
                path,
                type_arguments,
                args,
                ..
            }) => {
                let ([name], [owner]) = (path.as_slice(), args.as_slice()) else {
                    return Err(OUTSIDE.into());
                };
                if !self.host_io {
                    return Err(OUTSIDE.into());
                }
                match type_arguments.as_slice() {
                    [] if name == "release_storage" => {}
                    [element]
                        if self.types.resolve(element, &self.parameters, 64)? == self.element =>
                    {
                        self.check_release(name)?;
                    }
                    _ => return Err(OUTSIDE.into()),
                }
                let owner = self.owner(owner, false)?;
                self.move_owner(owner);
                Ok(Instruction::Release(owner))
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    fn annotation(&mut self, ty: Option<&crate::syntax::Type>, expected: Shape) -> Check<()> {
        if let Some(ty) = ty {
            let id = self.types.resolve(ty, &self.parameters, 64)?;
            if self.types.shapes[id] != expected {
                return Err("storage proof local annotation has a different type".into());
            }
        }
        Ok(())
    }

    fn check_release(&self, name: &str) -> Check<()> {
        if crate::elaborate::builtin(name)
            || self
                .provider
                .private_functions
                .iter()
                .any(|function| function.name == name)
            || self
                .provider
                .externals
                .iter()
                .any(|external| external.declaration.name == name)
        {
            return Err(
                "storage release must resolve to an admitted operation in this provider".into(),
            );
        }
        let unique = |functions: &'source [crate::syntax::Function]| {
            let mut matches = functions.iter().filter(|function| function.name == name);
            matches.next().filter(|_| matches.next().is_none())
        };
        let contract = unique(&self.contract.functions).ok_or(OUTSIDE)?;
        let body = unique(&self.provider.functions).ok_or(OUTSIDE)?;
        crate::portable_storage::check_empty_release(contract, body)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_source;

    const VEC: &str = include_str!("../../library/collections/vec/vec.truss");
    const INLINE: &str = include_str!("../../library/collections/vec/inline/inline_vec.truss");

    fn roots(contract: &str, provider: &str, helper: &str) -> Check<Vec<Judgment>> {
        let contract = parse_source(contract)?;
        let provider = parse_source(provider)?;
        let implementation = &provider.implementations[0];
        let id = implementation
            .private_functions
            .iter()
            .position(|function| function.name == helper)
            .unwrap();
        transfer_judgments(
            &contract.records,
            &contract.contracts[0],
            implementation,
            id,
        )
    }

    #[test]
    fn reconstructs_actual_inline_vec_transfer_before_layout() {
        let approved = roots(VEC, INLINE, "move_to").unwrap();
        assert_eq!(approved.len(), 1);
        let leaf = &approved[0];
        assert_eq!(
            truss::digest::Digest::from_bytes(leaf.key).to_string(),
            "9c99f56cb458cdc3db67592f3ed22e9f4e058475408101492e29e578c7c06b99",
        );
        let witness = leaf.prove().unwrap();
        leaf.replay(&witness).unwrap();

        let renamed = INLINE
            .replace("move_to", "relocate")
            .replace("close_empty", "retire")
            .replace(
                "let mutable input = original",
                "let mutable left = original",
            )
            .replace(
                "transfer_initialized(input, output)",
                "transfer_initialized(left, output)",
            )
            .replace("retire<Element>(input)", "retire<Element>(left)");
        let contract = VEC.replace("close_empty", "retire");
        let renamed = roots(&contract, &renamed, "relocate").unwrap();
        assert_eq!(renamed.len(), 1);
        assert_eq!(renamed[0].key, leaf.key);
        renamed[0].replay(&witness).unwrap();
        let reordered = INLINE
            .replace("requires grown.len == 0 and grown.capacity >= original.len",
                "requires original.len <= grown.capacity\n        requires 0 == grown.len")
            .replace("ensures same_elements(result, old(original)) and result.capacity == old(grown.capacity)",
                "ensures old(grown.capacity) == result.capacity and same_elements(old(original), result)");
        let reordered = roots(VEC, &reordered, "move_to").unwrap();
        assert_eq!(reordered[0].key, leaf.key);
        reordered[0].replay(&witness).unwrap();
    }

    #[test]
    fn transfer_rejects_an_unproved_assertion_or_changed_owner_flow() {
        let changed = INLINE.replace("grown.capacity >= original.len", "grown.capacity >= 0");
        assert!(roots(VEC, &changed, "move_to").is_err());
        for changed in [
            INLINE.replace(
                "transfer_initialized(input, output)",
                "transfer_initialized(input, input)",
            ),
            INLINE.replace("let mutable input = original", "let input = original"),
            INLINE.replace(
                "close_empty<Element>(input)",
                "close_empty<Element>(original)",
            ),
            INLINE.replace("close_empty<Element>(input)", ""),
            INLINE.replace(
                "Some(retained) => close_empty<Element>(retained)",
                "Some(retained) => close_empty<Element>(vector)",
            ),
            INLINE.replace("assert transferred", "assert true"),
            INLINE.replace(
                "same_elements(result, old(original))",
                "same_elements(result, old(grown))",
            ),
            INLINE.replace("old(grown.capacity)", "grown.capacity"),
        ] {
            assert_ne!(changed, INLINE);
            assert!(
                roots(VEC, &changed, "move_to").is_err(),
                "accepted invalid transfer body: {changed}"
            );
        }
    }
}
