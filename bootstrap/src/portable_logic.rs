// Copyright Bret Taylor

//! Experimental interchange for explicit derivations of approved mathematical judgments.
//!
//! The source-to-judgment correspondence is a separate obligation. The
//! subject comes from the verifier's input, never from the proof.

use std::{
    ffi::OsString,
    fs::File,
    io::{Read, Write},
    path::Path,
    process::ExitCode,
};

use truss::digest::sha256;

#[path = "portable_bundle.rs"]
mod bundle;
#[path = "portable_loop.rs"]
mod loops;
#[path = "portable_store.rs"]
mod store;

pub(crate) use store::export as export_program;
pub(crate) use store::package_store_subject;

pub(crate) use bundle::{MAX_ROOTS as MAX_CLAIM_ROOTS, roots as approved_roots};

const SUBJECT: &[u8; 8] = b"TRJDG\x01\0\0";
const PROOF: &[u8; 8] = b"TRLGC\x01\0\0";
const ORDERED_PROOF: &[u8; 8] = b"TRLGC\x02\0\0";
const MAX_STEPS: usize = 128;
const MAX_PARAMETERS: usize = 32;
const MAX_TERMS: usize = 512;
const MAX_DEPTH: usize = 16;
const MAX_SUBSTITUTION_STEPS: usize = 4096;
const AND: u8 = 13;
const FORALL: u8 = 14;
const EXISTS: u8 = 15;
const LESS: u8 = 10;
const EQUAL: u8 = 12;
const LESS_EQUAL: u8 = 16;
const ADD: u8 = 17;
const SUBTRACT: u8 = 18;
const NATURAL: u8 = 1;
const FORMULA: u8 = 4;
const PARAMETER: u8 = 1;
const LENGTH: u8 = 2;
const INDEX: u8 = 3;
const LITERAL: u8 = 4;
const READ: u8 = 5;
const ELEMENT_PARAMETER: u8 = 6;
const ASSUME: u8 = 1;
const LEFT: u8 = 2;
const RIGHT: u8 = 3;
const INSTANTIATE: u8 = 4;
const CONJOIN: u8 = 5;
const INTRODUCE_WITNESS: u8 = 6;
const CHAIN_ORDER: u8 = 7;
const REVERSE_EQUALITY: u8 = 8;
const MAX_SUBJECT_BYTES: usize = 15 + MAX_PARAMETERS + 9 * MAX_TERMS;
pub(crate) const MAX_PROOF_BYTES: usize = 42 + 7 * MAX_STEPS;

type Check<T> = Result<T, String>;

pub(crate) fn package_lemma_subject(
    owner: &str,
    member: &str,
    judgment: Vec<u8>,
) -> Check<Vec<u8>> {
    let mut identity = b"truss-package-public-lemma-v1\0".to_vec();
    for name in [owner, member] {
        let length = u32::try_from(name.len()).map_err(|_| "portable lemma name too long")?;
        identity.extend_from_slice(&length.to_le_bytes());
        identity.extend_from_slice(name.as_bytes());
    }
    bundle::encode(sha256(&identity).as_bytes(), &[judgment])
}

#[repr(u8)]
#[derive(Clone, Copy)]
pub(crate) enum ParameterSort {
    Bytes = 2,
    Words = 3,
    UInt8 = 8,
    UInt16 = 16,
    UInt32 = 32,
    UInt64 = 64,
}

fn is_natural_parameter(sort: u8) -> bool {
    matches!(sort, NATURAL | 8 | 16 | 32 | 64)
}

#[repr(u8)]
pub(crate) enum NodeTag {
    Parameter = PARAMETER,
    Length = LENGTH,
    Index = INDEX,
    Literal = LITERAL,
    Read = READ,
    ElementParameter = ELEMENT_PARAMETER,
    Less = LESS,
    NotEqual = 11,
    Equal = EQUAL,
    And = AND,
    Forall = FORALL,
    Exists = EXISTS,
    LessEqual = LESS_EQUAL,
    Add = ADD,
    Subtract = SUBTRACT,
}

pub(crate) struct SubjectBuilder(Judgment);

impl SubjectBuilder {
    pub(crate) fn new(parameters: &[ParameterSort]) -> Check<Self> {
        if parameters.len() > MAX_PARAMETERS {
            return Err("portable judgment exceeds its parameter limit".into());
        }
        Ok(Self(Judgment {
            parameters: parameters.iter().map(|&sort| sort as u8).collect(),
            nodes: Vec::new(),
            input_nodes: 0,
            premises: Vec::new(),
            goal: 0,
        }))
    }

    pub(crate) fn node(&mut self, tag: NodeTag, a: usize, b: usize) -> Check<usize> {
        if a > usize::from(u16::MAX) || b > usize::from(u16::MAX) {
            return Err("portable judgment node exceeds its operand width".into());
        }
        self.0.intern(Row::simple(tag as u8, a, b))
    }

    pub(crate) fn finish(self, premises: &[usize], goal: usize) -> Check<Vec<u8>> {
        if premises.len() > self.0.nodes.len() {
            return Err("portable judgment exceeds its premise limit".into());
        }
        let mut bytes = SUBJECT.to_vec();
        bytes.push(self.0.parameters.len() as u8);
        bytes.extend_from_slice(&(self.0.nodes.len() as u16).to_le_bytes());
        bytes.extend_from_slice(&(premises.len() as u16).to_le_bytes());
        bytes.extend_from_slice(&self.0.parameters);
        for node in &self.0.nodes {
            node.row.append(&mut bytes);
        }
        for id in premises.iter().copied().chain([goal]) {
            self.0.closed_formula(id)?;
            bytes.extend_from_slice(&(id as u16).to_le_bytes());
        }
        Ok(bytes)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Row {
    rule: u8,
    a: usize,
    b: usize,
    c: usize,
}

impl Row {
    fn simple(rule: u8, a: usize, b: usize) -> Self {
        Self { rule, a, b, c: 0 }
    }

    fn append(self, out: &mut Vec<u8>) {
        out.push(self.rule);
        for operand in [self.a, self.b, self.c] {
            out.extend_from_slice(&(operand as u16).to_le_bytes());
        }
    }

    fn ordered(self) -> bool {
        matches!(self.rule, LESS | EQUAL | LESS_EQUAL)
    }

    fn chain(self, next: Self) -> Option<Self> {
        if !self.ordered() || !next.ordered() || self.b != next.a {
            return None;
        }
        let rule = if self.rule == LESS || next.rule == LESS {
            LESS
        } else if self.rule == LESS_EQUAL || next.rule == LESS_EQUAL {
            LESS_EQUAL
        } else {
            EQUAL
        };
        Some(Self::simple(rule, self.a, next.b))
    }
}

#[derive(Clone, Copy)]
struct Node {
    row: Row,
    sort: u8,
    scope: usize,
    depth: usize,
}

impl Node {
    fn natural_witness(self) -> bool {
        self.scope == 0 && matches!(self.row.rule, PARAMETER | LENGTH | LITERAL)
    }
}

struct Judgment {
    parameters: Vec<u8>,
    nodes: Vec<Node>,
    input_nodes: usize,
    premises: Vec<usize>,
    goal: usize,
}

impl Judgment {
    fn decode(bytes: &[u8]) -> Check<Self> {
        let mut input = Input(bytes);
        if input.take(8)? != SUBJECT {
            return Err("unknown portable judgment format".into());
        }
        let parameters = usize::from(input.byte()?);
        let nodes = input.word()?;
        let premises = input.word()?;
        if parameters > MAX_PARAMETERS || nodes == 0 || nodes > MAX_TERMS || premises > nodes {
            return Err("portable judgment exceeds its limits".into());
        }
        let parameters = input.take(parameters)?.to_vec();
        if parameters
            .iter()
            .any(|&sort| !matches!(sort, 2 | 3) && !is_natural_parameter(sort))
        {
            return Err("unknown portable parameter sort".into());
        }
        let mut judgment = Self {
            parameters,
            nodes: Vec::new(),
            input_nodes: nodes,
            premises: Vec::new(),
            goal: 0,
        };
        for index in 0..nodes {
            if judgment.intern(input.row()?)? != index {
                return Err("duplicate portable judgment node".into());
            }
        }
        for _ in 0..premises {
            let premise = input.word()?;
            judgment.closed_formula(premise)?;
            judgment.premises.push(premise);
        }
        judgment.goal = input.word()?;
        judgment.closed_formula(judgment.goal)?;
        input.finish()?;
        Ok(judgment)
    }

    fn get(&self, id: usize) -> Check<Node> {
        self.nodes
            .get(id)
            .copied()
            .ok_or_else(|| "unknown portable term".into())
    }

    fn closed_formula(&self, id: usize) -> Check<()> {
        let node = self.get(id)?;
        if node.sort == FORMULA && node.scope == 0 {
            Ok(())
        } else {
            Err("expected a closed portable formula".into())
        }
    }

    fn intern(&mut self, row: Row) -> Check<usize> {
        if let Some(existing) = self.nodes.iter().position(|node| node.row == row) {
            return Ok(existing);
        }
        if self.nodes.len() == MAX_TERMS || row.c != 0 {
            return Err("invalid or oversized portable term table".into());
        }
        let parameter = |slot| self.parameters.get(slot).copied().unwrap_or(0);
        let (sort, scope, depth) = match row.rule {
            PARAMETER if row.b == 0 && is_natural_parameter(parameter(row.a)) => (NATURAL, 0, 1),
            ELEMENT_PARAMETER if row.b == 0 => {
                let sort = match parameter(row.a) {
                    8 => 2,
                    64 => 3,
                    _ => return Err("portable element parameter needs UInt8 or UInt64".into()),
                };
                (sort, 0, 1)
            }
            LENGTH if row.b == 0 && matches!(parameter(row.a), 2 | 3) => (NATURAL, 0, 1),
            INDEX if row.b == 0 && row.a < MAX_DEPTH => (NATURAL, row.a + 1, 1),
            LITERAL if row.b == 0 => (NATURAL, 0, 1),
            READ if matches!(parameter(row.a), 2 | 3) => {
                let index = self.get(row.b)?;
                if index.sort != NATURAL {
                    return Err("portable sequence index must have natural sort".into());
                }
                (parameter(row.a), index.scope, index.depth + 1)
            }
            ADD | SUBTRACT => {
                let a = self.get(row.a)?;
                let b = self.get(row.b)?;
                if a.sort != NATURAL || b.sort != NATURAL {
                    return Err("portable arithmetic needs integer operands".into());
                }
                (NATURAL, a.scope.max(b.scope), a.depth.max(b.depth) + 1)
            }
            LESS..=LESS_EQUAL => {
                let a = self.get(row.a)?;
                let b = self.get(row.b)?;
                let valid = match row.rule {
                    AND => a.sort == FORMULA && b.sort == FORMULA,
                    FORALL | EXISTS => a.sort == NATURAL && b.sort == FORMULA,
                    _ => a.sort != FORMULA && a.sort == b.sort,
                };
                if !valid {
                    return Err("sort mismatch in portable formula".into());
                }
                let scope = if matches!(row.rule, FORALL | EXISTS) {
                    b.scope.saturating_sub(1)
                } else {
                    b.scope
                };
                (FORMULA, a.scope.max(scope), a.depth.max(b.depth) + 1)
            }
            _ => return Err("unknown or ill-formed portable term".into()),
        };
        if depth > MAX_DEPTH {
            return Err("portable term nesting exceeds limit".into());
        }
        let id = self.nodes.len();
        self.nodes.push(Node {
            row,
            sort,
            scope,
            depth,
        });
        Ok(id)
    }

    fn substitute(
        &mut self,
        id: usize,
        variable: usize,
        witness: usize,
        remaining: &mut usize,
    ) -> Check<usize> {
        *remaining = remaining
            .checked_sub(1)
            .ok_or("portable binder substitution exceeds its work limit")?;
        let node = self.get(id)?;
        if node.scope <= variable {
            return Ok(id);
        }
        let mut row = node.row;
        match row.rule {
            INDEX if row.a == variable => return Ok(witness),
            INDEX => row.a -= 1,
            READ => row.b = self.substitute(row.b, variable, witness, remaining)?,
            LESS..=SUBTRACT => {
                row.a = self.substitute(row.a, variable, witness, remaining)?;
                row.b = self.substitute(
                    row.b,
                    variable + usize::from(matches!(row.rule, FORALL | EXISTS)),
                    witness,
                    remaining,
                )?;
            }
            _ => return Err("invalid scoped portable term".into()),
        }
        self.intern(row)
    }

    fn step(&mut self, evidence: Row, known: &[usize]) -> Check<usize> {
        let fact = |id| {
            known
                .get(id)
                .copied()
                .ok_or("unknown earlier portable proof step")
        };
        match evidence.rule {
            ASSUME if evidence.b == 0 && evidence.c == 0 => self
                .premises
                .get(evidence.a)
                .copied()
                .ok_or_else(|| "unknown portable premise".into()),
            LEFT | RIGHT if evidence.b == 0 && evidence.c == 0 => {
                let conjunction = self.get(fact(evidence.a)?)?.row;
                if conjunction.rule != AND {
                    return Err("portable projection expects a conjunction".into());
                }
                Ok(if evidence.rule == LEFT {
                    conjunction.a
                } else {
                    conjunction.b
                })
            }
            INSTANTIATE => {
                let universal = self.get(fact(evidence.a)?)?.row;
                if universal.rule != FORALL || evidence.b >= self.input_nodes {
                    return Err(
                        "portable instantiation expects a universal and a subject witness".into(),
                    );
                }
                let witness = self.get(evidence.b)?;
                let bound = self.get(fact(evidence.c)?)?.row;
                if !witness.natural_witness() || bound != Row::simple(LESS, evidence.b, universal.a)
                {
                    return Err("portable witness lacks its exact upper bound".into());
                }
                let mut remaining = MAX_SUBSTITUTION_STEPS;
                self.substitute(universal.b, 0, evidence.b, &mut remaining)
            }
            CONJOIN if evidence.c == 0 => {
                self.intern(Row::simple(AND, fact(evidence.a)?, fact(evidence.b)?))
            }
            INTRODUCE_WITNESS => {
                self.closed_formula(evidence.a)?;
                let existential = self.get(evidence.a)?.row;
                let witness = self.get(evidence.b)?;
                let proof = self.get(fact(evidence.c)?)?.row;
                if evidence.a >= self.input_nodes
                    || evidence.b >= self.input_nodes
                    || existential.rule != EXISTS
                    || !witness.natural_witness()
                    || proof.rule != AND
                    || self.get(proof.a)?.row != Row::simple(LESS, evidence.b, existential.a)
                {
                    return Err("portable existential witness lacks its exact upper bound".into());
                }
                let mut remaining = MAX_SUBSTITUTION_STEPS;
                let body = self.substitute(existential.b, 0, evidence.b, &mut remaining)?;
                if proof.b != body {
                    return Err("portable existential witness lacks its instantiated body".into());
                }
                Ok(evidence.a)
            }
            CHAIN_ORDER if evidence.c == 0 => {
                let first = self.get(fact(evidence.a)?)?.row;
                let next = self.get(fact(evidence.b)?)?.row;
                self.intern(
                    first
                        .chain(next)
                        .ok_or("portable order has no common middle term")?,
                )
            }
            REVERSE_EQUALITY if evidence.b == 0 && evidence.c == 0 => {
                let pair = self.get(fact(evidence.a)?)?.row;
                if pair.rule != EQUAL {
                    return Err("portable reversal requires an equality".into());
                }
                self.intern(Row::simple(EQUAL, pair.b, pair.a))
            }
            _ => Err("unknown or ill-formed portable proof rule".into()),
        }
    }

    fn replay(&mut self, bytes: &[u8], subject: &[u8]) -> Check<()> {
        let mut input = Input(bytes);
        let version = input.take(8)?;
        if (version != PROOF && version != ORDERED_PROOF)
            || input.take(32)? != sha256(subject).as_bytes()
        {
            return Err("portable proof does not bind the approved judgment".into());
        }
        let count = input.word()?;
        if count == 0 || count > MAX_STEPS {
            return Err("portable proof step count is invalid".into());
        }
        let mut known = Vec::new();
        for _ in 0..count {
            let row = input.row()?;
            if version == PROOF && row.rule >= CHAIN_ORDER {
                return Err("ordered deduction requires portable proof version 2".into());
            }
            let result = self.step(row, &known)?;
            known.push(result);
        }
        input.finish()?;
        if known.last() == Some(&self.goal) {
            Ok(())
        } else {
            Err("portable proof does not conclude the approved goal".into())
        }
    }

    fn prove(&mut self, subject: &[u8]) -> Check<Vec<u8>> {
        let mut known = Vec::new();
        let mut trace = Vec::new();
        for premise in 0..self.premises.len() {
            self.offer(Row::simple(ASSUME, premise, 0), &mut known, &mut trace)?;
            if known.last() == Some(&self.goal) {
                return Ok(encode(subject, &trace));
            }
        }
        loop {
            let previous = known.len();
            let mut at = 0;
            while at < known.len() {
                let row = self.get(known[at])?.row;
                if row.rule == AND {
                    for rule in [LEFT, RIGHT] {
                        self.offer(Row::simple(rule, at, 0), &mut known, &mut trace)?;
                        if known.last() == Some(&self.goal) {
                            return Ok(encode(subject, &trace));
                        }
                    }
                }
                if row.rule == FORALL {
                    let mut bound = 0;
                    while bound < known.len() {
                        let comparison = self.get(known[bound])?.row;
                        if comparison.rule == LESS
                            && comparison.b == row.a
                            && comparison.a < self.input_nodes
                        {
                            let witness = self.get(comparison.a)?;
                            if witness.natural_witness() {
                                self.offer(
                                    Row {
                                        rule: INSTANTIATE,
                                        a: at,
                                        b: comparison.a,
                                        c: bound,
                                    },
                                    &mut known,
                                    &mut trace,
                                )?;
                                if known.last() == Some(&self.goal) {
                                    return Ok(encode(subject, &trace));
                                }
                            }
                        }
                        bound += 1;
                    }
                }
                at += 1;
            }
            if known.len() == previous {
                if self.introduce_goal(&mut known, &mut trace)?
                    || self.derive_order(&mut known, &mut trace)?
                {
                    return Ok(encode(subject, &trace));
                }
                if known.len() == previous {
                    return Err("portable rules could not derive the approved goal".into());
                }
            }
        }
    }

    fn derive_order(&mut self, known: &mut Vec<usize>, trace: &mut Vec<Row>) -> Check<bool> {
        for at in 0..known.len() {
            let row = self.get(known[at])?.row;
            if !row.ordered() {
                continue;
            }
            if row.rule == EQUAL {
                self.offer(Row::simple(REVERSE_EQUALITY, at, 0), known, trace)?;
                if known.last() == Some(&self.goal) {
                    return Ok(true);
                }
            }
            for next in 0..known.len() {
                let other = self.get(known[next])?.row;
                if row.chain(other).is_some() {
                    self.offer(Row::simple(CHAIN_ORDER, at, next), known, trace)?;
                    if known.last() == Some(&self.goal) {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn introduce_goal(&mut self, known: &mut Vec<usize>, trace: &mut Vec<Row>) -> Check<bool> {
        let goal = self.get(self.goal)?.row;
        let position = |known: &[usize], node| known.iter().position(|&value| value == node);
        if goal.rule == AND {
            if let (Some(left), Some(right)) = (position(known, goal.a), position(known, goal.b)) {
                self.offer(Row::simple(CONJOIN, left, right), known, trace)?;
            }
        } else if goal.rule == EXISTS {
            for bound in 0..known.len() {
                let pair = self.get(known[bound])?.row;
                if pair.rule != LESS || pair.b != goal.a || pair.a >= self.input_nodes {
                    continue;
                }
                let witness = self.get(pair.a)?;
                if !witness.natural_witness() {
                    continue;
                }
                let mut remaining = MAX_SUBSTITUTION_STEPS;
                let body = self.substitute(goal.b, 0, pair.a, &mut remaining)?;
                if let Some(body_step) = position(known, body) {
                    let conjunction = self.intern(Row::simple(AND, known[bound], body))?;
                    self.offer(Row::simple(CONJOIN, bound, body_step), known, trace)?;
                    let premise = position(known, conjunction).ok_or("missing witness proof")?;
                    self.offer(
                        Row {
                            rule: INTRODUCE_WITNESS,
                            a: self.goal,
                            b: pair.a,
                            c: premise,
                        },
                        known,
                        trace,
                    )?;
                    break;
                }
            }
        }
        Ok(known.last() == Some(&self.goal))
    }

    fn offer(&mut self, rule: Row, known: &mut Vec<usize>, trace: &mut Vec<Row>) -> Check<()> {
        let result = self.step(rule, known)?;
        if !known.contains(&result) {
            if known.len() == MAX_STEPS {
                return Err("portable proof exceeds the step limit".into());
            }
            known.push(result);
            trace.push(rule);
        }
        Ok(())
    }
}

fn encode(subject: &[u8], steps: &[Row]) -> Vec<u8> {
    let version = if steps.iter().any(|step| step.rule >= CHAIN_ORDER) {
        ORDERED_PROOF
    } else {
        PROOF
    };
    let mut bytes = version.to_vec();
    bytes.extend_from_slice(sha256(subject).as_bytes());
    bytes.extend_from_slice(&(steps.len() as u16).to_le_bytes());
    for &step in steps {
        step.append(&mut bytes);
    }
    bytes
}

pub(crate) fn prove_checked(subject: &[u8]) -> Check<Vec<u8>> {
    let proof = Judgment::decode(subject)?.prove(subject)?;
    Judgment::decode(subject)?.replay(&proof, subject)?;
    Ok(proof)
}

pub(crate) fn replay_checked(subject: &[u8], proof: &[u8]) -> Check<()> {
    Judgment::decode(subject)?.replay(proof, subject)
}

/// Candidate lookup only. Replay still checks the digest and every step.
pub(crate) fn witness_subject(proof: &[u8]) -> Option<[u8; 32]> {
    let (magic, digest) = proof.get(..40)?.split_at(8);
    (magic == PROOF || magic == ORDERED_PROOF).then(|| digest.try_into().unwrap())
}

struct Input<'a>(&'a [u8]);

impl<'a> Input<'a> {
    fn take(&mut self, len: usize) -> Check<&'a [u8]> {
        let (front, rest) = self
            .0
            .split_at_checked(len)
            .ok_or("truncated portable data")?;
        self.0 = rest;
        Ok(front)
    }

    fn byte(&mut self) -> Check<u8> {
        Ok(self.take(1)?[0])
    }

    fn word(&mut self) -> Check<usize> {
        Ok(usize::from(u16::from_le_bytes(
            self.take(2)?.try_into().unwrap(),
        )))
    }

    fn row(&mut self) -> Check<Row> {
        Ok(Row {
            rule: self.byte()?,
            a: self.word()?,
            b: self.word()?,
            c: self.word()?,
        })
    }

    fn finish(&self) -> Check<()> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err("trailing portable data".into())
        }
    }
}

fn read(path: &OsString, maximum: usize) -> Check<Vec<u8>> {
    let path = Path::new(path);
    let mut bytes = Vec::new();
    let file = File::open(path).map_err(|error| format!("{}: {error}", path.display()))?;
    file.take((maximum + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|error| error.to_string())?;
    if bytes.len() > maximum {
        return Err("portable input exceeds its byte limit".into());
    }
    Ok(bytes)
}

pub(crate) fn execute(replay: bool, args: Vec<OsString>) -> Check<ExitCode> {
    if args.len() != if replay { 2 } else { 1 } {
        return Err("expected a portable judgment path and a proof path for replay".into());
    }
    let subject = read(&args[0], bundle::MAX_SUBJECT)?;
    let bundled = subject.starts_with(bundle::SUBJECT);
    if replay {
        let proof = read(
            &args[1],
            if bundled {
                bundle::MAX_PROOF
            } else {
                MAX_PROOF_BYTES
            },
        )?;
        if bundled {
            bundle::replay(&subject, &proof)?;
        } else {
            Judgment::decode(&subject)?.replay(&proof, &subject)?;
        }
    } else {
        let proof = if bundled {
            bundle::prove(&subject)?
        } else {
            prove_checked(&subject)?
        };
        std::io::stdout()
            .lock()
            .write_all(&proof)
            .map_err(|error| error.to_string())?;
    }
    Ok(ExitCode::SUCCESS)
}
