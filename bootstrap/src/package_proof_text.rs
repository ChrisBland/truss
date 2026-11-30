// Copyright Bret Taylor

//! Canonical text for the package evidence envelope. Witnesses retain the
//! typed payloads that the existing obligation checkers replay and hash.

use std::{fmt::Write, iter::Peekable, str::SplitTerminator};

use super::{
    AFFINE, Block, Check, Digest, Entry, Evidence, FUNCTION, LOWERING_CHOICE, PORTABLE_LOGIC,
    PROVIDER_OPERATION, PUBLIC_LEMMA, SUPPORT, block_id, portable_affine, portable_logic,
};

const HEADER: &str = "truss-proof-v1";
const CLAIM_KINDS: [&str; 5] = ["lemma", "operation", "support", "lowering", "function"];
const LOGIC_HEADER_BYTES: usize = 42;
const LOGIC_ROW_BYTES: usize = 7;
const LOGIC_MAGIC: [[u8; 8]; 2] = [*b"TRLGC\x01\0\0", *b"TRLGC\x02\0\0"];
const MAX_LOGIC_STEPS: usize =
    (portable_logic::MAX_PROOF_BYTES - LOGIC_HEADER_BYTES) / LOGIC_ROW_BYTES;
const LOGIC_STEPS: [(&str, &str); 8] = [
    ("assume", "p"),
    ("left", "@"),
    ("right", "@"),
    ("instantiate", "@t@"),
    ("conjoin", "@@"),
    ("introduce-witness", "tt@"),
    ("chain-order", "@@"),
    ("reverse-equality", "@"),
];
const LOWERING_RULE: &str = " unsigned-remainder-mask retain ";

pub(super) fn decode(bytes: &[u8]) -> Check<Evidence<'_>> {
    let input = std::str::from_utf8(bytes).map_err(|_| "invalid package proof text encoding")?;
    let mut lines = Lines {
        text: input.split_terminator('\n').peekable(),
        number: 0,
    };
    if !input.ends_with('\n') {
        return Err("package proof text must end with a newline".into());
    }
    let mut header = lines.take()?;
    header.expect(HEADER)?;
    header.end()?;

    let mut claims = Vec::<ParsedClaim<'_>>::new();
    let mut blocks = Vec::new();
    let mut offsets = std::collections::BTreeMap::new();
    let mut ordering = None;
    while lines.has_line() {
        lines.take()?.end()?;
        let mut line = lines.take()?;
        if line.starts_with("claim ") && blocks.is_empty() {
            let claim = read_claim(line, &mut lines)?;
            if claims
                .last()
                .is_some_and(|previous| previous.entry.key() >= claim.entry.key())
            {
                return Err(line.error("unordered or duplicate proof claim"));
            }
            claims.push(claim);
        } else {
            line.expect("witness ")?;
            let (block, key) = read_witness(line, &mut lines)?;
            if ordering.is_some_and(|previous| previous >= key)
                || offsets.insert(block.digest, blocks.len()).is_some()
            {
                return Err(line.error("unordered or duplicate proof witness"));
            }
            ordering = Some(key);
            blocks.push((block, line));
        }
    }

    let mut referenced = vec![false; blocks.len()];
    let mut entries = Vec::with_capacity(claims.len());
    for claim in claims {
        let mut entry = claim.entry;
        entry.roots.reserve(claim.roots.len());
        for (digest, line) in claim.roots {
            let index = *offsets
                .get(&digest)
                .ok_or_else(|| line.error("root refers to an absent witness"))?;
            referenced[index] = true;
            entry.roots.push(index);
        }
        entries.push(entry);
    }
    let blocks = blocks
        .into_iter()
        .zip(referenced)
        .map(|((block, line), used)| {
            if used {
                Ok(block)
            } else {
                Err(line.error("unreferenced proof witness"))
            }
        })
        .collect::<Check<Vec<_>>>()?;
    Ok(Evidence { entries, blocks })
}

struct ParsedClaim<'a> {
    entry: Entry<'a>,
    roots: Vec<(Digest, Line<'a>)>,
}

fn read_claim<'a>(mut line: Line<'a>, lines: &mut Lines<'a>) -> Check<ParsedClaim<'a>> {
    line.expect("claim ")?;
    let kind = line.word()?;
    let kind = CLAIM_KINDS
        .iter()
        .position(|known| *known == kind)
        .ok_or_else(|| line.error("unknown proof claim kind"))? as u8
        + 1;
    line.expect(" ")?;
    let target = line.word()?;
    let (owner, name) = target.split_once('.').unwrap_or(("", target));
    if !is_name(name)
        || (target.contains('.') && !is_name(owner))
        || (matches!(kind, PUBLIC_LEMMA | PROVIDER_OPERATION | SUPPORT) && owner.is_empty())
        || (kind == FUNCTION && !owner.is_empty())
    {
        return Err(line.error("invalid name for proof claim kind"));
    }
    let (site, argument) = if kind == LOWERING_CHOICE {
        line.expect(" at ")?;
        let site = line.decimal()?;
        line.expect(LOWERING_RULE)?;
        (site, line.decimal()?)
    } else {
        (0, 0)
    };
    line.expect(" {")?;
    line.end()?;

    let mut subject = lines.take()?;
    subject.expect("  subject ")?;
    let digest = subject.digest()?;
    subject.end()?;

    let mut roots = Vec::new();
    loop {
        let mut root = lines.take()?;
        if root.starts_with("}") {
            root.expect("}")?;
            root.end()?;
            break;
        }
        if kind == LOWERING_CHOICE || roots.len() == portable_affine::MAX_ROOTS {
            return Err(root.error("invalid proof root count"));
        }
        root.expect("  root ")?;
        let reference = root.digest()?;
        root.end()?;
        roots.push((reference, root));
    }

    Ok(ParsedClaim {
        entry: Entry {
            kind,
            owner,
            name,
            site,
            argument,
            subject: digest,
            roots: Vec::new(),
        },
        roots,
    })
}

fn is_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

#[derive(Clone, Copy)]
enum Rule {
    Affine,
    Logic(usize),
}

impl Rule {
    fn number(self) -> u16 {
        match self {
            Self::Affine => AFFINE,
            Self::Logic(_) => PORTABLE_LOGIC,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Affine => "affine",
            Self::Logic(0) => "logic-v1",
            Self::Logic(_) => "logic-v2",
        }
    }
}

fn read_witness<'a>(
    mut line: Line<'a>,
    lines: &mut Lines<'a>,
) -> Check<(Block, (u16, Digest, Digest))> {
    let rule = match line.word()? {
        "affine" => Rule::Affine,
        "logic-v1" => Rule::Logic(0),
        "logic-v2" => Rule::Logic(1),
        _ => return Err(line.error("unsupported proof witness rule")),
    };
    line.expect(" ")?;
    let digest = line.digest()?;
    line.expect(" for ")?;
    let judgment = line.digest()?;
    line.expect(" {")?;
    line.end()?;
    let mut bytes = Vec::new();
    let max_steps = match rule {
        Rule::Affine => {
            bytes.extend_from_slice(&judgment);
            bytes.extend_from_slice(&[0; 8]);
            crate::linear::MAX_STEPS
        }
        Rule::Logic(version) => {
            bytes.extend_from_slice(&LOGIC_MAGIC[version]);
            bytes.extend_from_slice(&judgment);
            bytes.extend_from_slice(&[0; 2]);
            MAX_LOGIC_STEPS
        }
    };
    let mut steps = 0;
    loop {
        let mut step = lines.take()?;
        if step.starts_with("}") {
            step.expect("}")?;
            step.end()?;
            if steps == 0 {
                return Err(step.error("proof witness must have a step"));
            }
            break;
        }
        if steps == max_steps {
            return Err(step.error("proof witness exceeds the step limit"));
        }
        step.expect("  ")?;
        match rule {
            Rule::Affine => read_affine_step(&mut step, steps, &mut bytes)?,
            Rule::Logic(version) => read_logic_step(&mut step, steps, version, &mut bytes)?,
        }
        step.end()?;
        steps += 1;
    }
    match rule {
        Rule::Affine => {
            let certificate_length = bytes.len() - 36;
            bytes[32..36].copy_from_slice(&(certificate_length as u32).to_le_bytes());
            bytes[36..40].copy_from_slice(&(steps as u32).to_le_bytes());
        }
        Rule::Logic(_) => bytes[40..42].copy_from_slice(&(steps as u16).to_le_bytes()),
    }
    let rule = rule.number();
    if block_id(rule, &bytes) != digest {
        return Err(line.error("proof witness digest does not match its steps"));
    }
    Ok((
        Block {
            digest,
            rule,
            bytes,
        },
        (rule, judgment, digest),
    ))
}

fn read_affine_step(line: &mut Line<'_>, index: usize, bytes: &mut Vec<u8>) -> Check<()> {
    match line.word()? {
        "premise" => {
            line.expect(" ")?;
            let premise: u16 = line.decimal()?;
            if premise >= 256 {
                return Err(line.error("affine premise exceeds the premise limit"));
            }
            bytes.push(0);
            bytes.extend_from_slice(&premise.to_le_bytes());
        }
        "negated-goal" => bytes.push(1),
        "combine" => {
            let (weight_left, left) = affine_operand(line, index)?;
            line.expect(" +")?;
            let (weight_right, right) = affine_operand(line, index)?;
            bytes.push(2);
            bytes.extend_from_slice(&left.to_le_bytes());
            bytes.extend_from_slice(&right.to_le_bytes());
            bytes.extend_from_slice(&weight_left.to_le_bytes());
            bytes.extend_from_slice(&weight_right.to_le_bytes());
        }
        _ => return Err(line.error("unknown affine proof step")),
    }
    Ok(())
}

fn affine_operand(line: &mut Line<'_>, index: usize) -> Check<(i128, u16)> {
    line.expect(" ")?;
    let weight = line.decimal()?;
    if weight <= 0 {
        return Err(line.error("affine proof weight must be positive"));
    }
    line.expect(" * ")?;
    let step = line.reference('@', index)?;
    Ok((weight, step))
}

fn read_logic_step(
    line: &mut Line<'_>,
    index: usize,
    version: usize,
    bytes: &mut Vec<u8>,
) -> Check<()> {
    let operation = line.word()?;
    let (code, (_, arguments)) = LOGIC_STEPS
        .iter()
        .enumerate()
        .find(|(_, (name, _))| *name == operation)
        .filter(|(code, _)| version != 0 || *code < 6)
        .ok_or_else(|| line.error("unknown proof step for this logic version"))?;
    bytes.push((code + 1) as u8);
    for reference in arguments.chars() {
        line.expect(" ")?;
        let limit = if reference == '@' { index } else { 512 };
        bytes.extend_from_slice(&line.reference(reference, limit)?.to_le_bytes());
    }
    bytes.resize(bytes.len() + 2 * (3 - arguments.len()), 0);
    Ok(())
}

pub(super) fn encode(proof: &Evidence<'_>) -> Check<Vec<u8>> {
    let mut output = String::from(HEADER);
    output.push('\n');
    for entry in &proof.entries {
        writeln!(
            output,
            "\nclaim {} {}{}{}{} {{",
            CLAIM_KINDS[usize::from(entry.kind - 1)],
            entry.owner,
            if entry.owner.is_empty() { "" } else { "." },
            entry.name,
            if entry.kind == LOWERING_CHOICE {
                format!(" at {}{LOWERING_RULE}{}", entry.site, entry.argument)
            } else {
                String::new()
            },
        )
        .unwrap();
        digest_line(&mut output, "  subject ", &entry.subject);
        for &root in &entry.roots {
            digest_line(&mut output, "  root ", &proof.blocks[root].digest);
        }
        output.push_str("}\n");
    }
    let mut witnesses = proof
        .blocks
        .iter()
        .map(|block| {
            let (rule, judgment) = block.witness_key().ok_or("invalid proof witness payload")?;
            Ok(((rule, judgment, block.digest), block))
        })
        .collect::<Check<Vec<_>>>()?;
    witnesses.sort_unstable_by_key(|(key, _)| *key);
    for ((rule, judgment, digest), block) in witnesses {
        let rule = match rule {
            AFFINE => Rule::Affine,
            PORTABLE_LOGIC => Rule::Logic(usize::from(block.bytes[5] - 1)),
            _ => return Err("unsupported proof witness rule".into()),
        };
        write!(output, "\nwitness {} ", rule.name()).unwrap();
        write_digest(&mut output, &digest);
        output.push_str(" for ");
        write_digest(&mut output, &judgment);
        output.push_str(" {\n");
        match rule {
            Rule::Affine => write_affine(&mut output, &block.bytes)?,
            Rule::Logic(version) => write_logic(&mut output, &block.bytes, version)?,
        }
        output.push_str("}\n");
    }
    Ok(output.into_bytes())
}

fn write_affine(output: &mut String, bytes: &[u8]) -> Check<()> {
    let mut input = Reader(&bytes[36..]);
    let count = input.count()?;
    if count == 0 || count > crate::linear::MAX_STEPS || count > input.0.len() {
        return Err("invalid affine certificate step count".into());
    }
    for _ in 0..count {
        match input.array()? {
            [0] => writeln!(output, "  premise {}", u16::from_le_bytes(input.array()?)).unwrap(),
            [1] => output.push_str("  negated-goal\n"),
            [2] => {
                let left = u16::from_le_bytes(input.array()?);
                let right = u16::from_le_bytes(input.array()?);
                let weight_left = i128::from_le_bytes(input.array()?);
                let weight_right = i128::from_le_bytes(input.array()?);
                writeln!(
                    output,
                    "  combine {weight_left} * @{left} + {weight_right} * @{right}"
                )
                .unwrap();
            }
            _ => return Err("unknown affine proof step".into()),
        }
    }
    if !input.0.is_empty() {
        return Err("unexpected bytes after affine certificate".into());
    }
    Ok(())
}

fn write_logic(output: &mut String, bytes: &[u8], version: usize) -> Check<()> {
    let mut input = Reader(bytes.get(40..).ok_or("truncated logic proof")?);
    let count = usize::from(u16::from_le_bytes(input.array()?));
    if count == 0 || count > MAX_LOGIC_STEPS || input.0.len() != count * LOGIC_ROW_BYTES {
        return Err("invalid logic proof step count".into());
    }
    for _ in 0..count {
        let [code] = input.array()?;
        let (name, arguments) = LOGIC_STEPS
            .get(usize::from(code).wrapping_sub(1))
            .filter(|_| version != 0 || code <= 6)
            .ok_or("unknown proof step for this logic version")?;
        write!(output, "  {name}").unwrap();
        for reference in arguments.chars() {
            let value = u16::from_le_bytes(input.array()?);
            write!(output, " {reference}{value}").unwrap();
        }
        if input
            .take(2 * (3 - arguments.len()))?
            .iter()
            .any(|&byte| byte != 0)
        {
            return Err("nonzero unused logic proof operand".into());
        }
        output.push('\n');
    }
    Ok(())
}

fn digest_line(output: &mut String, prefix: &str, digest: &Digest) {
    output.push_str(prefix);
    write_digest(output, digest);
    output.push('\n');
}

fn write_digest(output: &mut String, digest: &Digest) {
    const HEX: &[u8] = b"0123456789abcdef";
    for byte in digest {
        output.push(char::from(HEX[usize::from(byte >> 4)]));
        output.push(char::from(HEX[usize::from(byte & 15)]));
    }
}

struct Lines<'a> {
    text: Peekable<SplitTerminator<'a, char>>,
    number: usize,
}

impl<'a> Lines<'a> {
    fn has_line(&mut self) -> bool {
        self.text.peek().is_some()
    }

    fn take(&mut self) -> Check<Line<'a>> {
        self.number += 1;
        let text = self.text.next().ok_or_else(|| {
            format!(
                "line {}, column 1: unexpected end of proof text",
                self.number
            )
        })?;
        Ok(Line {
            rest: text,
            length: text.len(),
            number: self.number,
        })
    }
}

#[derive(Clone, Copy)]
struct Line<'a> {
    rest: &'a str,
    length: usize,
    number: usize,
}

impl<'a> Line<'a> {
    fn error(&self, message: &str) -> String {
        format!(
            "line {}, column {}: {message}",
            self.number,
            self.length - self.rest.len() + 1
        )
    }

    fn starts_with(&self, prefix: &str) -> bool {
        self.rest.starts_with(prefix)
    }

    fn expect(&mut self, prefix: &str) -> Check<()> {
        self.rest = self
            .rest
            .strip_prefix(prefix)
            .ok_or_else(|| self.error(&format!("expected {prefix:?}")))?;
        Ok(())
    }

    fn end(&self) -> Check<()> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(self.error("unexpected trailing text"))
        }
    }

    fn word(&mut self) -> Check<&'a str> {
        let (word, rest) = self
            .rest
            .split_at(self.rest.find(' ').unwrap_or(self.rest.len()));
        if word.is_empty() {
            return Err(self.error("expected a word"));
        }
        self.rest = rest;
        Ok(word)
    }

    fn digest(&mut self) -> Check<Digest> {
        let start = *self;
        let word = self.word()?.as_bytes();
        if word.len() != 64 {
            return Err(start.error("expected a 64-digit lowercase hexadecimal digest"));
        }
        let mut digest = [0; 32];
        for (byte, digits) in digest.iter_mut().zip(word.chunks_exact(2)) {
            let nibble = |digit| match digit {
                b'0'..=b'9' => Ok(digit - b'0'),
                b'a'..=b'f' => Ok(digit - b'a' + 10),
                _ => Err(start.error("expected a 64-digit lowercase hexadecimal digest")),
            };
            *byte = nibble(digits[0])? << 4 | nibble(digits[1])?;
        }
        Ok(digest)
    }

    fn decimal<T: std::str::FromStr>(&mut self) -> Check<T> {
        let start = *self;
        let word = self.word()?;
        if !word.bytes().all(|byte| byte.is_ascii_digit())
            || (word.len() > 1 && word.starts_with('0'))
        {
            return Err(start.error("expected a canonical decimal integer"));
        }
        word.parse()
            .map_err(|_| start.error("proof integer is out of range"))
    }

    fn reference(&mut self, prefix: char, limit: usize) -> Check<u16> {
        let start = *self;
        self.rest = self
            .rest
            .strip_prefix(prefix)
            .ok_or_else(|| start.error(&format!("expected a {prefix} reference")))?;
        let reference = self.decimal()?;
        if usize::from(reference) >= limit {
            return Err(start.error("proof step reference is out of range"));
        }
        Ok(reference)
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, size: usize) -> Check<&'a [u8]> {
        let (head, rest) = self
            .0
            .split_at_checked(size)
            .ok_or("truncated typed witness")?;
        self.0 = rest;
        Ok(head)
    }

    fn array<const N: usize>(&mut self) -> Check<[u8; N]> {
        Ok(self.take(N)?.try_into().unwrap())
    }

    fn count(&mut self) -> Check<usize> {
        Ok(u32::from_le_bytes(self.array()?) as usize)
    }
}
