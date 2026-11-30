// Copyright Bret Taylor

use crate::parser::{self, SourceTokenKind};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Word,
    Integer,
    Literal,
    Punctuation,
    LineComment,
    BlockComment,
    AngleOpen,
    AngleClose,
    UnaryMinus,
}

#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    kind: Kind,
    newlines: usize,
}

impl Token<'_> {
    fn comment(self) -> bool {
        matches!(self.kind, Kind::LineComment | Kind::BlockComment)
    }

    fn word(self) -> bool {
        self.kind == Kind::Word && !operand_keyword(self.text)
    }

    fn ends_expression(self) -> bool {
        self.word()
            || matches!(self.kind, Kind::Integer | Kind::Literal | Kind::AngleClose)
            || matches!(self.text, ")" | "]" | "}")
    }
}

pub(crate) fn source(input: &str) -> Result<String, String> {
    let mut end = 0;
    let mut tokens = parser::source_tokens(input)?
        .into_iter()
        .map(|token| {
            let newlines = input.as_bytes()[end..token.bytes.start]
                .iter()
                .filter(|&&byte| byte == b'\n')
                .take(2)
                .count();
            end = token.bytes.end;
            let kind = match token.kind {
                SourceTokenKind::Word => Kind::Word,
                SourceTokenKind::Integer => Kind::Integer,
                SourceTokenKind::Literal => Kind::Literal,
                SourceTokenKind::Punctuation => Kind::Punctuation,
                SourceTokenKind::LineComment => Kind::LineComment,
                SourceTokenKind::BlockComment => Kind::BlockComment,
            };
            Token {
                text: &input[token.bytes],
                kind,
                newlines,
            }
        })
        .collect::<Vec<_>>();
    let code = tokens
        .iter()
        .enumerate()
        .filter_map(|(index, token)| (!token.comment()).then_some(index))
        .collect::<Vec<_>>();
    mark_type_angles(&mut tokens, &code);
    let mut previous = None;
    for index in code {
        let token = &mut tokens[index];
        if token.text == "-" && !previous.is_some_and(Token::ends_expression) {
            token.kind = Kind::UnaryMinus;
        }
        previous = Some(*token);
    }
    Ok(render(&tokens, input.len()))
}

fn operand_keyword(text: &str) -> bool {
    matches!(
        text,
        "if" | "while"
            | "match"
            | "return"
            | "try"
            | "assert"
            | "apply"
            | "requires"
            | "ensures"
            | "invariant"
            | "decreases"
            | "and"
            | "or"
            | "modulo"
            | "let"
            | "mutable"
            | "else"
            | "defer"
    )
}

fn type_word(token: Token<'_>) -> bool {
    token.word() && !matches!(token.text, "true" | "false")
}

fn type_prefix(token: Token<'_>) -> bool {
    matches!(token.text, "<" | "," | "[" | "&" | "mutable")
}

fn after_type_angle(token: Token<'_>) -> bool {
    matches!(
        token.text,
        "(" | ")"
            | "]"
            | ">"
            | ","
            | ";"
            | "{"
            | "}"
            | "="
            | "borrows"
            | "imports"
            | "effects"
            | "requires"
            | "ensures"
            | "terminates"
            | "deterministic_bytes"
            | "decreases"
            | "function"
            | "private"
            | "external"
            | "const"
            | "record"
            | "enum"
            | "model"
            | "opaque"
            | "representation"
            | "layout"
    )
}

// Angle punctuation also spells ordered comparisons. Only treat it as a
// delimiter when it encloses type-shaped tokens and ends at a type boundary.
// This pass leaves all source tokens intact even when no candidate matches.
fn mark_type_angles(tokens: &mut [Token<'_>], code: &[usize]) {
    let mut candidates = Vec::<(usize, usize)>::new();
    let mut square_depth = 0usize;
    let mut previous = None::<usize>;
    let mut unit = false;
    for (position, &index) in code.iter().enumerate() {
        let token = tokens[index];
        let prev = previous.map(|index| tokens[index]);
        let next = code.get(position + 1).map(|&index| tokens[index]);
        let in_array = candidates
            .last()
            .is_some_and(|&(_, depth)| depth < square_depth);
        let unit_start = token.text == "("
            && prev.is_some_and(type_prefix)
            && next.is_some_and(|next| next.text == ")");
        let continues_type = match token.text {
            "<" if prev.is_some_and(Token::word)
                && next.is_some_and(|next| {
                    type_word(next) || matches!(next.text, "&" | "[" | "(")
                }) =>
            {
                candidates.push((index, square_depth));
                true
            }
            ">" if candidates
                .last()
                .is_some_and(|&(_, depth)| depth == square_depth)
                && prev.is_some_and(|prev| {
                    matches!(prev.kind, Kind::Word | Kind::AngleClose)
                        || matches!(prev.text, ")" | "]" | ",")
                })
                && next.is_none_or(after_type_angle) =>
            {
                let (open, _) = candidates.pop().unwrap();
                tokens[open].kind = Kind::AngleOpen;
                tokens[index].kind = Kind::AngleClose;
                true
            }
            "[" => {
                square_depth += 1;
                prev.is_some_and(type_prefix)
            }
            "]" => {
                square_depth = square_depth.saturating_sub(1);
                in_array
            }
            ";" => in_array,
            ":" => {
                !candidates.is_empty()
                    && prev.is_some_and(type_word)
                    && next.is_some_and(|token| matches!(token.text, "Integer" | "UnsignedInteger"))
            }
            "(" => unit_start,
            ")" => unit,
            "." | "," | "&" => true,
            _ if token.kind == Kind::Integer => {
                in_array && prev.is_some_and(|prev| prev.text == ";")
            }
            _ => {
                (type_word(token) || token.text == "mutable")
                    && prev.is_none_or(|prev| prev.kind != Kind::Word || prev.text == "mutable")
            }
        };
        if !continues_type {
            candidates.clear();
        }
        unit = unit_start;
        previous = Some(index);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Delimiter {
    Brace,
    Parenthesis,
    Bracket,
    Angle,
}

fn opening(token: Token<'_>) -> Option<Delimiter> {
    match token.text {
        "{" => Some(Delimiter::Brace),
        "(" => Some(Delimiter::Parenthesis),
        "[" => Some(Delimiter::Bracket),
        _ if token.kind == Kind::AngleOpen => Some(Delimiter::Angle),
        _ => None,
    }
}

fn closing(token: Token<'_>) -> Option<Delimiter> {
    match token.text {
        "}" => Some(Delimiter::Brace),
        ")" => Some(Delimiter::Parenthesis),
        "]" => Some(Delimiter::Bracket),
        _ if token.kind == Kind::AngleClose => Some(Delimiter::Angle),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HeaderKind {
    Function,
    While,
    Branch,
}

impl HeaderKind {
    fn clause(self, text: &str) -> bool {
        match self {
            Self::Function => matches!(
                text,
                "borrows"
                    | "imports"
                    | "effects"
                    | "requires"
                    | "ensures"
                    | "terminates"
                    | "deterministic_bytes"
                    | "decreases"
            ),
            Self::While => matches!(text, "invariant" | "decreases"),
            Self::Branch => false,
        }
    }
}

#[derive(Clone, Copy)]
struct Header {
    kind: HeaderKind,
    depth: usize,
    indent: usize,
}

#[derive(Clone, Copy)]
struct CodeLine<'a> {
    first: &'a str,
    indent: usize,
    continued_else: bool,
    clause_indent: Option<usize>,
}

impl CodeLine<'_> {
    fn else_indent(self, base: usize) -> usize {
        if matches!(self.first, "let" | "const" | "return") || self.continued_else {
            base + 1
        } else if self.first == "}" {
            base.max(self.indent)
        } else {
            base
        }
    }
}

fn continuation(token: Token<'_>) -> bool {
    matches!(token.kind, Kind::Punctuation | Kind::Word)
        && matches!(
            token.text,
            "and"
                | "or"
                | "modulo"
                | "+"
                | "*"
                | "/"
                | "=="
                | "!="
                | "<="
                | ">="
                | "<"
                | ">"
                | "->"
                | "=>"
                | "."
                | ".."
        )
}

fn line_indent(
    line: &[Token<'_>],
    stack: &[(Delimiter, usize)],
    clause: bool,
    clause_indent: Option<usize>,
    continued_else: Option<CodeLine<'_>>,
) -> usize {
    let mut align = None;
    // Several same-line closers may have different openers. Align their line
    // with the outermost opener closed on that line.
    for (index, (&token, &(delimiter, indent))) in line.iter().zip(stack.iter().rev()).enumerate() {
        if (index != 0 && token.newlines > 0) || closing(token) != Some(delimiter) {
            break;
        }
        align = Some(indent);
    }
    if let Some(indent) = align {
        return indent;
    }
    let base = stack.last().map_or(0, |&(_, indent)| indent + 1);
    if let Some(line) = continued_else {
        return line.else_indent(base);
    }
    if continuation(line[0]) {
        return base.max(clause_indent.unwrap_or(0)) + 1;
    }
    base + usize::from(clause)
}

fn space_between(previous: Token<'_>, next: Token<'_>) -> bool {
    if previous.comment() || next.comment() {
        return true;
    }
    // Keep distinct punctuation tokens distinct when removing whitespace.
    if matches!(
        (previous.text, next.text.as_bytes()[0]),
        ("-" | "=", b'>') | ("=" | "<" | ">", b'=') | (".", b'.') | ("/", b'/' | b'*')
    ) {
        return true;
    }
    if matches!(next.text, ")" | "]" | "," | ";" | ":" | "." | "..")
        || next.kind == Kind::AngleClose
        || matches!(previous.text, "(" | "[" | "." | ".." | "&")
        || previous.kind == Kind::AngleOpen
        || next.kind == Kind::AngleOpen
        || (previous.text == "{" && next.text == "}")
    {
        return false;
    }
    if previous.kind == Kind::UnaryMinus {
        return next.text == "-";
    }
    if matches!(next.text, "(" | "[") {
        return !(previous.word()
            || matches!(previous.text, ")" | "]")
            || previous.kind == Kind::AngleClose
            || (next.text == "[" && previous.text.starts_with('"')));
    }
    true
}

fn render(tokens: &[Token<'_>], capacity: usize) -> String {
    let mut output = String::with_capacity(capacity);
    let mut stack = Vec::new();
    let mut headers = Vec::<Header>::new();
    let mut indent = 0;
    let mut previous_code = None::<Token<'_>>;
    let mut previous_line = None::<CodeLine<'_>>;
    let mut starts_code_line = true;
    for (index, &token) in tokens.iter().enumerate() {
        let follows_close = previous_code.is_some_and(|previous| previous.text == "}");
        let clause = headers
            .last()
            .is_some_and(|header| header.depth == stack.len() && header.kind.clause(token.text));
        let clause_indent = previous_line.and_then(|line| line.clause_indent);
        if index == 0 || token.newlines > 0 {
            if index > 0 {
                output.push_str(if token.newlines == 1 { "\n" } else { "\n\n" });
            }
            let continued_else = previous_line.filter(|_| token.text == "else" && follows_close);
            indent = line_indent(
                &tokens[index..],
                &stack,
                clause,
                clause_indent,
                continued_else,
            );
            for _ in 0..indent {
                output.push_str("    ");
            }
            starts_code_line = true;
        } else if space_between(tokens[index - 1], token) {
            output.push(' ');
        }

        let text = if token.kind == Kind::LineComment {
            token.text.trim_end_matches([' ', '\t', '\r'])
        } else {
            token.text
        };
        output.push_str(text);
        if token.comment() {
            continue;
        }

        if starts_code_line {
            let base = stack.last().map_or(0, |&(_, indent)| indent + 1);
            previous_line = Some(CodeLine {
                first: token.text,
                indent,
                continued_else: token.text == "else" && follows_close && indent > base,
                clause_indent: if clause {
                    Some(indent)
                } else {
                    clause_indent.filter(|_| continuation(token))
                },
            });
            starts_code_line = false;
        }

        let header_kind = match token.text {
            "function" => Some(HeaderKind::Function),
            "while" => Some(HeaderKind::While),
            "match" | "else" => Some(HeaderKind::Branch),
            "if" if !previous_code.is_some_and(|previous| previous.text == "else") => {
                Some(HeaderKind::Branch)
            }
            _ => None,
        };
        if let Some(kind) = header_kind {
            if kind != HeaderKind::Branch {
                while headers
                    .last()
                    .is_some_and(|header| header.depth == stack.len())
                {
                    headers.pop();
                }
            }
            headers.push(Header {
                kind,
                depth: stack.len(),
                indent,
            });
        }

        if let Some(delimiter) = opening(token) {
            let mut opener_indent = indent;
            // A header can contain nested expressions, an effect set, or a
            // record literal before the brace that starts its own body.
            if delimiter == Delimiter::Brace
                && let Some(active) = headers.last().filter(|header| header.depth == stack.len())
                && !previous_code.is_some_and(|previous| previous.text == "effects")
            {
                let mut next = tokens[index + 1..].iter().filter(|token| !token.comment());
                let record = next.next().is_some_and(|token| token.kind == Kind::Word)
                    && next.next().is_some_and(|token| token.text == ":");
                if !record {
                    opener_indent = active.indent;
                    headers.pop();
                }
            }
            stack.push((delimiter, opener_indent));
        } else if let Some(delimiter) = closing(token)
            && stack.last().is_some_and(|&(open, _)| open == delimiter)
        {
            stack.pop();
            while headers
                .last()
                .is_some_and(|header| header.depth > stack.len())
            {
                headers.pop();
            }
        }
        previous_code = Some(token);
    }
    if !output.is_empty() {
        output.push('\n');
    }
    output
}
