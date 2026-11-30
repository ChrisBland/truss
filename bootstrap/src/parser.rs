// Copyright Bret Taylor

use std::{ops::Range, sync::Arc};

use crate::diagnostic::{LoopLocations, SourceSpan, SourceText};
use crate::syntax::*;

#[cfg(test)]
const MAX_NESTING: usize = 96;

mod machine;

#[cfg(test)]
pub fn parse_source(text: &str) -> Result<Source, String> {
    Parser::new(text)?.source()
}

pub fn parse_source_file(path: String, text: Arc<str>) -> Result<Source, String> {
    let mut parser = Parser::new(&text)?;
    parser.source = Some(Arc::new(SourceText { path, text }));
    parser.source()
}

pub(crate) struct FunctionPosition {
    pub implementation: Option<(String, String)>,
    pub name: String,
    pub line: usize,
    pub column: usize,
    pub name_byte: usize,
}

pub(crate) fn function_positions(text: &str) -> Result<Vec<FunctionPosition>, String> {
    let mut positions = Vec::new();
    Parser::new(text)?.source_with_locations(
        &mut |implementation, function, position, name_byte| {
            positions.push(FunctionPosition {
                implementation: implementation
                    .map(|(name, contract)| (name.to_owned(), contract.to_owned())),
                name: function.name.clone(),
                line: position.line,
                column: position.column,
                name_byte,
            });
        },
    )?;
    Ok(positions)
}

pub fn parse_package(text: &str) -> Result<Package, String> {
    Parser::new(text)?.package()
}

#[derive(Clone, Copy)]
pub(crate) enum SourceTokenKind {
    Word,
    Integer,
    Literal,
    Punctuation,
    LineComment,
    BlockComment,
}

pub(crate) struct SourceToken {
    pub kind: SourceTokenKind,
    pub bytes: Range<usize>,
}

pub(crate) fn source_tokens(text: &str) -> Result<Vec<SourceToken>, String> {
    let mut lexer = Lexer::new(text);
    let mut tokens = Vec::new();
    loop {
        while let Some(comment) = lexer.trivia()? {
            tokens.push(comment);
        }
        let token = lexer.code_token()?;
        let kind = match token.kind {
            Kind::Word(_) => SourceTokenKind::Word,
            Kind::Number(_) if text.as_bytes()[token.bytes.start] != b'\'' => {
                SourceTokenKind::Integer
            }
            Kind::Number(_) | Kind::String(_) => SourceTokenKind::Literal,
            Kind::Punctuation(_) => SourceTokenKind::Punctuation,
            Kind::End => return Ok(tokens),
        };
        tokens.push(SourceToken {
            kind,
            bytes: token.bytes,
        });
    }
}

#[derive(Debug)]
enum Kind {
    Word(String),
    Number(u64),
    String(String),
    Punctuation(&'static str),
    End,
}

struct Token {
    kind: Kind,
    position: Position,
    bytes: Range<usize>,
}

#[derive(Clone, Copy)]
struct Position {
    line: usize,
    column: usize,
}

impl Position {
    fn error(self, message: &str) -> String {
        format!("{}:{}: {message}", self.line, self.column)
    }
}

struct Lexer<'a> {
    remaining: &'a str,
    position: Position,
    offset: usize,
}

impl<'a> Lexer<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            remaining: text,
            position: Position { line: 1, column: 1 },
            offset: 0,
        }
    }

    fn peek(&self) -> Option<char> {
        self.remaining.chars().next()
    }

    fn advance(&mut self) -> Option<char> {
        let character = self.peek()?;
        let width = character.len_utf8();
        self.remaining = &self.remaining[width..];
        self.offset += width;
        if character == '\n' {
            self.position.line += 1;
            self.position.column = 1;
        } else {
            self.position.column += 1;
        }
        Some(character)
    }

    fn take_while(&mut self, predicate: impl Fn(char) -> bool) -> &'a str {
        let start = self.remaining;
        while self.peek().is_some_and(&predicate) {
            self.advance();
        }
        &start[..start.len() - self.remaining.len()]
    }

    fn trivia(&mut self) -> Result<Option<SourceToken>, String> {
        self.take_while(char::is_whitespace);
        let offset = self.offset;
        let kind = if self.remaining.starts_with("//") {
            self.take_while(|character| character != '\n');
            SourceTokenKind::LineComment
        } else if self.remaining.starts_with("/*") {
            let start = self.position;
            self.advance();
            self.advance();
            let mut depth = 1;
            while depth > 0 {
                if self.remaining.starts_with("*/") {
                    self.advance();
                    self.advance();
                    depth -= 1;
                } else if self.remaining.starts_with("/*") {
                    self.advance();
                    self.advance();
                    depth += 1;
                } else if self.advance().is_none() {
                    return Err(start.error("unterminated block comment"));
                }
            }
            SourceTokenKind::BlockComment
        } else {
            return Ok(None);
        };
        Ok(Some(SourceToken {
            kind,
            bytes: offset..self.offset,
        }))
    }

    fn string(&mut self, start: Position) -> Result<String, String> {
        self.advance();
        let mut value = String::new();
        loop {
            match self.advance() {
                Some('"') => return Ok(value),
                Some('\\') => value.push(self.escape(start)?),
                Some(character) if !character.is_control() => value.push(character),
                Some(_) | None => return Err(start.error("unterminated string literal")),
            }
        }
    }

    fn escape(&mut self, start: Position) -> Result<char, String> {
        match self.advance() {
            Some(character @ ('\'' | '"' | '\\')) => Ok(character),
            Some('n') => Ok('\n'),
            Some('r') => Ok('\r'),
            Some('t') => Ok('\t'),
            Some('0') => Ok('\0'),
            Some(_) => Err(start.error("unsupported escape sequence")),
            None => Err(start.error("unterminated escape sequence")),
        }
    }

    fn character(&mut self, start: Position) -> Result<u64, String> {
        self.advance();
        let character = match self.advance() {
            Some('\\') => self.escape(start)?,
            Some(character) if !character.is_control() && character != '\'' => character,
            _ => return Err(start.error("expected a character in character literal")),
        };
        if self.advance() != Some('\'') || !character.is_ascii() {
            return Err(start.error("character literal requires exactly one ASCII character"));
        }
        Ok(u64::from(u32::from(character)))
    }

    fn token(&mut self) -> Result<Token, String> {
        while self.trivia()?.is_some() {}
        self.code_token()
    }

    fn code_token(&mut self) -> Result<Token, String> {
        let position = self.position;
        let start = self.offset;
        let kind = match self.peek() {
            None => Kind::End,
            Some(character) if character.is_ascii_alphabetic() || character == '_' => {
                Kind::Word(self.take_while(identifier_character).to_owned())
            }
            Some(character) if character.is_ascii_digit() => {
                let digits = self.take_while(|character| character.is_ascii_digit());
                if self.peek().is_some_and(identifier_character) {
                    return Err(position.error("expected a separator after the integer"));
                }
                Kind::Number(
                    digits
                        .parse()
                        .map_err(|_| position.error("integer literal exceeds UInt64"))?,
                )
            }
            Some('"') => Kind::String(self.string(position)?),
            Some('\'') => Kind::Number(self.character(position)?),
            Some(character) => {
                let punctuation = [
                    "->", "=>", "==", "!=", "<=", ">=", "..", "{", "}", "(", ")", "[", "]", "<",
                    ">", ":", ",", ";", "=", "&", ".", "+", "-", "*", "/",
                ]
                .into_iter()
                .find(|punctuation| self.remaining.starts_with(punctuation))
                .ok_or_else(|| position.error(&format!("unexpected character {character:?}")))?;
                for _ in punctuation.chars() {
                    self.advance();
                }
                Kind::Punctuation(punctuation)
            }
        };
        Ok(Token {
            kind,
            position,
            bytes: start..self.offset,
        })
    }
}

fn identifier_character(character: char) -> bool {
    character.is_ascii_alphanumeric() || character == '_'
}

fn keyword(word: &str) -> bool {
    matches!(
        word,
        "package"
            | "requires"
            | "from"
            | "version"
            | "bind"
            | "to"
            | "provider"
            | "contract"
            | "implementation"
            | "of"
            | "enum"
            | "record"
            | "opaque"
            | "owned"
            | "resource"
            | "type"
            | "representation"
            | "const"
            | "layout"
            | "function"
            | "external"
            | "imports"
            | "effects"
            | "ensures"
            | "terminates"
            | "let"
            | "mutable"
            | "while"
            | "invariant"
            | "decreases"
            | "proof"
            | "assert"
            | "return"
            | "defer"
            | "try"
            | "if"
            | "else"
            | "match"
            | "true"
            | "false"
            | "and"
            | "or"
            | "modulo"
    )
}

struct Parser {
    tokens: Vec<Token>,
    cursor: usize,
    source: Option<Arc<SourceText>>,
    #[cfg(test)]
    nesting: usize,
    #[cfg(test)]
    recursive_test_parser: bool,
}

// Track the constructed tree height while preserving the same expression and
// block interfaces for the iterative parser and its test-only grammar oracle.
struct Parsed<T> {
    value: T,
    depth: usize,
}

impl Parsed<Expr> {
    fn leaf(value: Expr) -> Self {
        Self { value, depth: 1 }
    }

    #[cfg(test)]
    fn parent(value: Expr, child_depth: usize, position: Position) -> Result<Self, String> {
        if child_depth >= MAX_NESTING {
            return Err(position.error(&format!("expression nesting exceeds {MAX_NESTING} levels")));
        }
        Ok(Self {
            value,
            depth: child_depth + 1,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FunctionContext {
    Contract,
    Implementation,
    Private,
    Client,
    External,
}

enum ArrayCount {
    Literal(usize),
    Named(String),
}

impl Parser {
    fn new(text: &str) -> Result<Self, String> {
        let mut lexer = Lexer::new(text);
        let mut tokens = Vec::new();
        loop {
            let token = lexer.token()?;
            let end = matches!(token.kind, Kind::End);
            tokens.push(token);
            if end {
                return Ok(Self {
                    tokens,
                    cursor: 0,
                    source: None,
                    #[cfg(test)]
                    nesting: 0,
                    #[cfg(test)]
                    recursive_test_parser: false,
                });
            }
        }
    }

    #[cfg(test)]
    fn nested<T>(
        &mut self,
        parse: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String> {
        if self.nesting >= MAX_NESTING {
            return Err(self
                .current()
                .position
                .error(&format!("source nesting exceeds {MAX_NESTING} levels")));
        }
        self.nesting += 1;
        let result = parse(self);
        self.nesting -= 1;
        result
    }

    fn current(&self) -> &Token {
        &self.tokens[self.cursor]
    }

    fn end(&self) -> bool {
        matches!(self.current().kind, Kind::End)
    }

    fn advance(&mut self) -> &Token {
        let cursor = self.cursor;
        if !self.end() {
            self.cursor += 1;
        }
        &self.tokens[cursor]
    }

    fn at(&self, spelling: &str) -> bool {
        match &self.current().kind {
            Kind::Word(word) => word == spelling,
            Kind::Punctuation(punctuation) => *punctuation == spelling,
            _ => false,
        }
    }

    fn take(&mut self, spelling: &str) -> bool {
        if self.at(spelling) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn take_at(&mut self, spelling: &str) -> Option<usize> {
        self.at(spelling).then(|| self.advance().bytes.start)
    }

    fn clause_span(&self, start: usize) -> Range<usize> {
        // The preceding token ends before any trailing comment or whitespace.
        start..self.tokens[self.cursor - 1].bytes.end
    }

    fn source_span(&self, start: usize) -> Option<SourceSpan> {
        self.source
            .as_ref()
            .map(|source| SourceSpan::new(source.clone(), self.clause_span(start)))
    }

    fn postcondition_locations(
        &self,
        keyword: usize,
    ) -> Option<Arc<crate::diagnostic::PostconditionLocations>> {
        let source = self.source.as_ref()?;
        let mut conjuncts = Vec::new();
        let mut first = keyword + 1;
        let mut nesting = 0;
        for (index, token) in self.tokens[..self.cursor].iter().enumerate().skip(first) {
            match &token.kind {
                Kind::Punctuation("(" | "[" | "{") => nesting += 1,
                Kind::Punctuation(")" | "]" | "}") => nesting -= 1,
                Kind::Word(word) if nesting == 0 && word == "or" => {
                    conjuncts.clear();
                    break;
                }
                Kind::Word(word) if nesting == 0 && word == "and" => {
                    conjuncts.push(SourceSpan::new(
                        source.clone(),
                        self.tokens[first].bytes.start..self.tokens[index - 1].bytes.end,
                    ));
                    first = index + 1;
                }
                _ => {}
            }
        }
        if !conjuncts.is_empty() {
            conjuncts.push(self.source_span(self.tokens[first].bytes.start)?);
        }
        Some(Arc::new(crate::diagnostic::PostconditionLocations {
            clause: self.source_span(self.tokens[keyword].bytes.start)?,
            conjuncts,
        }))
    }

    fn expect(&mut self, spelling: &str) -> Result<(), String> {
        if self.take(spelling) {
            Ok(())
        } else {
            Err(self.expected(&format!("`{spelling}`")))
        }
    }

    fn expected(&self, what: &str) -> String {
        let token = self.current();
        let found = match &token.kind {
            Kind::Word(word) => format!("`{word}`"),
            Kind::Number(number) => format!("`{number}`"),
            Kind::String(_) => "a string".to_owned(),
            Kind::Punctuation(punctuation) => format!("`{punctuation}`"),
            Kind::End => "end of input".to_owned(),
        };
        token
            .position
            .error(&format!("expected {what}, found {found}"))
    }

    fn identifier(&mut self) -> Result<String, String> {
        match &self.current().kind {
            Kind::Word(word) if word != "_" && !keyword(word) => {
                let name = word.clone();
                self.advance();
                Ok(name)
            }
            _ => Err(self.expected("an identifier")),
        }
    }

    fn string(&mut self) -> Result<String, String> {
        match &self.current().kind {
            Kind::String(value) => {
                let value = value.clone();
                self.advance();
                Ok(value)
            }
            _ => Err(self.expected("a quoted string")),
        }
    }

    fn number(&mut self) -> Result<u64, String> {
        match self.current().kind {
            Kind::Number(number) => {
                self.advance();
                Ok(number)
            }
            _ => Err(self.expected("an integer")),
        }
    }

    fn package(&mut self) -> Result<Package, String> {
        self.expect("package")?;
        let name = self.string()?;
        self.expect("{")?;
        let mut requirements = Vec::new();
        let mut bindings = Vec::new();
        let mut sources: Vec<PackageSource> = Vec::new();
        let mut variants: Vec<PackageVariant> = Vec::new();
        while !self.take("}") {
            if self.take("requires") {
                let contract = self.identifier()?;
                self.expect("from")?;
                requirements.push(self.dependency(contract)?);
            } else if self.take("bind") {
                let contract = self.identifier()?;
                self.expect("to")?;
                self.expect("provider")?;
                bindings.push(self.dependency(contract)?);
            } else if self.take("source") {
                let package = self.string()?;
                if sources.iter().any(|source| source.package == package) {
                    return Err(format!("duplicate source for {package}"));
                }
                self.expect("git")?;
                let git = self.string()?;
                self.expect("subdir")?;
                let subdir = self.string()?;
                sources.push(PackageSource {
                    package,
                    git,
                    subdir,
                });
            } else if self.take("variant") {
                let target = self.string()?;
                if crate::target::Target::parse(target.as_ref()).is_none() {
                    return Err(format!("unsupported package variant target {target:?}"));
                }
                if variants.iter().any(|variant| variant.target == target) {
                    return Err(format!("duplicate package variant for {target}"));
                }
                self.expect("path")?;
                let path = self.string()?;
                if !crate::package::valid_component(&path, false)
                    || matches!(path.as_str(), "build" | "packages")
                {
                    return Err(format!("invalid private package variant path {path:?}"));
                }
                variants.push(PackageVariant { target, path });
            } else {
                return Err(self.expected("`requires`, `bind`, `source`, `variant`, or `}`"));
            }
            self.take(";");
        }
        if !self.end() {
            return Err(self.expected("end of input"));
        }
        if !variants.is_empty()
            && (!requirements.is_empty() || !bindings.is_empty() || !sources.is_empty())
        {
            return Err("a package variant selector can contain only variant declarations".into());
        }
        Ok(Package {
            name,
            requirements,
            bindings,
            sources,
            variants,
        })
    }

    fn dependency(&mut self, contract: String) -> Result<Dependency, String> {
        if self.take("path") {
            return Ok(Dependency {
                contract,
                package: String::new(),
                version: String::new(),
                path: Some(self.string()?),
            });
        }
        let package = self.string()?;
        self.expect("version")?;
        let version = self.string()?;
        Ok(Dependency {
            contract,
            package,
            version,
            path: None,
        })
    }

    fn source(&mut self) -> Result<Source, String> {
        self.source_with_locations(&mut |_, _, _, _| {})
    }

    fn source_with_locations(
        &mut self,
        record: &mut impl FnMut(Option<(&str, &str)>, &Function, Position, usize),
    ) -> Result<Source, String> {
        let mut source = Source::default();
        while !self.end() {
            let position = self.current().position;
            if self.take("contract") {
                source.contracts.push(self.contract()?);
            } else if self.take("implementation") {
                source.implementations.push(self.implementation(record)?);
            } else if self.take("function") {
                let name_byte = self.current().bytes.start;
                let function = self.function(FunctionContext::Client)?;
                record(None, &function, position, name_byte);
                source.functions.push(function);
            } else if self.take("external") {
                source.externals.push(self.external()?);
            } else if self.take("record") {
                source.records.push(self.record()?);
            } else if self.take("enum") {
                let name = self.identifier()?;
                self.expect("{")?;
                let variants = self.comma_list("}", Self::variant)?;
                source.tagged_enums.push(TaggedEnum { name, variants });
            } else if self.take("const") {
                source.constants.push(self.constant()?);
            } else {
                return Err(
                    self.expected("a contract, implementation, function, external function, record, enum, or const")
                );
            }
        }
        Ok(source)
    }

    fn constant(&mut self) -> Result<Constant, String> {
        let name = self.identifier()?;
        self.expect(":")?;
        let ty = self.ty()?;
        self.expect("=")?;
        let value = self.expression(0)?.value;
        self.take(";");
        Ok(Constant { name, ty, value })
    }

    fn record(&mut self) -> Result<Record, String> {
        let name = self.identifier()?;
        let (type_parameters, _) = self.type_parameters(false)?;
        self.expect("{")?;
        let fields = self.comma_list("}", Self::parameter)?;
        Ok(Record {
            name,
            type_parameters,
            fields,
        })
    }

    fn variant(&mut self) -> Result<Variant, String> {
        let name = self.identifier()?;
        let payload = if self.take("(") {
            self.comma_list(")", Self::ty)?
        } else {
            Vec::new()
        };
        Ok(Variant { name, payload })
    }

    fn contract(&mut self) -> Result<Contract, String> {
        let name = self.identifier()?;
        self.expect("{")?;
        let mut enums = Vec::new();
        let mut opaque_types = Vec::new();
        let mut functions = Vec::new();
        let mut buffer_model = None;
        let mut predicates = Vec::new();
        let mut model_functions = Vec::new();
        let mut lemmas = Vec::new();
        while !self.take("}") {
            if self.take("opaque") {
                let resource = self.take("resource");
                if !resource {
                    self.expect("owned")?;
                }
                self.expect("type")?;
                opaque_types.push(crate::syntax::OpaqueType {
                    name: self.identifier()?,
                    resource,
                });
                self.take(";");
            } else if self.take("enum") {
                let enum_name = self.identifier()?;
                self.expect("{")?;
                let variants = self.comma_list("}", Self::identifier)?;
                enums.push(Enumeration {
                    name: enum_name,
                    variants,
                });
            } else if self.take("function") {
                functions.push(self.function(FunctionContext::Contract)?);
            } else if self.take("model") {
                let predicate = self.take("predicate");
                if predicate || self.take("function") {
                    let name = self.identifier()?;
                    self.expect("(")?;
                    let params = self.comma_list(")", Self::parameter)?;
                    let ranked = if predicate {
                        None
                    } else {
                        self.expect("->")?;
                        let result = if self.take("Integer") {
                            None
                        } else {
                            Some(self.ty()?)
                        };
                        let mut requires = Vec::new();
                        while self.take("requires") {
                            requires.push(self.expression(0)?.value);
                        }
                        if self.take("decreases") {
                            Some(crate::syntax::RankedModelSignature {
                                result,
                                requires,
                                decreases: self.expression(0)?.value,
                            })
                        } else if result.is_some() || !requires.is_empty() {
                            return Err("a model function with a declared domain or word result needs decreases".into());
                        } else {
                            None
                        }
                    };
                    self.expect("{")?;
                    let body = self.expression(0)?.value;
                    self.expect("}")?;
                    let declaration = ModelExpression {
                        name,
                        params,
                        body,
                        ranked,
                    };
                    if predicate {
                        predicates.push(declaration);
                    } else {
                        model_functions.push(declaration);
                    }
                } else if self.take("lemma") {
                    lemmas.push(self.model_lemma()?);
                } else {
                    if buffer_model.is_some() {
                        return Err("duplicate buffer model declaration".into());
                    }
                    buffer_model = Some(self.buffer_model()?);
                }
            } else {
                return Err(self.expected("`opaque`, `enum`, `function`, `model`, or `}`"));
            }
        }
        Ok(Contract {
            name,
            opaque_types,
            enums,
            functions,
            buffer_model,
            predicates,
            model_functions,
            lemmas,
        })
    }

    fn model_lemma(&mut self) -> Result<ModelLemma, String> {
        let name = self.identifier()?;
        self.expect("(")?;
        let params = self.comma_list(")", Self::parameter)?;
        self.expect("{")?;
        let mut requires = Vec::new();
        while self.take("requires") {
            requires.push(self.expression(0)?.value);
        }
        self.expect("ensures")?;
        let ensures = self.expression(0)?.value;
        if self.take("decreases") {
            let decreases = self.expression(0)?.value;
            self.expect("proof")?;
            let body = self.block()?.value;
            self.take(";");
            self.expect("}")?;
            return Ok(ModelLemma {
                name,
                params,
                requires,
                ensures,
                proof: ModelLemmaProof::Ranked { decreases, body },
            });
        }
        self.expect("proof")?;
        self.expect("{")?;
        let proof = if self.take("abstract") {
            self.expect("}")?;
            ModelLemmaProof::Provider
        } else {
            ModelLemmaProof::Assertions(self.lemma_assertions()?)
        };
        self.take(";");
        self.expect("}")?;
        Ok(ModelLemma {
            name,
            params,
            requires,
            ensures,
            proof,
        })
    }

    fn lemma_assertions(&mut self) -> Result<Vec<Expr>, String> {
        self.expect("assert")?;
        let mut assertions = Vec::new();
        loop {
            assertions.push(self.expression(0)?.value);
            self.take(";");
            if !self.take("assert") {
                break;
            }
        }
        self.expect("}")?;
        Ok(assertions)
    }

    fn buffer_model(&mut self) -> Result<crate::syntax::BufferModel, String> {
        self.expect("buffer")?;
        self.expect("(")?;
        let limit = self.number()?;
        if !(1..=16).contains(&limit) {
            return Err("buffer model limit must be between 1 and 16".into());
        }
        let mut operations = [const { String::new() }; 5];
        for operation in &mut operations {
            self.expect(",")?;
            *operation = self.identifier()?;
        }
        self.expect(")")?;
        self.take(";");
        for (index, name) in operations.iter().enumerate() {
            if operations[..index].contains(name) {
                return Err("buffer model operations must be distinct".into());
            }
        }
        Ok(crate::syntax::BufferModel {
            limit: limit as u8,
            operations,
        })
    }

    fn implementation(
        &mut self,
        record: &mut impl FnMut(Option<(&str, &str)>, &Function, Position, usize),
    ) -> Result<Implementation, String> {
        let name = self.identifier()?;
        self.expect("of")?;
        let contract = self.identifier()?;
        self.expect("{")?;
        let mut functions = Vec::new();
        let mut private_functions = Vec::new();
        let mut externals = Vec::new();
        let mut representations = Vec::new();
        let mut refinements = Vec::new();
        let mut lemma_refinements = Vec::new();
        let mut private_records = Vec::new();
        let mut constants = Vec::new();
        while !self.at("}") {
            let position = self.current().position;
            if self.take("representation") {
                representations.push(self.record()?);
            } else if self.take("model") {
                let lemma = self.take("lemma");
                if !lemma {
                    self.expect("predicate")?;
                }
                let name = self.identifier()?;
                self.expect("(")?;
                let params = self.comma_list(")", Self::parameter)?;
                self.expect("{")?;
                if lemma {
                    let assertions = self.lemma_assertions()?;
                    lemma_refinements.push(LemmaRefinement {
                        name,
                        params,
                        assertions,
                    });
                    continue;
                }
                let body = self.expression(0)?.value;
                self.expect("}")?;
                refinements.push(ModelExpression {
                    name,
                    params,
                    body,
                    ranked: None,
                });
            } else if self.take("function") {
                let name_byte = self.current().bytes.start;
                let function = self.function(FunctionContext::Implementation)?;
                record(Some((&name, &contract)), &function, position, name_byte);
                functions.push(function);
            } else if self.take("private") {
                if self.take("record") {
                    private_records.push(self.record()?);
                } else {
                    self.expect("function")?;
                    let name_byte = self.current().bytes.start;
                    let function = self.function(FunctionContext::Private)?;
                    record(Some((&name, &contract)), &function, position, name_byte);
                    private_functions.push(function);
                }
            } else if self.take("external") {
                externals.push(self.external()?);
            } else if self.take("layout") {
                self.expect("const")?;
                constants.push(self.constant()?);
            } else if self.take("const") {
                constants.push(self.constant()?);
            } else {
                return Err(
                    self.expected("`representation`, `const`, `layout const`, `function`, `private`, `external function`, or `}`")
                );
            }
        }
        self.expect("}")?;
        Ok(Implementation {
            name,
            contract,
            representations,
            refinements,
            lemma_refinements,
            private_records,
            constants,
            functions,
            private_functions,
            externals,
        })
    }

    fn external(&mut self) -> Result<External, String> {
        self.expect("function")?;
        let declaration = self.function(FunctionContext::External)?;
        self.expect("=")?;
        let symbol = self.string()?;
        self.take(";");
        Ok(External {
            declaration,
            symbol,
        })
    }

    fn function(&mut self, context: FunctionContext) -> Result<Function, String> {
        let name = self.identifier()?;
        let (type_parameters, type_parameter_domains) = self.type_parameters(true)?;
        if !type_parameters.is_empty()
            && (context == FunctionContext::External
                || name == "main" && context == FunctionContext::Client)
        {
            return Err(self
                .current()
                .position
                .error("type parameters require a Truss function other than the process entry"));
        }
        self.expect("(")?;
        let params = self.comma_list(")", Self::parameter)?;
        self.expect("->")?;
        let result = self.ty()?;
        let borrowed_result = if self.take("borrows") {
            Some(self.identifier()?)
        } else {
            None
        };
        let mut imports = Vec::new();
        let mut effects = None;
        let mut requires = Vec::new();
        let mut requirement_spans = Vec::new();
        let mut ensures = None;
        let mut ensures_locations = None;
        let mut terminates = false;
        let mut deterministic_bytes = false;
        loop {
            let clause_position = self.current().position;
            if context == FunctionContext::External
                && ["imports", "requires", "ensures", "terminates"]
                    .iter()
                    .any(|clause| self.at(clause))
            {
                return Err(clause_position.error("external functions may only declare effects"));
            }
            if self.take("imports") {
                if context == FunctionContext::Contract {
                    return Err(clause_position
                        .error("contract functions cannot declare implementation imports"));
                }
                if !imports.is_empty() {
                    return Err(clause_position.error("duplicate `imports` clause"));
                }
                loop {
                    let alias = self.identifier()?;
                    self.expect("=")?;
                    imports.push((alias, self.identifier()?));
                    if !self.take(",") {
                        break;
                    }
                }
            } else if self.take("effects") {
                if context == FunctionContext::Implementation {
                    return Err(clause_position.error(
                        "provider functions inherit the contract's effects in the bootstrap",
                    ));
                }
                if effects.is_some() {
                    return Err(clause_position.error("duplicate `effects` clause"));
                }
                self.expect("{")?;
                effects = Some(self.comma_list("}", Self::effect)?);
            } else if let Some(start) = self.take_at("requires") {
                if context == FunctionContext::Implementation {
                    return Err(clause_position
                        .error("provider functions inherit `requires` from the contract"));
                }
                requires.push(self.expression(0)?.value);
                requirement_spans.extend(self.source_span(start));
            } else if self.take("ensures") {
                if context == FunctionContext::Implementation {
                    return Err(clause_position
                        .error("provider functions inherit `ensures` from the contract"));
                }
                if ensures.is_some() {
                    return Err(clause_position.error("duplicate `ensures` clause"));
                }
                let keyword = self.cursor - 1;
                ensures = Some(self.expression(0)?.value);
                ensures_locations = self.postcondition_locations(keyword);
            } else if self.take("terminates") {
                if context == FunctionContext::Implementation {
                    return Err(clause_position
                        .error("provider functions inherit `terminates` from the contract"));
                }
                if terminates {
                    return Err(clause_position.error("duplicate `terminates` clause"));
                }
                terminates = true;
            } else if self.take("deterministic_bytes") {
                if context != FunctionContext::Contract || deterministic_bytes {
                    return Err(clause_position
                        .error("declare `deterministic_bytes` once on the public contract"));
                }
                deterministic_bytes = true;
            } else {
                break;
            }
        }
        let body = if matches!(
            context,
            FunctionContext::Contract | FunctionContext::External
        ) {
            None
        } else {
            Some(self.block()?.value)
        };
        Ok(Function {
            name,
            type_parameters,
            type_parameter_domains,
            params,
            result,
            borrowed_result,
            imports,
            effects: effects.unwrap_or_default(),
            requires,
            requirement_spans: (!requirement_spans.is_empty()).then(|| requirement_spans.into()),
            ensures_locations,
            body_end: body
                .as_ref()
                .and_then(|_| self.source_span(self.tokens[self.cursor - 1].bytes.start))
                .map(Arc::new),
            ensures,
            terminates,
            deterministic_bytes,
            body,
        })
    }

    fn type_parameters(
        &mut self,
        allow_domains: bool,
    ) -> Result<(Vec<String>, Vec<Option<GenericDomain>>), String> {
        if !self.take("<") {
            return Ok((Vec::new(), Vec::new()));
        }
        let (parameters, domains): (Vec<_>, Vec<_>) = self
            .comma_list(">", |parser| {
                let name = parser.identifier()?;
                let domain = if allow_domains && parser.take(":") {
                    let position = parser.current().position;
                    Some(match parser.identifier()?.as_str() {
                        "Integer" => GenericDomain::Integer,
                        "UnsignedInteger" => GenericDomain::UnsignedInteger,
                        "Equatable" => GenericDomain::Equatable,
                        _ => {
                            return Err(
                                position.error("expected Integer, UnsignedInteger or Equatable")
                            );
                        }
                    })
                } else {
                    None
                };
                Ok((name, domain))
            })?
            .into_iter()
            .unzip();
        if parameters.is_empty()
            || parameters.len() > 8
            || parameters.iter().enumerate().any(|(index, parameter)| {
                parameters[..index].contains(parameter)
                    || matches!(
                        parameter.as_str(),
                        "UInt8"
                            | "UInt16"
                            | "UInt32"
                            | "UInt64"
                            | "UnsignedWord"
                            | "Natural"
                            | "Bool"
                            | "ByteRegion"
                            | "Slice"
                            | "Option"
                            | "Result"
                    )
            })
        {
            return Err(self
                .current()
                .position
                .error("a generic declaration needs one to eight distinct type parameters"));
        }
        Ok((parameters, domains))
    }

    fn parameter(&mut self) -> Result<Parameter, String> {
        let name = self.identifier()?;
        self.expect(":")?;
        Ok(Parameter {
            name,
            ty: self.ty()?,
        })
    }

    fn effect(&mut self) -> Result<Effect, String> {
        if self.take("read_stdin") {
            return Ok(Effect::ReadStdin);
        }
        if self.take("write_stdout") {
            return Ok(Effect::WriteStdout);
        }
        if self.take("preserves_stdout") {
            return Ok(Effect::PreservesStdout);
        }
        if self.take("write_stderr") {
            return Ok(Effect::WriteStderr);
        }
        if self.take("host_io") {
            return Ok(Effect::HostIo);
        }
        let write = if self.take("read") {
            false
        } else if self.take("write") {
            true
        } else {
            return Err(self.expected("a memory access or host I/O effect"));
        };
        self.expect("(")?;
        let name = self.identifier()?;
        self.expect(")")?;
        Ok(if write {
            Effect::Write(name)
        } else {
            Effect::Read(name)
        })
    }

    fn ty(&mut self) -> Result<Type, String> {
        #[cfg(test)]
        if self.recursive_test_parser {
            return self.nested(Self::type_inner);
        }
        self.iterative_type()
    }

    #[cfg(test)]
    fn type_inner(&mut self) -> Result<Type, String> {
        if self.take("&") {
            let mutable = self.take("mutable");
            let element = Box::new(self.ty()?);
            return Ok(if mutable {
                Type::MutableRef(element)
            } else {
                Type::Ref(element)
            });
        }
        if self.take("(") {
            self.expect(")")?;
            return Ok(Type::Unit);
        }
        if self.take("[") {
            let element = self.ty()?;
            self.expect(";")?;
            let length = self.array_count()?;
            self.expect("]")?;
            return Ok(match length {
                ArrayCount::Literal(count) => Type::Array(Box::new(element), count),
                ArrayCount::Named(count) => Type::NamedArray(Box::new(element), count),
            });
        }
        let name = self.identifier()?;
        if self.take(".") {
            let base = Type::Associated(self.associated_type(name)?);
            return self.type_application(base);
        }
        let ty = match name.as_str() {
            "UInt8" => Type::UInt8,
            "UInt16" => Type::UInt16,
            "UnsignedWord" => Type::UnsignedWord,
            "Natural" => Type::Natural,
            "Bool" => Type::Bool,
            "Slice" => {
                self.expect("<")?;
                let element = self.ty()?;
                self.expect(">")?;
                Type::Slice(Box::new(element))
            }
            "Option" => {
                self.expect("<")?;
                let element = self.ty()?;
                self.expect(">")?;
                Type::Option(Box::new(element))
            }
            "Result" => {
                self.expect("<")?;
                let success = self.ty()?;
                self.expect(",")?;
                let error = self.ty()?;
                self.expect(">")?;
                Type::Result(Box::new(success), Box::new(error))
            }
            _ => return self.type_application(Type::Named(name)),
        };
        Ok(ty)
    }

    #[cfg(test)]
    fn type_application(&mut self, base: Type) -> Result<Type, String> {
        if self.take("<") {
            let args = self.comma_list(">", Self::ty)?;
            if args.is_empty() || args.len() > 8 {
                return Err(self
                    .current()
                    .position
                    .error("a type application needs one to eight type arguments"));
            }
            Ok(Type::Application(Box::new(base), args))
        } else {
            Ok(base)
        }
    }

    fn associated_type(&mut self, alias: String) -> Result<AssociatedType, String> {
        Ok(AssociatedType {
            alias,
            name: self.identifier()?,
        })
    }

    fn array_count(&mut self) -> Result<ArrayCount, String> {
        let position = self.current().position;
        match &self.current().kind {
            Kind::Number(_) => usize::try_from(self.number()?)
                .map(ArrayCount::Literal)
                .map_err(|_| position.error("array length exceeds the supported size")),
            Kind::Word(_) => self.identifier().map(ArrayCount::Named),
            _ => Err(self.expected("an integer or a constant name")),
        }
    }

    fn comma_list<T>(
        &mut self,
        close: &str,
        mut parse_item: impl FnMut(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        let mut items = Vec::new();
        while !self.take(close) {
            items.push(parse_item(self)?);
            if !self.take(",") {
                self.expect(close)?;
                break;
            }
        }
        Ok(items)
    }

    #[cfg(test)]
    fn contained_expression(&mut self, depth: &mut usize) -> Result<Expr, String> {
        let expression = self.expression(0)?;
        *depth = (*depth).max(expression.depth);
        Ok(expression.value)
    }

    fn block(&mut self) -> Result<Parsed<Block>, String> {
        #[cfg(test)]
        if self.recursive_test_parser {
            return self.block_recursive();
        }
        self.iterative_block()
    }

    #[cfg(test)]
    fn block_recursive(&mut self) -> Result<Parsed<Block>, String> {
        self.expect("{")?;
        let mut statements = Vec::new();
        let mut depth = 0;
        while !self.take("}") {
            if self.take("let") {
                let mutable = self.take("mutable");
                let name = self.identifier()?;
                let ty = if self.take(":") {
                    Some(self.ty()?)
                } else {
                    None
                };
                self.expect("=")?;
                let value = self.contained_expression(&mut depth)?;
                statements.push(if mutable {
                    Statement::LetMutable { name, ty, value }
                } else {
                    Statement::Let { name, ty, value }
                });
                self.take(";");
            } else if self.take("defer") {
                let mut path = vec![self.identifier()?];
                if self.take(".") {
                    path.push(self.identifier()?);
                }
                self.expect("(")?;
                let owner = self.identifier()?;
                self.take(",");
                self.expect(")")?;
                statements.push(Statement::Defer { path, owner });
                self.take(";");
            } else if let Some(start) = self.take_at("return") {
                let statement = if self.at(";") || self.at("}") {
                    Statement::ReturnUnit(self.source_span(start).map(Arc::new))
                } else {
                    Statement::Return(
                        self.contained_expression(&mut depth)?,
                        self.source_span(start).map(Arc::new),
                    )
                };
                statements.push(statement);
                self.take(";");
            } else if self.take("while") {
                let condition = self.contained_expression(&mut depth)?;
                let mut invariants = Vec::new();
                while self.take("invariant") {
                    invariants.push(self.contained_expression(&mut depth)?);
                }
                let decreases = if self.take("decreases") {
                    Some(self.contained_expression(&mut depth)?)
                } else {
                    None
                };
                let body = self.nested(Self::block)?;
                depth = depth.max(body.depth + 1);
                statements.push(Statement::While {
                    condition,
                    invariants,
                    decreases,
                    body: body.value,
                    locations: None,
                });
                self.take(";");
            } else if self.take("proof") {
                self.expect("{")?;
                loop {
                    let apply = self.take("apply");
                    if !apply {
                        self.expect("assert")?;
                    }
                    let expression = self.contained_expression(&mut depth)?;
                    statements.push(if apply {
                        Statement::Apply(expression)
                    } else {
                        Statement::Assert(expression)
                    });
                    self.take(";");
                    if self.at("}") {
                        break;
                    }
                }
                self.expect("}")?;
                self.take(";");
            } else {
                let position = self.current().position;
                let expression = self.contained_expression(&mut depth)?;
                if self.take("=") {
                    if !matches!(
                        expression,
                        Expr::Name(_) | Expr::Index(..) | Expr::Field(..) | Expr::Length(_)
                    ) {
                        return Err(position.error("assignment requires a local, field, or index"));
                    }
                    let value = self.contained_expression(&mut depth)?;
                    statements.push(Statement::Assign {
                        target: expression,
                        value,
                    });
                    self.take(";");
                } else if self.take(";")
                    || matches!(
                        expression,
                        Expr::If {
                            else_block: None,
                            ..
                        }
                    )
                    || (!self.at("}")
                        && self.current().position.line
                            > self.tokens[self.cursor - 1].position.line)
                {
                    statements.push(Statement::Expr(expression));
                } else {
                    self.expect("}")?;
                    return Ok(Parsed {
                        value: Block {
                            statements,
                            tail: Some(Box::new(expression)),
                        },
                        depth,
                    });
                }
            }
        }
        Ok(Parsed {
            value: Block {
                statements,
                tail: None,
            },
            depth,
        })
    }

    fn expression(&mut self, minimum_precedence: u8) -> Result<Parsed<Expr>, String> {
        #[cfg(test)]
        if self.recursive_test_parser {
            return self.nested(|parser| parser.expression_inner(minimum_precedence));
        }
        self.iterative_expression(minimum_precedence)
    }

    #[cfg(test)]
    fn expression_inner(&mut self, minimum_precedence: u8) -> Result<Parsed<Expr>, String> {
        let start = self.cursor;
        let mut left = self.operand()?;
        while let Some((op, precedence)) = self.binary_operator() {
            if precedence < minimum_precedence {
                break;
            }
            let position = self.advance().position;
            let right = self.expression(precedence + 1)?;
            left = Parsed::parent(
                Expr::Binary(
                    op,
                    Box::new(left.value),
                    Box::new(right.value),
                    self.binary_source_range(start),
                ),
                left.depth.max(right.depth),
                position,
            )?;
        }
        Ok(left)
    }

    fn binary_source_range(&self, start: usize) -> Option<(u32, u32)> {
        let begin = u32::try_from(self.tokens.get(start)?.bytes.start).ok()?;
        let end = u32::try_from(self.tokens.get(self.cursor.checked_sub(1)?)?.bytes.end).ok()?;
        (begin < end).then_some((begin, end))
    }

    fn binary_operator(&self) -> Option<(Op, u8)> {
        let spelling = match &self.current().kind {
            Kind::Word(word) => word.as_str(),
            Kind::Punctuation(punctuation) => *punctuation,
            _ => return None,
        };
        Some(match spelling {
            "or" => (Op::Or, 1),
            "and" => (Op::And, 2),
            "==" => (Op::Equal, 3),
            "!=" => (Op::NotEqual, 3),
            "<" => (Op::Less, 4),
            "<=" => (Op::LessEqual, 4),
            ">" => (Op::Greater, 4),
            ">=" => (Op::GreaterEqual, 4),
            "+" => (Op::Add, 5),
            "-" => (Op::Subtract, 5),
            "*" => (Op::Multiply, 6),
            "/" => (Op::Divide, 6),
            "modulo" => (Op::Modulo, 6),
            _ => return None,
        })
    }

    #[cfg(test)]
    fn operand(&mut self) -> Result<Parsed<Expr>, String> {
        let position = self.current().position;
        let start = self.current().bytes.start;
        if self.take("try") {
            let operand = self.nested(Self::operand)?;
            return Parsed::parent(
                Expr::Try(
                    Box::new(operand.value),
                    self.source_span(start).map(Arc::new),
                ),
                operand.depth,
                position,
            );
        }
        if self.take("-") {
            let operand = self.nested(Self::operand)?;
            return Parsed::parent(
                Expr::Negate(Box::new(operand.value)),
                operand.depth,
                position,
            );
        }
        if self.take("&") {
            let mutable = self.take("mutable");
            let operand = self.nested(Self::operand)?;
            return Parsed::parent(
                if mutable {
                    Expr::BorrowMutable(Box::new(operand.value))
                } else {
                    Expr::Borrow(Box::new(operand.value))
                },
                operand.depth,
                position,
            );
        }
        let mut expression = self.primary()?;
        loop {
            let position = self.current().position;
            if self.take("[") {
                let index = self.expression(0)?;
                let end = if self.take("..") {
                    Some(self.expression(0)?)
                } else {
                    None
                };
                self.expect("]")?;
                let depth = expression.depth.max(index.depth);
                let base = Box::new(expression.value);
                let start = Box::new(index.value);
                expression = if let Some(end) = end {
                    Parsed::parent(
                        Expr::SliceRange {
                            base,
                            start,
                            end: Box::new(end.value),
                        },
                        depth.max(end.depth),
                        position,
                    )?
                } else {
                    Parsed::parent(Expr::Index(base, start), depth, position)?
                };
            } else if self.take(".") {
                let position = self.current().position;
                let member = self.identifier()?;
                if let Expr::Name(qualifier) = &expression.value
                    && self.record_starts()
                {
                    expression = self.record_literal(position, Some(qualifier.clone()), member)?;
                    continue;
                }
                if let Expr::Name(name) = &expression.value
                    && let Some(type_arguments) = self.call_start()?
                {
                    let path = vec![name.clone(), member];
                    let (args, depth) = self.expression_list(")")?;
                    expression = Parsed::parent(
                        Expr::Call {
                            path,
                            type_arguments,
                            args,
                            span: None,
                        },
                        depth,
                        position,
                    )?;
                    continue;
                }
                expression = Parsed::parent(
                    if member == "len" {
                        Expr::Length(Box::new(expression.value))
                    } else {
                        Expr::Field(Box::new(expression.value), member)
                    },
                    expression.depth,
                    position,
                )?;
            } else {
                return Ok(expression);
            }
        }
    }

    #[cfg(test)]
    fn expression_list(&mut self, close: &str) -> Result<(Vec<Expr>, usize), String> {
        let mut depth = 0;
        let items = self.comma_list(close, |parser| parser.contained_expression(&mut depth))?;
        Ok((items, depth))
    }

    fn call_start(&mut self) -> Result<Option<Vec<Type>>, String> {
        if self.take("(") {
            return Ok(Some(Vec::new()));
        }
        let start = self.cursor;
        if !self.take("<") {
            return Ok(None);
        }
        let arguments = self.comma_list(">", Self::ty);
        if let Ok(arguments) = arguments
            && self.take("(")
        {
            if arguments.is_empty() || arguments.len() > 8 {
                return Err(self
                    .current()
                    .position
                    .error("a generic call needs one to eight type arguments"));
            }
            return Ok(Some(arguments));
        }
        // A comparison can begin at the same less-than token.
        self.cursor = start;
        Ok(None)
    }

    #[cfg(test)]
    fn primary(&mut self) -> Result<Parsed<Expr>, String> {
        let position = self.current().position;
        if self.take("if") {
            let condition = self.expression(0)?;
            let then_block = self.block()?;
            let else_block = if self.take("else") {
                Some(if self.at("if") {
                    let alternative = self.nested(Self::primary)?;
                    Parsed {
                        value: Block {
                            statements: Vec::new(),
                            tail: Some(Box::new(alternative.value)),
                        },
                        depth: alternative.depth,
                    }
                } else {
                    self.block()?
                })
            } else {
                None
            };
            let depth = condition
                .depth
                .max(then_block.depth)
                .max(else_block.as_ref().map_or(0, |block| block.depth));
            return Parsed::parent(
                Expr::If {
                    condition: Box::new(condition.value),
                    then_block: then_block.value,
                    else_block: else_block.map(|block| block.value),
                },
                depth,
                position,
            );
        }
        if self.take("match") {
            let value = self.expression(0)?;
            self.expect("{")?;
            let mut depth = value.depth;
            let arms = self.comma_list("}", |parser| {
                let (pattern, block) = parser.match_arm()?;
                depth = depth.max(block.depth);
                Ok((pattern, block.value))
            })?;
            return Parsed::parent(
                Expr::Match {
                    value: Box::new(value.value),
                    arms,
                },
                depth,
                position,
            );
        }
        if self.take("true") {
            return Ok(Parsed::leaf(Expr::Bool(true)));
        }
        if self.take("false") {
            return Ok(Parsed::leaf(Expr::Bool(false)));
        }
        if self.take("(") {
            if self.take(")") {
                return Ok(Parsed::leaf(Expr::Unit));
            }
            let expression = self.expression(0)?;
            self.expect(")")?;
            return Ok(expression);
        }
        if self.take("[") {
            return self.array(position);
        }
        match &self.current().kind {
            Kind::Number(_) => Ok(Parsed::leaf(Expr::Number(self.number()?))),
            Kind::String(_) => {
                let bytes = self.string()?.into_bytes();
                let depth = usize::from(!bytes.is_empty());
                let values = bytes
                    .into_iter()
                    .map(|byte| Expr::Number(byte.into()))
                    .collect();
                Parsed::parent(Expr::Array(values), depth, position)
            }
            Kind::Word(word) if word != "_" && !keyword(word) => {
                let name = self.identifier()?;
                if let Some(type_arguments) = self.call_start()? {
                    let (args, depth) = self.expression_list(")")?;
                    Parsed::parent(
                        Expr::Call {
                            path: vec![name],
                            type_arguments,
                            args,
                            span: None,
                        },
                        depth,
                        position,
                    )
                } else if self.record_starts() {
                    self.record_literal(position, None, name)
                } else {
                    Ok(Parsed::leaf(Expr::Name(name)))
                }
            }
            _ => Err(self.expected("an expression")),
        }
    }

    #[cfg(test)]
    fn array(&mut self, position: Position) -> Result<Parsed<Expr>, String> {
        if self.take("]") {
            return Ok(Parsed::leaf(Expr::Array(Vec::new())));
        }
        let first = self.expression(0)?;
        if self.take(";") {
            let count = self.array_count()?;
            self.expect("]")?;
            let value = Box::new(first.value);
            let repeat = match count {
                ArrayCount::Literal(count) => Expr::Repeat { value, count },
                ArrayCount::Named(count) => Expr::RepeatNamed { value, count },
            };
            return Parsed::parent(repeat, first.depth, position);
        }
        let mut depth = first.depth;
        let mut elements = vec![first.value];
        if self.take(",") {
            elements
                .extend(self.comma_list("]", |parser| parser.contained_expression(&mut depth))?);
        } else {
            self.expect("]")?;
        }
        Parsed::parent(Expr::Array(elements), depth, position)
    }

    fn record_starts(&self) -> bool {
        self.at("{")
            && matches!(self.tokens.get(self.cursor + 1).map(|token| &token.kind), Some(Kind::Word(word)) if word != "_" && !keyword(word))
            && matches!(
                self.tokens.get(self.cursor + 2).map(|token| &token.kind),
                Some(Kind::Punctuation(":"))
            )
    }

    #[cfg(test)]
    fn record_literal(
        &mut self,
        position: Position,
        qualifier: Option<String>,
        name: String,
    ) -> Result<Parsed<Expr>, String> {
        self.expect("{")?;
        let mut depth = 0;
        let fields = self.comma_list("}", |parser| {
            let field = parser.identifier()?;
            parser.expect(":")?;
            Ok((field, parser.contained_expression(&mut depth)?))
        })?;
        Parsed::parent(
            Expr::Record {
                qualifier,
                name,
                fields,
            },
            depth,
            position,
        )
    }

    #[cfg(test)]
    fn match_arm(&mut self) -> Result<(Pattern, Parsed<Block>), String> {
        let name = self.identifier()?;
        let bindings = if self.take("(") {
            self.comma_list(")", Self::binding)?
        } else {
            Vec::new()
        };
        let pattern = match (name.as_str(), bindings.as_slice()) {
            ("Success", [Some(binding)]) => Pattern::Success(binding.clone()),
            ("Error", [binding]) => Pattern::Error(binding.clone()),
            _ => Pattern::Variant { name, bindings },
        };
        self.expect("=>")?;
        let block = if self.at("{") {
            self.block()?
        } else {
            let expression = self.expression(0)?;
            Parsed {
                value: Block {
                    statements: Vec::new(),
                    tail: Some(Box::new(expression.value)),
                },
                depth: expression.depth,
            }
        };
        Ok((pattern, block))
    }

    fn binding(&mut self) -> Result<Option<String>, String> {
        if self.take("_") {
            Ok(None)
        } else {
            self.identifier().map(Some)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_associated_type_positions_and_named_array_lengths() {
        let source = parse_source(
            r#"
            const SIZE: UnsignedWord = 2 * 2;
            implementation Local of QueueContract {
                layout const CAP: UnsignedWord = SIZE
                const INITIAL: UInt8 = 0;
                representation Queue { bytes: [UInt8; CAP] }
            }
            function use_queue(queue: &mutable Q.Queue) -> Result<UInt8, Q.PushError>
                imports Q = QueueContract
            {
                let bytes: [UInt8; SIZE] = [0; SIZE]
                Q.pop(queue)
            }
        "#,
        )
        .unwrap();
        assert_eq!(source.constants[0].name, "SIZE");
        let implementation = &source.implementations[0];
        assert_eq!(implementation.constants.len(), 2);
        assert_eq!(
            implementation.representations[0].fields[0].ty,
            Type::NamedArray(Box::new(Type::UInt8), "CAP".into())
        );
        let function = &source.functions[0];
        assert_eq!(
            function.params[0].ty,
            Type::MutableRef(Box::new(Type::Associated(AssociatedType {
                alias: "Q".into(),
                name: "Queue".into()
            },)))
        );
        assert_eq!(
            function.result,
            Type::Result(
                Box::new(Type::UInt8),
                Box::new(Type::Associated(AssociatedType {
                    alias: "Q".into(),
                    name: "PushError".into()
                }))
            )
        );
        assert!(matches!(function.body.as_ref().unwrap().statements[0],
            Statement::Let { value: Expr::RepeatNamed { ref count, .. }, .. } if count == "SIZE"));
    }

    #[test]
    fn parses_function_specs_and_rejects_provider_overrides() {
        let source = parse_source(
            r#"
            contract Distance {
                function measure(left: UInt8, right: UInt8) -> UInt8
                    requires left <= right
                    requires right < 128
                    ensures result == right - left
                    terminates
            }
            implementation Delta of Distance {
                function measure(left: UInt8, right: UInt8) -> UInt8 { right - left }
            }
            function double(value: UInt8) -> UInt8
                requires value <= 127
                ensures result == value + value
                terminates
            { value + value }
            "#,
        )
        .unwrap();
        let contract = &source.contracts[0].functions[0];
        assert_eq!(contract.requires.len(), 2);
        assert!(contract.ensures.is_some() && contract.terminates);
        let local = &source.functions[0];
        assert_eq!(local.requires.len(), 1);
        assert!(local.ensures.is_some() && local.terminates);
        assert!(source.implementations[0].functions[0].requires.is_empty());

        for (keyword, clause) in [
            ("requires", "requires true"),
            ("ensures", "ensures true"),
            ("terminates", "terminates"),
        ] {
            let error = parse_source(&format!(
                "implementation Delta of Distance {{ function measure() -> UInt8 {clause} {{ 0 }} }}"
            ))
            .unwrap_err();
            assert!(error.contains(&format!("inherit `{keyword}`")), "{error}");
        }
    }

    #[test]
    fn parses_mutable_loops_and_io_effects() {
        let source = parse_source(
            r#"
            function scan(input: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> ()
                effects { read(input), write(output), read_stdin, write_stdout }
            {
                let mutable index: UnsignedWord = 0
                while index < input.len
                    invariant index <= input.len
                    decreases input.len - index
                {
                    output[index] = input[index] modulo 128
                    index = index + 1
                }
                write_byte('\n')
                return;
            }
            "#,
        )
        .unwrap();
        let scan = &source.functions[0];
        assert_eq!(scan.result, Type::Unit);
        assert_eq!(
            scan.params[1].ty,
            Type::MutableRef(Box::new(Type::Slice(Box::new(Type::UInt8))))
        );
        assert_eq!(
            scan.effects,
            [
                Effect::Read("input".into()),
                Effect::Write("output".into()),
                Effect::ReadStdin,
                Effect::WriteStdout,
            ]
        );
        let statements = &scan.body.as_ref().unwrap().statements;
        let [
            Statement::LetMutable { .. },
            Statement::While {
                invariants,
                decreases: Some(_),
                body,
                ..
            },
            Statement::Expr(Expr::Call { args, .. }),
            Statement::ReturnUnit(None),
        ] = statements.as_slice()
        else {
            panic!("unexpected statements: {statements:?}");
        };
        assert_eq!(invariants.len(), 1);
        assert!(matches!(
            body.statements[0],
            Statement::Assign {
                target: Expr::Index(..),
                value: Expr::Binary(Op::Modulo, ..)
            }
        ));
        assert_eq!(args, &[Expr::Number(10)]);
    }

    #[test]
    fn parses_aggregate_literals_and_tagged_patterns() {
        let source = parse_source(
            r#"
            record Token { start: UnsignedWord, kind: UInt8 }
            enum Outcome { End, Present(Token, UInt8) }
            function test(value: Outcome, present: Bool) -> UInt8 {
                let mutable bytes = [0; 1024]
                let token = if present { Token { start: 0, kind: 'T' } }
                    else { Token { start: 1, kind: ' ' } }
                emit(&mutable bytes, "ok\n");
                match value {
                    Present(found, _) => found.kind,
                    End => token.kind,
                }
            }
            "#,
        )
        .unwrap();
        assert_eq!(source.records[0].fields[1].name, "kind");
        assert_eq!(source.tagged_enums[0].variants[1].payload.len(), 2);
        let body = source.functions[0].body.as_ref().unwrap();
        assert!(matches!(
            body.statements[0],
            Statement::LetMutable {
                value: Expr::Repeat { count: 1024, .. },
                ..
            }
        ));
        assert!(matches!(
            &body.statements[2],
            Statement::Expr(Expr::Call { args, .. })
                if matches!(args.as_slice(), [Expr::BorrowMutable(_), Expr::Array(bytes)]
                    if bytes == &[Expr::Number(111), Expr::Number(107), Expr::Number(10)])
        ));
        assert!(matches!(
            body.tail.as_deref(),
            Some(Expr::Match { arms, .. })
                if matches!(&arms[0].0, Pattern::Variant { name, bindings }
                    if name == "Present" && bindings == &[Some("found".to_owned()), None])
        ));
    }
}
