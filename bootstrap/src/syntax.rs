// Copyright Bret Taylor

use std::sync::Arc;

use crate::diagnostic::{LoopLocations, SourceSpan};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    pub name: String,
    pub requirements: Vec<Dependency>,
    pub bindings: Vec<Dependency>,
    pub sources: Vec<PackageSource>,
    pub variants: Vec<PackageVariant>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageVariant {
    pub target: String,
    pub path: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageSource {
    pub package: String,
    pub git: String,
    pub subdir: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependency {
    pub contract: String,
    pub package: String,
    pub version: String,
    pub path: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Source {
    pub contracts: Vec<Contract>,
    pub implementations: Vec<Implementation>,
    pub functions: Vec<Function>,
    pub externals: Vec<External>,
    pub records: Vec<Record>,
    pub tagged_enums: Vec<TaggedEnum>,
    pub constants: Vec<Constant>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Constant {
    pub name: String,
    pub ty: Type,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Record {
    pub name: String,
    pub type_parameters: Vec<String>,
    pub fields: Vec<Parameter>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaggedEnum {
    pub name: String,
    pub variants: Vec<Variant>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Variant {
    pub name: String,
    pub payload: Vec<Type>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contract {
    pub name: String,
    pub opaque_types: Vec<OpaqueType>,
    pub enums: Vec<Enumeration>,
    pub functions: Vec<Function>,
    pub buffer_model: Option<BufferModel>,
    pub predicates: Vec<ModelExpression>,
    pub model_functions: Vec<ModelExpression>,
    pub lemmas: Vec<ModelLemma>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelExpression {
    pub name: String,
    pub params: Vec<Parameter>,
    pub body: Expr,
    pub ranked: Option<RankedModelSignature>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RankedModelSignature {
    pub result: Option<Type>,
    pub requires: Vec<Expr>,
    pub decreases: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelLemma {
    pub name: String,
    pub params: Vec<Parameter>,
    pub requires: Vec<Expr>,
    pub ensures: Expr,
    pub proof: ModelLemmaProof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModelLemmaProof {
    Provider,
    Assertions(Vec<Expr>),
    Ranked { decreases: Expr, body: Block },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LemmaRefinement {
    pub name: String,
    pub params: Vec<Parameter>,
    pub assertions: Vec<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpaqueType {
    pub name: String,
    pub resource: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BufferModel {
    pub limit: u8,
    pub operations: [String; 5],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Enumeration {
    pub name: String,
    pub variants: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Implementation {
    pub name: String,
    pub contract: String,
    pub representations: Vec<Record>,
    pub refinements: Vec<ModelExpression>,
    pub lemma_refinements: Vec<LemmaRefinement>,
    pub private_records: Vec<Record>,
    pub constants: Vec<Constant>,
    pub functions: Vec<Function>,
    pub private_functions: Vec<Function>,
    pub externals: Vec<External>,
}

#[derive(Debug, Clone)]
pub struct Function {
    pub name: String,
    pub type_parameters: Vec<String>,
    pub type_parameter_domains: Vec<Option<GenericDomain>>,
    pub params: Vec<Parameter>,
    pub result: Type,
    pub borrowed_result: Option<String>,
    pub imports: Vec<(String, String)>,
    pub effects: Vec<Effect>,
    pub requires: Vec<Expr>,
    pub requirement_spans: Option<Arc<[SourceSpan]>>,
    pub ensures: Option<Expr>,
    pub(crate) ensures_locations: Option<Arc<crate::diagnostic::PostconditionLocations>>,
    pub(crate) body_end: Option<Arc<SourceSpan>>,
    pub terminates: bool,
    pub deterministic_bytes: bool,
    pub body: Option<Block>,
}

impl PartialEq for Function {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.type_parameters == other.type_parameters
            && self.type_parameter_domains == other.type_parameter_domains
            && self.params == other.params
            && self.result == other.result
            && self.borrowed_result == other.borrowed_result
            && self.imports == other.imports
            && self.effects == other.effects
            && self.requires == other.requires
            && self.ensures == other.ensures
            && self.terminates == other.terminates
            && self.deterministic_bytes == other.deterministic_bytes
            && self.body == other.body
    }
}

impl Eq for Function {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GenericDomain {
    Integer,
    UnsignedInteger,
    Equatable,
}

impl GenericDomain {
    pub fn name(self) -> &'static str {
        match self {
            Self::Integer => "Integer",
            Self::UnsignedInteger => "UnsignedInteger",
            Self::Equatable => "Equatable",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct External {
    pub declaration: Function,
    pub symbol: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parameter {
    pub name: String,
    pub ty: Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Effect {
    Read(String),
    Write(String),
    ReadStdin,
    WriteStdout,
    PreservesStdout,
    WriteStderr,
    HostIo,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssociatedType {
    pub alias: String,
    pub name: String,
}

#[derive(Debug)]
pub enum Type {
    Unit,
    UInt8,
    UInt16,
    UnsignedWord,
    Natural,
    Bool,
    Named(String),
    Associated(AssociatedType),
    Application(Box<Type>, Vec<Type>),
    Slice(Box<Type>),
    Ref(Box<Type>),
    MutableRef(Box<Type>),
    Array(Box<Type>, usize),
    NamedArray(Box<Type>, String),
    Option(Box<Type>),
    Result(Box<Type>, Box<Type>),
}

#[derive(Debug)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub tail: Option<Box<Expr>>,
}

#[derive(Debug, Clone)]
pub enum Statement {
    Let {
        name: String,
        ty: Option<Type>,
        value: Expr,
    },
    LetMutable {
        name: String,
        ty: Option<Type>,
        value: Expr,
    },
    Assign {
        target: Expr,
        value: Expr,
    },
    While {
        condition: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Block,
        locations: Option<Arc<LoopLocations>>,
    },
    Assert(Expr),
    Apply(Expr),
    Defer {
        path: Vec<String>,
        owner: String,
    },
    Return(Expr, Option<Arc<SourceSpan>>),
    ReturnUnit(Option<Arc<SourceSpan>>),
    Expr(Expr),
}

#[derive(Debug)]
pub enum Expr {
    Unit,
    Number(u64),
    Negate(Box<Expr>),
    Try(Box<Expr>, Option<Arc<SourceSpan>>),
    Bool(bool),
    Name(String),
    Array(Vec<Expr>),
    Repeat {
        value: Box<Expr>,
        count: usize,
    },
    RepeatNamed {
        value: Box<Expr>,
        count: String,
    },
    Record {
        qualifier: Option<String>,
        name: String,
        fields: Vec<(String, Expr)>,
    },
    Borrow(Box<Expr>),
    BorrowMutable(Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>, Option<(u32, u32)>),
    Call {
        path: Vec<String>,
        type_arguments: Vec<Type>,
        args: Vec<Expr>,
        span: Option<Arc<SourceSpan>>,
    },
    Length(Box<Expr>),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    SliceRange {
        base: Box<Expr>,
        start: Box<Expr>,
        end: Box<Expr>,
    },
    If {
        condition: Box<Expr>,
        then_block: Block,
        else_block: Option<Block>,
    },
    Match {
        value: Box<Expr>,
        arms: Vec<(Pattern, Block)>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Add,
    Subtract,
    Multiply,
    Divide,
    Modulo,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And,
    Or,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pattern {
    Success(String),
    Error(Option<String>),
    Variant {
        name: String,
        bindings: Vec<Option<String>>,
    },
}

impl Pattern {
    pub fn parts(&self) -> (&str, Vec<Option<&str>>) {
        match self {
            Self::Success(name) => ("Success", vec![Some(name)]),
            Self::Error(binding) => ("Error", vec![binding.as_deref()]),
            Self::Variant { name, bindings } => {
                (name, bindings.iter().map(Option::as_deref).collect())
            }
        }
    }
}
#[path = "syntax_tree.rs"]
mod tree;
