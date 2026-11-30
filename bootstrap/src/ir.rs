// Copyright Bret Taylor

//! Typed executable core. Names and calls have been resolved, ghost expressions
//! have been discharged, and operations that can trap say so explicitly.

pub(crate) mod borrows;
mod tree;

pub(crate) const MAX_AGGREGATE_WORDS: u8 = 15;
pub(crate) const CALL_WORD_LIMIT: usize = 8;
pub(crate) const CALL_PARAMETER_LIMIT: usize = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Element {
    Unsigned(u8),
    Signed(u8),
    Record { id: usize, words: u8 },
    OwnedRegion,
    OwnedAggregate { id: usize, words: u8 },
}

impl Element {
    pub fn ty(self) -> Ty {
        match self {
            Self::Unsigned(bits) => Ty::Unsigned(bits),
            Self::Signed(bits) => Ty::Signed(bits),
            Self::Record { id, words } | Self::OwnedAggregate { id, words } => {
                Ty::Aggregate { id, words }
            }
            Self::OwnedRegion => Ty::ByteRegion,
        }
    }

    pub fn bytes(self) -> Option<usize> {
        match self {
            Self::Unsigned(bits @ (8 | 16 | 32 | 64)) | Self::Signed(bits @ (8 | 16 | 32 | 64)) => {
                Some(usize::from(bits) / 8)
            }
            Self::Unsigned(_) | Self::Signed(_) => None,
            Self::Record { words: 1..=8, .. }
            | Self::OwnedAggregate { words: 1..=7, .. }
            | Self::OwnedRegion => Some(self.ty().words() * 8),
            Self::Record { .. } | Self::OwnedAggregate { .. } => None,
        }
    }

    pub fn owned(self) -> bool {
        matches!(self, Self::OwnedRegion | Self::OwnedAggregate { .. })
    }

    pub fn channel_capacity(self) -> Option<u64> {
        ((i64::MAX as u64 - CHANNEL_HEADER_BYTES) / self.bytes()? as u64).checked_sub(1)
    }

    pub fn allocation_capacity(self) -> Option<u64> {
        Some(i64::MAX as u64 / self.bytes()? as u64)
    }
}

pub const CHANNEL_HEADER_BYTES: u64 = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ChannelEnd {
    Sender,
    Receiver,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Ty {
    Unit,
    Bool,
    Unsigned(u8),
    Signed(u8),
    Slice {
        element: Element,
        mutable: bool,
    },
    Array {
        element: Element,
        len: usize,
    },
    /// An exclusive, releasable allocation. Its two ABI words are base and byte extent.
    ByteRegion,
    /// An exclusive allocation storing only its initialized prefix as live values.
    Storage {
        element: Element,
    },
    ChannelEndpoint {
        element: Element,
        end: ChannelEnd,
    },
    Aggregate {
        id: usize,
        words: u8,
    },
    RecordRef {
        id: usize,
        words: u8,
        mutable: bool,
    },
    FrameResult(usize),
}

impl Ty {
    pub fn words(self) -> usize {
        match self {
            Self::Unit => 0,
            Self::Bool | Self::Unsigned(_) | Self::Signed(_) | Self::RecordRef { .. } => 1,
            Self::Slice { .. }
            | Self::Array { .. }
            | Self::ByteRegion
            | Self::ChannelEndpoint { .. }
            | Self::FrameResult(_) => 2,
            Self::Storage { .. } => 3,
            Self::Aggregate { words, .. } => usize::from(words),
        }
    }

    pub fn integer_bits(self) -> Option<u8> {
        match self {
            Self::Unsigned(bits) | Self::Signed(bits) => Some(bits),
            _ => None,
        }
    }

    pub fn integer_range(self) -> Option<(i128, i128)> {
        match self {
            Self::Signed(bits @ (8 | 16 | 32 | 64)) => {
                let max = (1_i128 << (bits - 1)) - 1;
                Some((-max - 1, max))
            }
            Self::Unsigned(bits @ (8 | 16 | 32 | 64)) => Some((0, (1_i128 << bits) - 1)),
            _ => None,
        }
    }

    /// Convert the canonical width-limited bit pattern to its mathematical integer.
    pub fn decode_integer(self, raw: u64) -> Option<i128> {
        let width = self.integer_bits()?;
        let value = i128::from(raw);
        if value >= (1_i128 << width) {
            return None;
        }
        if matches!(self, Self::Signed(_)) && value >= (1_i128 << (width - 1)) {
            Some(value - (1_i128 << width))
        } else {
            Some(value)
        }
    }

    /// Encode an integer at its declared width after checking range.
    pub fn encode_integer(self, value: i128) -> Option<u64> {
        let (min, max) = self.integer_range()?;
        (min <= value && value <= max).then(|| {
            let bits = self.integer_bits().unwrap();
            (value as u64) & (u64::MAX >> (64 - bits))
        })
    }

    pub fn sequence_element(self) -> Option<Element> {
        match self {
            Self::Array { element, .. } | Self::Slice { element, .. } => Some(element),
            _ => None,
        }
    }

    pub fn borrow_mutability(self) -> Option<bool> {
        match self {
            Self::Slice { mutable, .. } | Self::RecordRef { mutable, .. } => Some(mutable),
            _ => None,
        }
    }

    pub fn record_pointee(self) -> Option<Self> {
        match self {
            Self::RecordRef { id, words, .. } => Some(Self::Aggregate { id, words }),
            _ => None,
        }
    }

    /// Array fields store elements inline. Standalone array expressions use
    /// a pointer and length as their evaluation representation.
    pub fn record_field_words(self) -> Option<usize> {
        match self {
            Self::Array {
                element: element @ (Element::Unsigned(_) | Element::Signed(_)),
                len,
            } => len
                .checked_mul(element.bytes()?)
                .map(|bytes| bytes.div_ceil(8)),
            Self::Array { .. } | Self::Slice { .. } | Self::RecordRef { .. } => None,
            _ => Some(self.words()),
        }
    }
}

#[derive(Debug, Default)]
pub struct Program {
    pub functions: Vec<Function>,
    pub proof_lemmas: Vec<Function>,
    pub entry: Option<usize>,
    pub opaque_types: std::collections::BTreeMap<usize, usize>,
    pub resource_types: std::collections::BTreeSet<usize>,
    pub owned_aggregates: std::collections::BTreeMap<usize, OwnedAggregate>,
    pub(crate) scalar_value_aggregates: std::collections::BTreeSet<usize>,
    pub(crate) flat_scalar_records: std::collections::BTreeMap<usize, Vec<Ty>>,
    pub(crate) flat_scalar_variants: std::collections::BTreeMap<usize, Vec<Vec<(usize, Ty)>>>,
    pub(crate) payload_free_enums: std::collections::BTreeMap<usize, usize>,
    pub(crate) direct_record_fields: std::collections::BTreeMap<usize, Vec<(usize, Ty)>>,
    pub checked_integers: std::collections::BTreeMap<usize, Ty>,
    pub buffer_models: Vec<BufferModel>,
    pub task_results: std::collections::BTreeMap<usize, Ty>,
    pub cancellation_token: Option<Ty>,
    pub mutex_states: std::collections::BTreeMap<usize, Ty>,
    pub mutex_error: Option<Ty>,
    pub mutex_update: Option<Ty>,
}

impl Program {
    pub(crate) fn executable_entry(&self) -> Result<usize, String> {
        self.entry
            .filter(|&id| id < self.functions.len())
            .ok_or_else(|| "package has no valid process entry point".into())
    }
}

#[derive(Debug)]
pub struct OwnedAggregate {
    pub words: u8,
    pub fields: OwnedFields,
}

#[derive(Debug)]
pub enum OwnedFields {
    Record(Vec<(usize, Ty)>),
    Tagged(Vec<Vec<(usize, Ty)>>),
}

#[derive(Debug)]
pub struct BufferModel {
    pub limit: u8,
    pub capacity: usize,
    pub length: usize,
    pub read: usize,
    pub grow: usize,
    pub append: usize,
}

#[derive(Debug)]
pub struct Function {
    pub name: String,
    pub representation_scope: Option<usize>,
    pub(crate) provider_specialization: Option<ProviderSpecialization>,
    pub parameters: usize,
    /// The first `parameters` entries are the incoming parameters, in order.
    pub locals: Vec<Ty>,
    pub mutable_locals: Vec<usize>,
    pub host_io: bool,
    pub reads: Vec<usize>,
    pub has_proof: bool,
    pub proof: crate::proof::FunctionProof,
    pub calls: Vec<usize>,
    pub result: Ty,
    pub borrowed_result: Option<usize>,
    pub body: Block,
}

#[derive(Debug)]
pub(crate) struct ProviderSpecialization {
    pub operation: String,
    pub arguments: Vec<[u8; 32]>,
}

#[derive(Debug)]
pub struct Block {
    pub statements: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
}

#[derive(Debug)]
pub enum Stmt {
    Set(usize, Expr),
    SetField {
        local: usize,
        offset: usize,
        value: Expr,
    },
    SetBorrowedField {
        local: usize,
        offset: usize,
        value: Expr,
    },
    Store {
        base: Expr,
        index: Expr,
        value: Expr,
    },
    Eval(Expr),
    Assert(crate::proof::Predicate),
    ApplyLemma {
        theorem: crate::proof::LemmaReference,
        requirements: Vec<crate::proof::Predicate>,
        guarantee: crate::proof::Predicate,
        recursive_rank: Option<Box<crate::proof::Term>>,
    },
    ScopeCheck(ScopeCheck),
    Return(Expr),
    While {
        condition: Expr,
        body: Block,
        proof: crate::proof::LoopProof,
    },
}

#[derive(Debug)]
pub enum ScopeCheck {
    /// Registration requires the entire owner to be live.
    LiveOwner(usize),
    /// An early exit drops unfinished call loans before running cleanups.
    EndLoans,
}

#[derive(Debug)]
pub struct Expr {
    pub ty: Ty,
    pub kind: ExprKind,
    pub borrowed_argument: Option<usize>,
    pub(crate) arithmetic_span: Option<(u32, u32)>,
    pub(crate) exit_span: Option<std::sync::Arc<crate::diagnostic::SourceSpan>>,
    pub(crate) call_span: Option<std::sync::Arc<crate::diagnostic::SourceSpan>>,
    pub(crate) erased_call: Option<ErasedCallBindings>,
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct ErasedCallBindings {
    pub(crate) argument: Option<usize>,
    pub(crate) result: Option<usize>,
}

impl Expr {
    pub fn new(ty: Ty, kind: ExprKind) -> Self {
        Self {
            ty,
            kind,
            borrowed_argument: None,
            arithmetic_span: None,
            call_span: None,
            exit_span: None,
            erased_call: None,
        }
    }
}

#[derive(Debug)]
pub enum ExprKind {
    Unit,
    Number(u64),
    Local(usize),
    MoveLocal(usize),
    MoveField {
        local: usize,
        offset: usize,
    },
    Consume(usize),
    Array(Vec<Expr>),
    RepeatArray(Box<Expr>),
    Borrow(Box<Expr>),
    BorrowRecord {
        local: usize,
        offset: usize,
    },
    ReadBorrowedField {
        local: usize,
        offset: usize,
    },
    RecordArray {
        local: usize,
        offset: usize,
        len: usize,
    },
    Binary {
        op: Binary,
        left: Box<Expr>,
        right: Box<Expr>,
        checked: bool,
    },
    Cast {
        value: Box<Expr>,
        checked: bool,
    },
    Reinterpret(Box<Expr>),
    WrappingInteger {
        op: Binary,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    CheckedInteger {
        op: CheckedOperation,
        target: Ty,
        args: Vec<Expr>,
    },
    Channel(ChannelOperation),
    AllocateStorage {
        element: Element,
        error: Ty,
        capacity: Box<Expr>,
    },
    StorageExtent {
        local: usize,
        capacity: bool,
    },
    InitializeStorage {
        local: usize,
        element: Element,
        value: Box<Expr>,
        return_on_full: bool,
    },
    PopStorage {
        local: usize,
        element: Element,
    },
    TransferStorage {
        source: usize,
        destination: usize,
        element: Element,
    },
    ReleaseStorage {
        owner: Box<Expr>,
        return_on_nonempty: bool,
    },
    Call {
        callee: Callee,
        args: Vec<Expr>,
    },
    Len(Box<Expr>),
    Subslice {
        base: Box<Expr>,
        start: Box<Expr>,
        end: Box<Expr>,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
        checked: bool,
    },
    If {
        condition: Box<Expr>,
        then_body: Block,
        else_body: Option<Block>,
    },
    MatchResult {
        value: Box<Expr>,
        success: usize,
        success_body: Block,
        error_body: Block,
    },
    Pack {
        tag: Option<u64>,
        fields: Vec<(usize, Expr)>,
    },
    Project {
        base: Box<Expr>,
        offset: usize,
    },
    MatchTag {
        value: Box<Expr>,
        arms: Vec<TagArm>,
    },
    ResultSuccess(Box<Expr>),
    ResultError,
}

#[derive(Debug)]
pub enum ChannelOperation {
    Allocate {
        element: Element,
        pair: Ty,
        error: Ty,
        capacity: Box<Expr>,
    },
    Send {
        sender: usize,
        element: Element,
        value: Box<Expr>,
    },
    Receive {
        receiver: usize,
        element: Element,
    },
    CloseSender(Box<Expr>),
    RequestClose {
        receiver: usize,
        element: Element,
    },
    CloseReceiver(Box<Expr>),
}

#[derive(Debug)]
pub struct TagArm {
    pub tag: u64,
    /// Each entry names the destination local and the source word offset.
    pub bindings: Vec<(usize, usize)>,
    pub body: Block,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckedOperation {
    Binary(Binary),
    Convert,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithmeticError {
    Overflow = 0,
    DivisionByZero = 1,
    ConversionOutOfRange = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocationError {
    SizeOverflow = 0,
    OutOfMemory = 1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Binary {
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
    BitAnd,
    BitOr,
    BitXor,
    ShiftLeft,
    ShiftRight,
}

impl Binary {
    pub(crate) fn shifts(self) -> bool {
        matches!(self, Self::ShiftLeft | Self::ShiftRight)
    }

    pub(crate) fn bitwise(self) -> bool {
        self.shifts() || matches!(self, Self::BitAnd | Self::BitOr | Self::BitXor)
    }

    pub(crate) fn bits(self, left: u64, right: u64, width: u8) -> Option<u64> {
        let mask = u64::MAX >> (64 - width);
        match self {
            Self::BitAnd => Some(left & right),
            Self::BitOr => Some(left | right),
            Self::BitXor => Some(left ^ right),
            Self::ShiftLeft if right < u64::from(width) => Some((left << right) & mask),
            Self::ShiftRight if right < u64::from(width) => Some(left >> right),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Callee {
    Function(usize),
    ParallelEach(usize),
    Spawn { worker: usize, task: Ty },
    Join { task: Ty, result: Ty },
    RequestCancellation { task: Ty },
    CancellationRequested,
    Mutex(MutexOperation),
    External(crate::host::Import),
    ReadByte,
    WriteByte,
    WriteErrorByte,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutexOperation {
    Create { handle: Ty, invariant: usize },
    Share { handle: Ty },
    Update { handle: Ty, callback: usize },
    Snapshot { handle: Ty },
    Release { handle: Ty },
}

impl MutexOperation {
    pub fn handle(self) -> Ty {
        match self {
            Self::Create { handle, .. }
            | Self::Share { handle }
            | Self::Update { handle, .. }
            | Self::Snapshot { handle }
            | Self::Release { handle } => handle,
        }
    }

    pub fn host_io(self) -> bool {
        matches!(self, Self::Create { .. } | Self::Release { .. })
    }
}
