// Copyright Bret Taylor

use std::{
    fmt::{self, Write as _},
    ops::Range,
    sync::Arc,
};

use crate::linear::Linear;

pub(crate) struct SourceText {
    pub path: String,
    pub text: Arc<str>,
}

impl fmt::Debug for SourceText {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output
            .debug_struct("SourceText")
            .field("path", &self.path)
            .finish_non_exhaustive()
    }
}

#[derive(Debug)]
pub(crate) struct PostconditionLocations {
    pub clause: SourceSpan,
    pub conjuncts: Vec<SourceSpan>,
}

#[derive(Debug)]
pub(crate) struct LoopLocations {
    pub source: Arc<SourceText>,
    pub start: usize,
    pub guard: Range<usize>,
    pub invariants: Vec<Range<usize>>,
    pub decreases: Option<Range<usize>>,
}

impl LoopLocations {
    pub fn new(source: Arc<SourceText>, start: usize, guard: Range<usize>) -> Self {
        Self {
            source,
            start,
            guard,
            invariants: Vec::new(),
            decreases: None,
        }
    }
}

pub(crate) enum LoopSite {
    Header,
    Invariant(usize),
    Decreases,
}

#[derive(Clone, Debug)]
pub(crate) struct SourceSpan {
    source: Arc<SourceText>,
    bytes: Range<usize>,
}

impl SourceSpan {
    pub fn new(source: Arc<SourceText>, bytes: Range<usize>) -> Self {
        Self { source, bytes }
    }

    fn text(&self) -> Option<&str> {
        (!self.bytes.is_empty()).then(|| &self.source.text[self.bytes.clone()])
    }

    pub(crate) fn within_source(&self, start: u32, end: u32) -> Option<Self> {
        let bytes = start as usize..end as usize;
        self.source.text.get(bytes.clone())?;
        Some(Self::new(self.source.clone(), bytes))
    }

    fn location(&self) -> String {
        let before = &self.source.text.as_bytes()[..self.bytes.start];
        let line = 1 + before.iter().filter(|&&b| b == b'\n').count();
        let column = 1 + before.rsplit(|&b| b == b'\n').next().unwrap().len();
        format!("{}:{line}:{column}", self.source.path)
    }

    fn json(&self, output: &mut String) {
        let Range { start, end } = self.bytes;
        let prefix = &self.source.text.as_bytes()[..start];
        let line = 1 + prefix.iter().filter(|&&byte| byte == b'\n').count();
        let column = 1 + prefix.rsplit(|&byte| byte == b'\n').next().unwrap().len();
        output.push_str("{\"file\":");
        write_json_string(output, &self.source.path);
        write!(
            output,
            ",\"start\":{start},\"end\":{end},\"line\":{line},\"column\":{column}}}"
        )
        .unwrap();
    }
}

#[derive(Debug)]
struct SourceDetails {
    primary: Option<SourceSpan>,
    related: Option<SourceSpan>,
    affine_facts: Option<Vec<Linear>>,
}

#[derive(Clone, Copy, Debug)]
pub enum Code {
    Elaboration,
    TypeMismatch,
    UndeclaredEffect,
    LoanConflict,
    InvalidCore,
    Unestablished,
    Assertion,
    Postcondition,
    UnsupportedArithmetic,
    ProductRange,
    CallPrecondition,
    LoopInvariantEntry,
    LoopInvariantBack,
    LoopMeasureMissing,
    LoopMeasureNegative,
    LoopMeasureNotDecreasing,
    Budget,
    MissingEvidence,
    InvalidEvidence,
    StaleEvidence,
}

impl Code {
    fn name(self) -> &'static str {
        match self {
            Self::Elaboration => "source.elaboration",
            Self::TypeMismatch => "source.type-mismatch",
            Self::UndeclaredEffect => "source.undeclared-effect",
            Self::LoanConflict => "source.loan-conflict",
            Self::InvalidCore => "source.invalid-core",
            Self::Unestablished => "proof.unestablished",
            Self::Assertion => "proof.assertion",
            Self::Postcondition => "proof.postcondition",
            Self::ProductRange => "proof.unestablished",
            Self::UnsupportedArithmetic => "proof.unsupported-arithmetic",
            Self::CallPrecondition => "proof.call-precondition",
            Self::LoopInvariantEntry => "proof.loop-invariant-entry",
            Self::LoopInvariantBack => "proof.loop-invariant-back",
            Self::LoopMeasureMissing => "proof.loop-measure-missing",
            Self::LoopMeasureNegative => "proof.loop-measure-negative",
            Self::LoopMeasureNotDecreasing => "proof.loop-measure-not-decreasing",
            Self::Budget => "proof.budget",
            Self::MissingEvidence => "proof.missing-evidence",
            Self::InvalidEvidence => "proof.invalid-evidence",
            Self::StaleEvidence => "proof.stale-evidence",
        }
    }
}

#[derive(Debug)]
pub struct Diagnostic {
    code: Code,
    message: String,
    source: Option<Box<SourceDetails>>,
    goal_reduced_false: bool,
}

impl Diagnostic {
    pub fn new(code: Code, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            source: None,
            goal_reduced_false: false,
        }
    }

    pub(crate) fn product_range_failure() -> Self {
        Self::new(
            Code::ProductRange,
            "cannot prove unsigned multiplication fits the result type",
        )
    }

    pub(crate) fn unsupported_multiplication() -> Self {
        Self::new(
            Code::UnsupportedArithmetic,
            "contract arithmetic requires affine multiplication for these operands",
        )
    }

    pub(crate) fn is_postcondition(&self) -> bool {
        matches!(self.code, Code::Postcondition)
    }

    pub(crate) fn at_postcondition(
        mut self,
        clause: &SourceSpan,
        exit: Option<&SourceSpan>,
    ) -> Self {
        self.source = Some(Box::new(SourceDetails {
            primary: Some(clause.clone()),
            related: exit.cloned(),
            affine_facts: None,
        }));
        self
    }

    pub(crate) fn at_arithmetic(mut self, span: Option<SourceSpan>) -> Self {
        if matches!(self.code, Code::UnsupportedArithmetic | Code::ProductRange)
            && span.is_some()
            && self.source.is_none()
        {
            self.source = Some(Box::new(SourceDetails {
                primary: span,
                related: None,
                affine_facts: None,
            }));
        }
        self
    }

    pub(crate) fn is_budget(&self) -> bool {
        matches!(self.code, Code::Budget)
    }

    pub(crate) fn is_stale_evidence(&self) -> bool {
        matches!(self.code, Code::StaleEvidence)
    }

    pub(crate) fn is_assertion(&self) -> bool {
        matches!(self.code, Code::Assertion)
    }

    pub(crate) fn code_name(&self) -> &'static str {
        self.code.name()
    }

    pub(crate) fn is_source_rejection(&self) -> bool {
        match self.code {
            Code::Elaboration
            | Code::TypeMismatch
            | Code::UndeclaredEffect
            | Code::LoanConflict
            | Code::Unestablished
            | Code::Assertion
            | Code::Postcondition
            | Code::UnsupportedArithmetic
            | Code::ProductRange
            | Code::CallPrecondition
            | Code::LoopInvariantEntry
            | Code::LoopInvariantBack
            | Code::LoopMeasureMissing
            | Code::LoopMeasureNegative
            | Code::LoopMeasureNotDecreasing => true,
            Code::InvalidCore
            | Code::Budget
            | Code::MissingEvidence
            | Code::InvalidEvidence
            | Code::StaleEvidence => false,
        }
    }

    pub fn with_context(mut self, context: &str) -> Self {
        self.message = format!("{context}: {}", self.message);
        self
    }

    pub(crate) fn at_loop(mut self, locations: Option<&LoopLocations>, site: LoopSite) -> Self {
        if let Some(locations) = locations {
            let bytes = match site {
                LoopSite::Header => Some(locations.start..locations.start),
                LoopSite::Invariant(index) => locations.invariants.get(index).cloned(),
                LoopSite::Decreases => locations.decreases.clone(),
            };
            if let Some(bytes) = bytes {
                self.source = Some(Box::new(SourceDetails {
                    primary: Some(SourceSpan::new(locations.source.clone(), bytes)),
                    related: Some(SourceSpan::new(
                        locations.source.clone(),
                        locations.guard.clone(),
                    )),
                    affine_facts: None,
                }));
            }
        }
        self
    }

    pub(crate) fn at_call(
        mut self,
        call: Option<&SourceSpan>,
        declaration: Option<&SourceSpan>,
        facts: &[Linear],
    ) -> Self {
        if matches!(self.code, Code::CallPrecondition) && (call.is_some() || declaration.is_some())
        {
            self.source = Some(Box::new(SourceDetails {
                primary: call.cloned(),
                related: declaration.cloned(),
                affine_facts: Some(facts.to_vec()),
            }));
        }
        self
    }

    pub(crate) fn with_reduced_false_goal(mut self) -> Self {
        if matches!(self.code, Code::CallPrecondition) {
            self.goal_reduced_false = true;
        }
        self
    }

    pub fn json(&self) -> String {
        let mut value = format!("{{\"code\":\"{}\",\"message\":", self.code.name());
        write_json_string(&mut value, &self.message);
        value.push_str(",\"primary\":");
        let source = self.source.as_deref();
        let primary = source.and_then(|source| source.primary.as_ref());
        let related = source.and_then(|source| source.related.as_ref());
        if let Some(primary) = primary {
            primary.json(&mut value);
        } else {
            value.push_str("null");
        }
        value.push_str(",\"related\":[");
        if let Some(related) = related {
            related.json(&mut value);
        }
        value.push_str("],\"goal\":");
        let goal_span = if matches!(self.code, Code::CallPrecondition) {
            related
        } else {
            primary
        };
        if let Some(goal) = goal_span.and_then(SourceSpan::text) {
            write_json_string(&mut value, goal);
        } else {
            value.push_str("null");
        }
        if let Some(facts) = source.and_then(|source| source.affine_facts.as_deref()) {
            value.push_str(",\"affine_facts\":[");
            for (index, fact) in facts.iter().enumerate() {
                if index != 0 {
                    value.push(',');
                }
                write!(value, "{{\"constant\":\"{}\",\"terms\":[", fact.constant).unwrap();
                for (index, (symbol, coefficient)) in fact.terms.iter().enumerate() {
                    if index != 0 {
                        value.push(',');
                    }
                    write!(
                        value,
                        "{{\"symbol\":{symbol},\"coefficient\":\"{coefficient}\"}}"
                    )
                    .unwrap();
                }
                value.push_str("]}");
            }
            value.push(']');
            let evaluation = if self.goal_reduced_false {
                "reduced-false"
            } else {
                "unestablished"
            };
            write!(value, ",\"goal_evaluation\":\"{evaluation}\"").unwrap();
        }
        value.push('}');
        value
    }
}

pub(crate) fn write_json_string(output: &mut String, value: &str) {
    output.push('"');
    for character in value.chars() {
        match character {
            '"' => output.push_str("\\\""),
            '\\' => output.push_str("\\\\"),
            '\0'..='\u{1f}' => write!(output, "\\u{:04x}", u32::from(character)).unwrap(),
            other => output.push(other),
        }
    }
    output.push('"');
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.message.fmt(output)
    }
}

impl From<Diagnostic> for String {
    fn from(value: Diagnostic) -> Self {
        if matches!(
            value.code,
            Code::Postcondition | Code::UnsupportedArithmetic | Code::ProductRange
        ) && let Some(details) = value.source.as_deref()
            && let Some(primary) = &details.primary
        {
            let mut out = format!("{}: {}", primary.location(), value.message);
            if let Some(text) = primary.text() {
                write!(out, "\n  {text}").unwrap();
            }
            if let Some(exit) = &details.related {
                write!(out, "\ntruss: {}: returning here", exit.location()).unwrap();
                if let Some(text) = exit.text() {
                    write!(out, "\n  {text}").unwrap();
                }
            }
            return out;
        }
        value.message
    }
}

impl From<String> for Diagnostic {
    fn from(value: String) -> Self {
        Self::new(Code::Unestablished, value)
    }
}

impl From<&str> for Diagnostic {
    fn from(value: &str) -> Self {
        Self::new(Code::Unestablished, value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_quotes_backslashes_and_control_characters_in_json_messages() {
        let diagnostic = Diagnostic::new(Code::Elaboration, "truss: \"été\" \\\n\u{1f}");
        assert_eq!(
            diagnostic.json(),
            r#"{"code":"source.elaboration","message":"truss: \"été\" \\\u000a\u001f","primary":null,"related":[],"goal":null}"#
        );
    }
}
