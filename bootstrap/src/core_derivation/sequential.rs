// Copyright Bret Taylor

//! Source receipt for checked sequential call closures over scalar values and slices.

mod model_plan;

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    io::Write as _,
    process::ExitCode,
};

use truss::digest::{Digest, sha256};

use super::{
    Checked, SLICE, WORD,
    typed_projection::{
        DefinitionIdentity, Projection, predicate, quantified_formula, quantified_term,
    },
};
use crate::{
    ir::{Element, Function, Program, Ty},
    package::{Loaded, TARGET},
    proof::{self, RankedDefinition, RankedExpression},
    proof_cache::Cache,
};

const OUTSIDE: &str = "typed operation is outside the sequential source fragment";
const VERSION: &str = "truss-sequential-source-v1";
const PUBLICATION_MODEL: &str = concat!(
    "truss-sequential-model-v1\n",
    "[[\"seq\",[\"store\",[\"local\",24],[\"local\",32]],[\"return\",0]],[[[],0]]]\n",
);
const FINGERPRINT_MODEL: &str = concat!(
    "truss-sequential-model-v1\n",
    r#"[["seq",["assign",0,14695981039346656037],["seq",["assign",1,0],"#,
    r#"["seq",["loop",0,["less",["local",1],["length"]],["seq",["assign",2,["add",["local",1],1]],"#,
    r#"["seq",["assign",0,["wrapping-mul",["xor",["local",0],["load-byte",["local",1]]],1099511628211]],"#,
    r#"["assign",1,["local",2]]]]],["return",["local",0]]]]],[[[],0],[[0,1,1],1],[[0,1,1],2]]]"#,
    "\n",
);

pub(crate) fn check_fingerprint_model(program: &Program, root: usize) -> Checked<Digest> {
    let function = program.functions.get(root).ok_or(OUTSIDE)?;
    let bytes = Ty::Slice {
        element: Element::Unsigned(8),
        mutable: false,
    };
    if function.parameters != 1
        || function.locals.first() != Some(&bytes)
        || function.result != WORD
        || function.reads != [0]
        || !function.proof.writes.is_empty()
        || !function.calls.is_empty()
    {
        return Err("typed fingerprint differs from the audited byte-slice ABI".into());
    }
    let wire = model_plan::encode(program, root)?;
    if wire != FINGERPRINT_MODEL {
        return Err("typed fingerprint differs from the audited sequential model".into());
    }
    Ok(sha256(wire.as_bytes()))
}

pub(crate) fn check_publication_model(program: &Program, root: usize) -> Checked<Digest> {
    let function = program.functions.get(root).ok_or(OUTSIDE)?;
    if function.parameters != 5
        || function.locals.get(..5) != Some(&[SLICE, WORD, WORD, WORD, WORD])
        || function.result != Ty::Unit
        || function.proof.writes != [0]
        || !function.calls.is_empty()
    {
        return Err("typed vacancy store differs from the audited slice ABI".into());
    }
    let wire = model_plan::encode(program, root)?;
    if wire != PUBLICATION_MODEL {
        return Err("typed vacancy store differs from the audited sequential model".into());
    }
    Ok(sha256(wire.as_bytes()))
}

pub(super) fn execute(
    loaded: &Loaded,
    program: &Program,
    root: usize,
    expected_contract: Option<&str>,
    mut cache: Cache,
    export_model_plan: bool,
) -> Checked<ExitCode> {
    if export_model_plan && expected_contract.is_none() {
        return export_executable(program, root, &mut cache);
    }
    let root_name = &program.functions[root].name;
    let mut closure = Vec::new();
    let mut seen = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        if seen.insert(id) {
            closure.push(id);
            pending.extend(program.functions[id].calls.iter().rev().copied());
        }
    }
    let labels: Vec<_> = (0..closure.len())
        .map(|index| format!("f{index}"))
        .collect();
    let calls: Vec<_> = closure
        .iter()
        .copied()
        .zip(labels.iter().map(String::as_str))
        .collect();
    let projection = Projection {
        calls: &calls,
        outside: OUTSIDE,
    };
    let identity = ranked_identities(program);
    let mut core = format!("{VERSION}\n");
    let mut root_contract = String::new();
    for &(id, label) in &calls {
        let function = &program.functions[id];
        let mut contract = signature(function, export_model_plan)?;
        projection.contract_with_definitions(&mut contract, label, function, Some(&identity))?;
        if id == root {
            root_contract.clone_from(&contract);
        }
        let locals = function
            .locals
            .iter()
            .map(|&ty| source_type(ty))
            .collect::<Checked<Vec<_>>>()?;
        writeln!(core, "{contract}locals {}", locals.join(" ")).unwrap();
        writeln!(
            core,
            "{}",
            projection.sequential_commands(function, &identity)?
        )
        .unwrap();
    }
    let contract_id = sha256(format!("{VERSION}\n{root_contract}").as_bytes());
    if expected_contract.is_some_and(|expected| contract_id.to_string() != expected) {
        return Err("root contract differs from the approved sequential contract digest".into());
    }

    if export_model_plan {
        return export_executable(program, root, &mut cache);
    }
    proof::verify_diagnostic(program, &mut cache)
        .map_err(|error| format!("source verification failed: {error}"))?;
    println!(
        "verified {VERSION} for {root_name}\n\
         target {TARGET}\n\
         scope source contracts over initialized scalar slices with Truss loan and effect checks\n\
         premises checked entry requirements and valid initialized views\n\
         checked-functions {}\n\
         source-sha256 {}\nlock-sha256 {}\nroot-contract-sha256 {contract_id}\ntyped-projection-sha256 {}",
        closure.len(),
        loaded.source_id,
        loaded.lock_id,
        sha256(core.as_bytes()),
    );
    Ok(ExitCode::SUCCESS)
}

fn export_executable(program: &Program, root: usize, cache: &mut Cache) -> Checked<ExitCode> {
    let wire = model_plan::encode(program, root)?;
    proof::verify_diagnostic(program, cache)
        .map_err(|error| format!("source verification failed: {error}"))?;
    std::io::stdout()
        .lock()
        .write_all(wire.as_bytes())
        .map_err(|error| error.to_string())?;
    Ok(ExitCode::SUCCESS)
}

pub(super) fn ranked_identities(program: &Program) -> impl Fn(usize, &str) -> Checked<String> + '_ {
    let definitions = RefCell::new(BTreeMap::new());
    move |binding, name| {
        let key = (binding, name.to_owned());
        if let Some(digest) = definitions.borrow().get(&key) {
            return Ok(String::clone(digest));
        }
        let definition = program
            .proof_lemmas
            .iter()
            .filter_map(|function| function.proof.ranked_definition.as_deref())
            .find(|definition| definition.binding == binding && definition.name == name)
            .ok_or("ranked definition is unavailable for source assurance")?;
        let digest = ranked_definition_id(definition)?;
        definitions.borrow_mut().insert(key, digest.clone());
        Ok(digest)
    }
}

fn ranked_definition_id(definition: &RankedDefinition) -> Checked<String> {
    let parameters = definition
        .parameters
        .iter()
        .map(|&ty| source_type(ty))
        .collect::<Checked<Vec<_>>>()?
        .join(" ");
    let result = definition
        .result
        .map(source_type)
        .transpose()?
        .unwrap_or_else(|| "integer".to_owned());
    let requirements = definition
        .requirements
        .iter()
        .map(|requirement| predicate(requirement, &[], None))
        .collect::<Checked<Vec<_>>>()?
        .join(" ");
    let rank = quantified_term(&definition.rank, None)?;
    let self_reference = |binding, name: &str| {
        if binding == definition.binding && name == definition.name {
            Ok("self".to_owned())
        } else {
            Err("ranked source assurance supports only direct self recursion".into())
        }
    };
    let body = ranked_body(&definition.body, &self_reference)?;
    Ok(sha256(
        format!(
            "truss-ranked-definition-v1\n({parameters}) -> {result}\n\
             (requires {requirements})\n(decreases {rank})\n{body}\n"
        )
        .as_bytes(),
    )
    .to_string())
}

fn ranked_body(
    expression: &RankedExpression,
    identity: &DefinitionIdentity<'_>,
) -> Checked<String> {
    match expression {
        RankedExpression::Term(term) => quantified_term(term, Some(identity)),
        RankedExpression::If(test, yes, no) => Ok(format!(
            "(if {} {} {})",
            quantified_formula(test, Some(identity))?,
            ranked_body(yes, identity)?,
            ranked_body(no, identity)?,
        )),
    }
}

fn signature(function: &Function, allow_provider: bool) -> Checked<String> {
    if (function.representation_scope.is_some() && !allow_provider)
        || function.borrowed_result.is_some()
        || function.host_io
        || !function.has_proof
        || !function.proof.no_trap
        || !function.proof.terminates
        || function.proof.ensures.is_none()
    {
        return Err(OUTSIDE.into());
    }
    let params = function.locals[..function.parameters]
        .iter()
        .map(|&ty| source_type(ty))
        .collect::<Checked<Vec<_>>>()?;
    let result = source_type(function.result)?;
    Ok(format!(
        "({}) -> {result} reads {:?} writes {:?} returns trap-free\n",
        params.join(" "),
        function.reads,
        function.proof.writes,
    ))
}

fn source_type(ty: Ty) -> Checked<String> {
    match ty {
        Ty::Unit => Ok("unit".into()),
        Ty::Bool => Ok("bool".into()),
        Ty::Unsigned(bits) => Ok(format!("u{bits}")),
        Ty::Signed(bits) => Ok(format!("i{bits}")),
        Ty::Slice { element, mutable } => {
            let element = match element {
                Element::Unsigned(bits) => format!("u{bits}"),
                Element::Signed(bits) => format!("i{bits}"),
                _ => return Err(OUTSIDE.into()),
            };
            Ok(format!(
                "slice<{element}, {}>",
                if mutable { "mut" } else { "shared" }
            ))
        }
        _ => Err(OUTSIDE.into()),
    }
}
