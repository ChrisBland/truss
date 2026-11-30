use super::*;

type Edge = (u8, u8, bool);

fn expanding(edges: &[Edge]) -> bool {
    let mut graph = [[false; 8]; 8];
    for &(source, target, _) in edges {
        graph[source as usize][target as usize] = true;
    }
    for &(source, target, growing) in edges {
        if !growing {
            continue;
        }
        let mut pending = vec![target as usize];
        let mut visited = [false; 8];
        while let Some(at) = pending.pop() {
            if at == source as usize {
                return true;
            }
            if visited[at] {
                continue;
            }
            visited[at] = true;
            pending.extend((0..8).filter(|&next| graph[at][next]));
        }
    }
    false
}

fn cases() -> Vec<Vec<Edge>> {
    let mut cases = Vec::new();
    // Every three-node directed graph, with three independent growth-label
    // assignments. Include self loops, disconnected SCCs and no-edge graphs.
    for mask in 0_u16..512 {
        for label in 0..3 {
            let mut edges = Vec::new();
            for source in 0..3 {
                for target in 0..3 {
                    let bit = source * 3 + target;
                    if mask & (1 << bit) != 0 {
                        edges.push((source, target, label == 1 || label == 2 && bit % 2 == 0));
                    }
                }
            }
            cases.push(edges);
        }
    }
    // Seeded larger graphs also exercise idempotent inserts and upgrading an
    // existing non-growing edge to growing without creating a second row.
    let mut seed = 0x4a17_6d95_u32;
    for _ in 0..512 {
        let mut edges = Vec::new();
        for source in 0..6 {
            for target in 0..6 {
                seed ^= seed << 13;
                seed ^= seed >> 17;
                seed ^= seed << 5;
                if seed & 3 != 0 {
                    continue;
                }
                let growing = seed & 4 != 0;
                edges.push((source, target, growing));
                if seed & 8 != 0 {
                    edges.push((source, target, true));
                }
            }
        }
        cases.push(edges);
    }
    cases
}

const DRIVER: &str = r#"
function graph_model_case(count: UnsignedWord) -> Bool effects { host_io, read_stdin } {
    let mutable plan: [UnsignedWord; PARSER_PLAN_WORDS] = [16; PARSER_PLAN_WORDS]
    plan[12] = 64
    let mutable header: [UnsignedWord; PARSER_FUNCTION_BASE] = [0; PARSER_FUNCTION_BASE]
    let size = parser_layout_workspace(&plan, 0, 0, &mutable header)
    let mutable state = match workspace_words(size) {
        Success(owner) => owner,
        Error(_) => { return false },
    }
    defer release_storage(state)
    parser_layout_workspace(&plan, 0, 0, &mutable state);
    state[PARSER_GENERIC_TEMPLATE_COUNT] = 1
    let mutable edge: UnsignedWord = 0
    while edge < count {
        let source = UnsignedWord(read_byte())
        let target = UnsignedWord(read_byte())
        let growing = read_byte() != 0
        if generic_dependency_add(&mutable state, source, target, growing) == false { return false }
        edge = edge + 1
    }
    let valid = generic_validate_dependencies(&mutable state)
    if valid and generic_validate_dependencies(&mutable state) == false { return false }
    valid
}
function main() -> UInt8 effects { host_io, read_stdin, write_stdout } {
    let mutable count = read_byte()
    while count < 256 {
        let valid = graph_model_case(UnsignedWord(count))
        write_byte(if valid { UInt8(1) } else { UInt8(0) })
        count = read_byte()
    }
    0
}
"#;

#[test]
fn both_compilers_match_a_reference_on_exhaustive_and_seeded_dependency_graphs() {
    let fixture = Fixture::new();
    let c1 = fixture.stage_one();
    let package = fixture.0.join("graph-model-driver");
    compiler_package::copy_to(&package);
    let main = package.join("main.truss");
    let source = fs::read_to_string(&main).unwrap().replacen(
        "function main()",
        "function compiler_entry()",
        1,
    );
    fs::write(main, source + DRIVER).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let graphs = cases();
    let mut input = Vec::new();
    let mut expected = Vec::new();
    for graph in graphs {
        input.push(u8::try_from(graph.len()).unwrap());
        for &(source, target, growing) in &graph {
            input.extend([source, target, u8::from(growing)]);
        }
        expected.push(u8::from(!expanding(&graph)));
    }
    let input_path = fixture.0.join("graphs");
    fs::write(&input_path, input).unwrap();
    for (label, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", c1.as_path()),
    ] {
        let executable = fixture.0.join(label);
        // Each build recompiles the compiler package with the graph driver.
        succeed(bounded_output_for(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&executable),
            std::time::Duration::from_secs(60),
        ));
        let actual = succeed(bounded_output(
            Command::new(executable).stdin(File::open(&input_path).unwrap()),
        ));
        assert_eq!(actual.len(), expected.len());
        for (index, (actual, expected)) in actual.into_iter().zip(&expected).enumerate() {
            assert_eq!(actual, *expected, "{label}: dependency graph {index}");
        }
    }
}
