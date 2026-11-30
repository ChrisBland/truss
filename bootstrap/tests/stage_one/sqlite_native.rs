use super::*;

#[test]
fn both_compilers_link_and_check_the_sqlite_statement_lifecycle() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let lifecycle = sqlite_host_report(
        &fixture,
        &stage_one,
        "native/tests/prepare-lifecycle",
        "sqlite-prepare-lifecycle",
    );
    for expected in [
        "verified 4 linked host ABI adapters",
        "resolved 6 import sites in the bound call graph",
        "darwin.libsqlite3.sqlite3_open_v2.memory-database.v1",
        "darwin.libsqlite3.sqlite3_prepare_v2.single-statement-span.v1",
        "darwin.libsqlite3.sqlite3_finalize.owned-statement.v1",
        "darwin.libsqlite3.sqlite3_close_v2.owned-database.v1",
    ] {
        assert!(lifecycle.contains(expected), "{lifecycle}");
    }

    let query = sqlite_host_report(
        &fixture,
        &stage_one,
        "query/tests/bind-and-read",
        "sqlite-bind-and-read",
    );
    for expected in [
        "verified 17 linked host ABI adapters",
        "resolved 24 import sites in the bound call graph",
        "darwin.libsqlite3.sqlite3_open.path-database.v1",
        "darwin.libsqlite3.sqlite3_bind_text64.copied-utf8-span.v1",
        "darwin.libsqlite3.sqlite3_bind_blob64.copied-byte-span.v1",
        "darwin.libsqlite3.sqlite3_column_bytes.column-length.v1",
        "darwin.libsqlite3.sqlite3_step.statement-progress.v1",
    ] {
        assert!(query.contains(expected), "{query}");
    }
}

#[test]
fn both_compilers_replay_sqlite_cleanup_around_an_opaque_storage_owner() {
    sqlite_owner_proof(
        "sqlite-cleanup",
        &[("\"sqlite_close\"", "\"sqlite_step\"")],
        false,
    );
}

#[test]
fn both_compilers_replay_sqlite_prepare_around_an_opaque_storage_owner() {
    sqlite_owner_proof(
        "sqlite-prepare",
        &[
            ("prepare_native(current.database, sql)", "clock_native(0)"),
            (
                "if statement == 0 { return RejectedOwner(Owner { sessions: sessions }) }",
                "",
            ),
        ],
        false,
    );
}

#[test]
fn both_compilers_replay_sqlite_prepare_then_initialize_an_opaque_storage_owner() {
    sqlite_owner_proof(
        "sqlite-initialize",
        &[
            (
                "sessions.len != 0 or sessions.capacity == 0",
                "sessions.len != 0",
            ),
            (
                "statement: statement, parameters: parameters",
                "statement: 0, parameters: parameters",
            ),
            ("if destination.len == 0 { return false }", ""),
        ],
        true,
    );
}

#[test]
fn both_compilers_replay_sqlite_scoped_host_word_cache() {
    sqlite_provider_claims(&[
        (
            "capture_row(current.statement, &mutable row)",
            "capture_row(current.statement, &mutable row[0..1])",
        ),
        (
            "count > COLUMN_LIMIT or destination.len < CACHED_ROW_WORDS",
            "count > COLUMN_LIMIT",
        ),
    ]);
}

#[test]
fn both_compilers_replay_sqlite_file_owner_construction() {
    sqlite_provider_claims(&[
        ("\"sqlite_open_memory\"", "\"wall_clock_seconds\""),
        (
            "if destination.len < CACHED_COLUMN_WORDS { return false }",
            "",
        ),
    ]);
}

fn sqlite_provider_claims(mutations: &[(&str, &str)]) {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/database/sqlite/system");
    let package = fixture.0.join("sqlite-shared-provider");
    compiler_package::copy_published_package(&source, &package, Some("macos"));
    compiler_package::copy_dependencies(&package);
    sqlite_proof_claims(
        &package,
        "macos/darwin_sqlite.truss",
        [bootstrap, stage_one.as_path()],
        mutations,
        false,
    );
}

fn sqlite_owner_proof(name: &str, mutations: &[(&str, &str)], native_client: bool) {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/fixtures/package-proof-{name}"));
    let package = fixture.0.join(name);
    let (variant, provider_file) = if native_client {
        (Some("macos"), "macos/provider.truss")
    } else {
        (None, "provider.truss")
    };
    let contract = Path::new("packages/test").join(name).join("1.0.0");
    compiler_package::copy_published_package(&source, &package, variant);
    fs::create_dir_all(package.join(&contract)).unwrap();
    for file in ["package.truss", "package.proof", "contract.truss"] {
        let file = contract.join(file);
        fs::copy(source.join(&file), package.join(file)).unwrap();
    }
    sqlite_proof_claims(
        &package,
        provider_file,
        [bootstrap, stage_one.as_path()],
        mutations,
        true,
    );

    if native_client {
        let client = fixture.0.join("client");
        let client_contract = client.join(&contract);
        let client_provider = client
            .join("packages/test")
            .join(name)
            .join("native")
            .join("1.0.0");
        fs::create_dir_all(&client_contract).unwrap();
        fs::create_dir_all(&client_provider).unwrap();
        for file in ["package.truss", "package.lock", "main.truss"] {
            fs::copy(source.join("client").join(file), client.join(file)).unwrap();
        }
        for file in ["package.truss", "package.proof", "contract.truss"] {
            fs::copy(
                package.join(&contract).join(file),
                client_contract.join(file),
            )
            .unwrap();
        }
        compiler_package::copy_published_package(&package, &client_provider, variant);
        let image = client
            .join("build/aarch64-apple-darwin/test")
            .join(name)
            .join("client");
        for compiler in [bootstrap, stage_one.as_path()] {
            let invoke = |args: &[&str]| {
                bounded_output(
                    Command::new(compiler)
                        .env("PATH", "/nonexistent")
                        .current_dir(&client)
                        .args(args),
                )
            };
            succeed(invoke(&["build", "--offline"]));
            succeed(invoke(&["check", "--replay-only"]));
            succeed(bounded_output(&mut Command::new(&image)));
            if compiler == bootstrap {
                fs::remove_file(&image).unwrap();
            }
        }
        let report = String::from_utf8(succeed(provider_cli(
            &client,
            "verify",
            &[
                OsStr::new("--host"),
                OsStr::new("--image"),
                image.as_os_str(),
            ],
        )))
        .unwrap();
        for identity in [
            "darwin.libsqlite3.sqlite3_open_v2.memory-database.v1",
            "darwin.libsqlite3.sqlite3_prepare_v2.single-statement-span.v1",
            "darwin.libsqlite3.sqlite3_bind_parameter_count.parameter-count.v1",
            "darwin.libsqlite3.sqlite3_step.statement-progress.v1",
            "darwin.libsqlite3.sqlite3_column_type.column-kind.v1",
            "darwin.libsqlite3.sqlite3_column_int64.integer-value.v1",
            "darwin.libsqlite3.sqlite3_finalize.owned-statement.v1",
            "darwin.libsqlite3.sqlite3_close_v2.owned-database.v1",
        ] {
            assert!(report.contains(identity), "{report}");
        }
    }
}

fn sqlite_proof_claims(
    package: &Path,
    provider_file: &str,
    compilers: [&Path; 2],
    mutations: &[(&str, &str)],
    require_same_bytes: bool,
) {
    let provider = package.join(provider_file);
    let proof = provider.with_file_name("package.proof");
    let approved = fs::read(&proof).unwrap();
    let original = fs::read_to_string(&provider).unwrap();
    for compiler in compilers {
        let invoke = |tool: &Path, operation: &str| {
            bounded_output(
                Command::new(tool)
                    .env("PATH", "/nonexistent")
                    .current_dir(package)
                    .args(["proof", operation]),
            )
        };
        succeed(invoke(compiler, "check"));
        fs::remove_file(&proof).unwrap();
        succeed(invoke(compiler, "update"));
        let generated = fs::read(&proof).unwrap();
        if require_same_bytes {
            assert_eq!(generated, approved);
        } else {
            // The wide cache has alternative witnesses for two cell bounds.
            for replay in compilers {
                succeed(invoke(replay, "check"));
            }
        }

        for &(before, after) in mutations {
            let changed = original.replace(before, after);
            assert_ne!(original, changed);
            fs::write(&provider, &changed).unwrap();
            assert_rejected(&invoke(compiler, "check"), &["package.proof"]);
            assert_rejected(&invoke(compiler, "update"), &["package.proof"]);
            assert_eq!(fs::read(&proof).unwrap(), generated);
        }
        fs::write(&provider, &original).unwrap();
        fs::write(&proof, &approved).unwrap();
    }
}

fn sqlite_host_report(
    fixture: &Fixture,
    stage_one: &Path,
    relative_source: &str,
    binary: &str,
) -> String {
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../library/database/sqlite")
        .join(relative_source);
    let package = fixture.0.join(binary);
    fs::create_dir(&package).unwrap();
    for file in ["package.truss", "package.lock", "main.truss"] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    compiler_package::copy_dependencies(&package);
    let image = package.join("build/aarch64-apple-darwin").join(binary);

    for compiler in [bootstrap, stage_one] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(invoke(&["build", "--offline"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));
    }

    String::from_utf8(succeed(provider_cli(
        &package,
        "verify",
        &[
            OsStr::new("--host"),
            OsStr::new("--image"),
            image.as_os_str(),
        ],
    )))
    .unwrap()
}
