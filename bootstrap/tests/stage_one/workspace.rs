use super::*;

const CONTRACT: &str = "contract Value { function value() -> UInt8 ensures result == 7 }\n";
const PROVIDER: &str = "implementation Seven of Value { function value() -> UInt8 { 7 } }\n";
const APPLICATION: &str =
    "function main() -> UInt8 imports V = Value { if V.value() == 7 { 0 } else { 1 } }\n";

fn write_package(root: &Path, manifest: &str, source: &str) {
    fs::create_dir_all(root).unwrap();
    fs::write(root.join("package.truss"), manifest).unwrap();
    fs::write(root.join("source.truss"), source).unwrap();
}

fn workspace_command(compiler: &Path, root: &Path, action: &[&str]) -> Output {
    bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(root)
            .args(action),
    )
}

#[test]
fn both_compilers_check_direct_and_transitive_workspace_paths() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let workspace = fixture.0.join("workspace");
    let contract = workspace.join("api");
    let provider = workspace.join("providers/seven");
    let application = workspace.join("app");
    write_package(&contract, "package \"fixture/value\" {}\n", CONTRACT);
    write_package(
        &provider,
        "package \"fixture/seven\" { requires Value from path \"../../api/../api\" }\n",
        PROVIDER,
    );
    write_package(
        &application,
        "package \"app\" { requires Value from path \"../api\" bind Value to provider path \"../providers/seven\" }\n",
        APPLICATION,
    );
    fs::write(workspace.join("truss.workspace"), "# local members\n").unwrap();
    fs::write(
        workspace.join("package.tests"),
        "basic at app run tracked\n",
    )
    .unwrap();
    succeed(workspace_command(
        bootstrap,
        &provider,
        &["proof", "update"],
    ));

    let mut locked = None;
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(workspace_command(compiler, &application, &["lock"]));
        let saved = fs::read(application.join("package.dev.lock")).unwrap();
        if let Some(expected) = &locked {
            assert_eq!(expected, &saved);
        }
        locked = Some(saved);
        succeed(workspace_command(compiler, &application, &["build"]));
        succeed(workspace_command(
            compiler,
            &application,
            &["check", "--locked", "--replay-only"],
        ));
        succeed(workspace_command(
            compiler,
            &application,
            &["run", "--offline"],
        ));
        assert!(!application.join("package.lock").exists());
        succeed(workspace_command(compiler, &workspace, &["test"]));
        fs::write(
            provider.join("source.truss"),
            format!("// edited locally\n{PROVIDER}"),
        )
        .unwrap();
        assert_eq!(
            succeed(workspace_command(
                compiler,
                &workspace,
                &["test", "--affected", "--list"]
            )),
            b"basic\trun\tchanged\n"
        );
        fs::write(provider.join("source.truss"), PROVIDER).unwrap();
    }

    let relocated = fixture.0.join("relocated");
    fs::rename(&workspace, &relocated).unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(workspace_command(
            compiler,
            &relocated.join("app"),
            &["check", "--locked"],
        ));
    }
    fs::write(
        relocated.join("api/source.truss"),
        CONTRACT.replace("== 7", "== 8"),
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        let stale = workspace_command(
            compiler,
            &relocated.join("app"),
            &["check", "--replay-only"],
        );
        assert!(!stale.status.success(), "{stale:?}");
    }
    fs::write(
        relocated.join("api/package.truss"),
        "package \"fixture/value\" { requires Unused from path \"../providers/seven/../seven\" }\n",
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        let cycle = workspace_command(compiler, &relocated.join("app"), &["lock"]);
        assert!(!cycle.status.success(), "{cycle:?}");
        assert!(
            String::from_utf8_lossy(&cycle.stderr).contains("package dependency cycle"),
            "{cycle:?}"
        );
    }
}

#[test]
fn both_compilers_scope_overrides_to_the_selected_release() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let application = fixture.0.join("app");
    let manifest = "package \"app\" {\n\
        requires Value from \"fixture/value\" version \"1.0.0\"\n\
        bind Value to provider \"fixture/seven\" version \"1.0.0\"\n\
        requires Other from \"fixture/value\" version \"2.0.0\"\n\
        bind Other to provider \"fixture/seven\" version \"2.0.0\"\n}\n";
    write_package(
        &application,
        manifest,
        "function main() -> UInt8 imports V = Value, O = Other { if V.value() == 7 and O.value() == 7 { 0 } else { 1 } }\n",
    );
    write_package(
        &application.join("packages/fixture/value/1.0.0"),
        "package \"fixture/value\" {}\n",
        CONTRACT,
    );
    write_package(
        &application.join("packages/fixture/seven/1.0.0"),
        "package \"fixture/seven\" {}\n",
        PROVIDER,
    );
    write_package(
        &application.join("packages/fixture/value/2.0.0"),
        "package \"fixture/value\" {}\n",
        &CONTRACT.replace("Value", "Other"),
    );
    write_package(
        &application.join("packages/fixture/seven/2.0.0"),
        "package \"fixture/seven\" {}\n",
        &PROVIDER.replace("Value", "Other"),
    );
    let edited = fixture.0.join("edit");
    write_package(
        &edited,
        "package \"fixture/seven\" {}\n",
        &format!("// working copy\n{PROVIDER}"),
    );
    succeed(workspace_command(bootstrap, &application, &["lock"]));
    let lock = fs::read(application.join("package.lock")).unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        let option = "fixture/seven@1.0.0=../edit";
        succeed(workspace_command(
            compiler,
            &application,
            &["lock", "--override", option],
        ));
        succeed(workspace_command(
            compiler,
            &application,
            &["build", "--override", option],
        ));
        succeed(workspace_command(compiler, &application, &["run"]));
        let missing = workspace_command(
            compiler,
            &application,
            &["build", "--override", "fixture/seven@3.0.0=../edit"],
        );
        assert!(!missing.status.success(), "{missing:?}");
        let duplicate = workspace_command(
            compiler,
            &application,
            &["build", "--override", option, "--override", option],
        );
        assert!(!duplicate.status.success(), "{duplicate:?}");
        assert_eq!(fs::read(application.join("package.lock")).unwrap(), lock);
    }
    write_package(&fixture.0, "package \"fixture/value\" {}\n", CONTRACT);
    fs::write(
        fixture.0.join("truss.workspace"),
        "package fixture/seven 1.0.0 edit/../edit\npackage fixture/value 1.0.0 .\n",
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(workspace_command(
            compiler,
            &application,
            &["check", "--locked", "--offline"],
        ));
    }
    let alias = fixture.0.join("edit-link");
    std::os::unix::fs::symlink(&edited, &alias).unwrap();
    fs::write(
        fixture.0.join("truss.workspace"),
        "package fixture/seven 1.0.0 edit-link\npackage fixture/value 1.0.0 .\n",
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        let symlink = workspace_command(compiler, &application, &["check"]);
        assert!(!symlink.status.success(), "{symlink:?}");
    }
    fs::remove_file(alias).unwrap();
    fs::write(
        fixture.0.join("truss.workspace"),
        "package fixture/seven 1.0.0 edit/../edit\npackage fixture/value 1.0.0 .\n",
    )
    .unwrap();
    fs::write(
        edited.join("package.truss"),
        "package \"fixture/wrong\" {}\n",
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        let wrong = workspace_command(compiler, &application, &["check"]);
        assert!(!wrong.status.success(), "{wrong:?}");
    }
}

#[test]
fn both_compilers_resolve_first_party_paths_from_workspace_ids() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let workspace = &fixture.0;
    let contract = workspace.join("library/collections/value");
    let provider = contract.join("seven");
    let application = workspace.join("app");
    write_package(
        &contract,
        "package \"truss/collections/value\" {}\n",
        CONTRACT,
    );
    write_package(
        &provider,
        "package \"truss/collections/value/seven\" { requires Value from \"truss/collections/value\" version \"1.0.0\" }\n",
        PROVIDER,
    );
    write_package(
        &application,
        "package \"app\" {\n\
         requires Value from \"truss/collections/value\" version \"1.0.0\"\n\
         bind Value to provider \"truss/collections/value/seven\" version \"1.0.0\"\n}\n",
        APPLICATION,
    );
    let source_map = workspace.join("truss.workspace");
    let entries = "package truss/collections/value 1.0.0\n\
                   package truss/collections/value/seven 1.0.0\n";
    fs::write(&source_map, entries).unwrap();
    succeed(workspace_command(
        bootstrap,
        &provider,
        &["proof", "update"],
    ));

    let mut recorded = None;
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(workspace_command(compiler, &application, &["lock"]));
        let saved = fs::read(application.join("package.dev.lock")).unwrap();
        if let Some(expected) = &recorded {
            assert_eq!(expected, &saved);
        }
        recorded = Some(saved);
        succeed(workspace_command(
            compiler,
            &application,
            &["run", "--locked", "--offline"],
        ));
    }

    fs::write(
        &source_map,
        format!("package fixture/value 1.0.0\n{entries}"),
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        let invalid = workspace_command(compiler, &application, &["lock"]);
        assert!(!invalid.status.success(), "{invalid:?}");
    }
}
