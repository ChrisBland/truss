//! Shared subprocess and compiler-rejection checks for integration fixtures.

use std::{
    io::{self, Read},
    process::{Child, Command, Output, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

#[cfg(unix)]
use std::os::unix::process::CommandExt;

const DEFAULT_TIMEOUT: Duration = Duration::from_secs(30);

#[track_caller]
pub fn bounded_output(command: &mut Command) -> Output {
    bounded_output_for(command, DEFAULT_TIMEOUT)
}

#[track_caller]
pub fn bounded_output_for(command: &mut Command, timeout: Duration) -> Output {
    let description = format!("{command:?}");
    output_with_timeout(command, timeout).unwrap_or_else(|error| panic!("{description}: {error}"))
}

fn terminate(child: &mut Child) -> io::Result<()> {
    // Each fixture gets its own process group. A compiler can spawn a program
    // that inherits its pipes, so killing only the immediate child is not
    // sufficient to unblock the readers. This is a test-runner dependency;
    // compiled Truss programs do not need an external kill executable.
    #[cfg(unix)]
    {
        let _ = Command::new("/bin/kill")
            .args(["-KILL", "--", &format!("-{}", child.id())])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    let _ = child.kill();
    child.wait().map(|_| ())
}

pub fn output_with_timeout(command: &mut Command, timeout: Duration) -> io::Result<Output> {
    #[cfg(unix)]
    command.process_group(0);
    let mut child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let (send, receive) = mpsc::channel();
    let mut readers = Vec::new();
    for (index, mut pipe) in [
        Box::new(child.stdout.take().unwrap()) as Box<dyn Read + Send>,
        Box::new(child.stderr.take().unwrap()) as Box<dyn Read + Send>,
    ]
    .into_iter()
    .enumerate()
    {
        let send = send.clone();
        readers.push(thread::spawn(move || {
            let mut bytes = Vec::new();
            let result = pipe.read_to_end(&mut bytes).map(|_| bytes);
            let _ = send.send((index, result));
        }));
    }
    drop(send);

    let deadline = Instant::now() + timeout;
    let mut status = None;
    let mut streams = [None, None];
    loop {
        while let Ok((index, result)) = receive.try_recv() {
            streams[index] = Some(result);
        }
        if status.is_none() {
            status = match child.try_wait() {
                Ok(status) => status,
                Err(error) => {
                    let _ = terminate(&mut child);
                    return Err(error);
                }
            };
        }
        if let Some(status) = status
            && streams.iter().all(Option::is_some)
        {
            for reader in readers {
                reader
                    .join()
                    .map_err(|_| io::Error::other("subprocess output reader panicked"))?;
            }
            let [stdout, stderr] = streams;
            return Ok(Output {
                status,
                stdout: stdout.unwrap()?,
                stderr: stderr.unwrap()?,
            });
        }
        if Instant::now() >= deadline {
            terminate(&mut child)?;
            // Group termination closes inherited pipes. Bound this cleanup as
            // well, so a detached writer cannot hang the entire test suite.
            let cleanup = Instant::now() + Duration::from_secs(1);
            while streams.iter().any(Option::is_none) {
                let remaining = cleanup.saturating_duration_since(Instant::now());
                match receive.recv_timeout(remaining) {
                    Ok((index, result)) => streams[index] = Some(result),
                    Err(_) => break,
                }
            }
            if streams.iter().any(Option::is_none) {
                return Err(io::Error::other(
                    "subprocess output pipes remained open after timeout cleanup",
                ));
            }
            let diagnostic = streams[1]
                .as_ref()
                .and_then(|result| result.as_ref().ok())
                .map(|bytes| String::from_utf8_lossy(bytes).into_owned())
                .unwrap_or_default();
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("subprocess exceeded {timeout:?}; stderr: {diagnostic}"),
            ));
        }
        thread::sleep(Duration::from_millis(5));
    }
}

#[track_caller]
pub fn assert_rejected(output: &Output, expected: &[&str]) {
    // Rust uses exit 101 for an uncaught panic; that is not a source rejection.
    assert!(
        output
            .status
            .code()
            .is_some_and(|code| code != 0 && code != 101),
        "compiler must reject normally rather than succeed or crash: {output:?}"
    );
    assert!(
        output.stdout.is_empty(),
        "compiler rejection published unexpected output: {output:?}"
    );
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(
        !diagnostic.trim().is_empty(),
        "compiler rejection must explain the failure: {output:?}"
    );
    assert!(
        expected.is_empty() || expected.iter().any(|message| diagnostic.contains(message)),
        "expected one of {expected:?}, got {diagnostic}"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn fixture(mode: &str) -> Command {
        let mut command = Command::new(std::env::current_exe().unwrap());
        command
            .args([
                "--exact",
                "process_support::tests::subprocess_fixture",
                "--ignored",
                "--nocapture",
            ])
            .env("TRUSS_PROCESS_TEST_MODE", mode);
        command
    }

    #[test]
    #[ignore = "invoked only by the shared subprocess helper tests"]
    // The descendant fixture deliberately exits without waiting: the outer
    // timeout helper must terminate the inherited-pipe process group.
    #[allow(clippy::zombie_processes)]
    fn subprocess_fixture() {
        match std::env::var("TRUSS_PROCESS_TEST_MODE").unwrap().as_str() {
            "output" => {
                std::io::stdout()
                    .write_all(&vec![b'o'; 512 * 1024])
                    .unwrap();
                std::io::stderr()
                    .write_all(&vec![b'e'; 512 * 1024])
                    .unwrap();
            }
            "sleep" => thread::sleep(Duration::from_secs(30)),
            "panic" => panic!("deliberate test compiler panic"),
            "descendant" => {
                fixture("sleep")
                    .stdout(Stdio::inherit())
                    .stderr(Stdio::inherit())
                    .spawn()
                    .unwrap();
            }
            mode => panic!("unknown subprocess test mode {mode}"),
        }
    }

    #[test]
    fn drains_output_larger_than_both_pipe_buffers() {
        let output = output_with_timeout(&mut fixture("output"), Duration::from_secs(5)).unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stdout.len() >= 512 * 1024);
        assert!(output.stderr.len() >= 512 * 1024);
    }

    #[test]
    fn timeouts_reap_children_and_close_descendant_pipes() {
        for mode in ["sleep", "descendant"] {
            let started = Instant::now();
            let error =
                output_with_timeout(&mut fixture(mode), Duration::from_millis(100)).unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::TimedOut);
            assert!(started.elapsed() < Duration::from_secs(3));
        }
    }

    #[test]
    #[cfg(unix)]
    fn a_compiler_crash_is_not_an_expected_rejection() {
        use std::os::unix::process::ExitStatusExt;
        let output = Output {
            status: std::process::ExitStatus::from_raw(11),
            stdout: vec![],
            stderr: b"truss: invalid source".to_vec(),
        };
        assert!(std::panic::catch_unwind(|| assert_rejected(&output, &[])).is_err());
        let panicked = output_with_timeout(&mut fixture("panic"), Duration::from_secs(5)).unwrap();
        assert_eq!(panicked.status.code(), Some(101));
        assert!(std::panic::catch_unwind(|| assert_rejected(&panicked, &[])).is_err());
    }
}
