//! `granum_check`: judge one versioned JSON claim (`spec: "0.5"`)
//! with `granum_kernel` and print exactly one line of JSON.
//!
//! Usage: `granum_check [FILE|-]` (reads from stdin when FILE is absent or `-`).
//! Enforces a 16 MiB input byte budget (`skip`, exit 3) before parsing.
//! Exit codes:
//! - 0: judged (`pass`, `reject`, or `undetermined`)
//! - 2: unparseable input or `format_error`
//! - 3: `skip` (unsupported spec/method or work/size limit reached)
//! - 4: `internal_error` (unexpected checker panic)
#![forbid(unsafe_code)]
#![allow(clippy::print_stdout)]

use std::io::Read;
use std::panic::{catch_unwind, AssertUnwindSafe};

use granum_kernel::checker::{judge_with_report, Out};

const USAGE: &str = "usage: granum_check [FILE|-]   (reads one JSON claim from FILE or stdin)";
const MAX_INPUT_BYTES: u64 = 16 * 1024 * 1024;

fn read_bounded<R: Read>(reader: R, label: &str) -> Result<String, Out> {
    let mut buf = Vec::new();
    let cap = MAX_INPUT_BYTES.saturating_add(1);
    match reader.take(cap).read_to_end(&mut buf) {
        Ok(_) => {}
        Err(e) => return Err(Out::new("format_error", format!("cannot read {label}: {e}"))),
    }
    if u64::try_from(buf.len()).unwrap_or(u64::MAX) > MAX_INPUT_BYTES {
        return Err(Out::new(
            "skip",
            format!("input exceeds CLI size limit of {MAX_INPUT_BYTES} bytes"),
        ));
    }
    String::from_utf8(buf)
        .map_err(|e| Out::new("format_error", format!("{label} is not valid UTF-8: {e}")))
}

fn run() -> Out {
    let mut file: Option<String> = None;
    for a in std::env::args().skip(1) {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                std::process::exit(0);
            }
            _ if a.starts_with('-') && a != "-" => {
                return Out::new("format_error", format!("unknown option {a:?}; {USAGE}"));
            }
            _ if file.is_none() => file = Some(a),
            _ => return Out::new("format_error", format!("unexpected argument {a:?}; {USAGE}")),
        }
    }
    let text = match file.as_deref() {
        None | Some("-") => match read_bounded(std::io::stdin(), "stdin") {
            Ok(s) => s,
            Err(o) => return o,
        },
        Some(p) => match std::fs::File::open(p) {
            Ok(f) => match read_bounded(f, p) {
                Ok(s) => s,
                Err(o) => return o,
            },
            Err(e) => return Out::new("format_error", format!("cannot read {p}: {e}")),
        },
    };
    judge_with_report(&text).0
}

fn main() {
    let o = catch_unwind(AssertUnwindSafe(run)).unwrap_or_else(|_| {
        Out::new("internal_error", "unexpected internal panic at CLI boundary")
    });
    println!("{}", o.line());
    std::process::exit(o.exit_code());
}
