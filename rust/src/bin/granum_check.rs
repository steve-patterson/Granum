//! `granum_check`: judge one versioned JSON claim (`spec: "0.4" | "0.5"`)
//! with `granum_kernel` and print exactly one line of JSON.
//!
//! Usage: `granum_check [FILE|-]` (reads from stdin when FILE is absent or `-`).
//! Exit codes:
//! - 0: judged (`pass`, `reject`, or `undetermined`)
//! - 2: unparseable input or `format_error`
//! - 3: `skip` (unsupported spec/method or work limit reached)
//! - 4: `internal_error` (unexpected checker panic)
#![forbid(unsafe_code)]
#![allow(clippy::print_stdout)]

use std::io::Read;

use granum_kernel::checker::{judge_with_report, Out};

const USAGE: &str = "usage: granum_check [FILE|-]   (reads one JSON claim from FILE or stdin)";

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
        None | Some("-") => {
            let mut s = String::new();
            match std::io::stdin().read_to_string(&mut s) {
                Ok(_) => s,
                Err(e) => return Out::new("format_error", format!("cannot read stdin: {e}")),
            }
        }
        Some(p) => match std::fs::read_to_string(p) {
            Ok(s) => s,
            Err(e) => return Out::new("format_error", format!("cannot read {p}: {e}")),
        },
    };
    judge_with_report(&text).0
}

fn main() {
    let o = run();
    println!("{}", o.line());
    std::process::exit(o.exit_code());
}
