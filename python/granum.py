"""Thin, stdlib-only convenience client for `granum_check` (`spec: "0.5"`).

This module is completely decoupled from the Rust crate and can be removed
without affecting `granum_kernel` or `granum_check`.

Trust boundary:
- All verification happens inside the compiled Rust `granum_check` executable.
- Any Python-side label encoding, iteration, or summary counts (returned under
  `python_summary`) are convenience helpers outside the trusted kernel.
"""

from __future__ import annotations

from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
from typing import Any, Iterable, Sequence

SPEC_VERSION = "0.5"


class GranumError(RuntimeError):
    """Raised when `granum_check` cannot be run or refuses a request."""


def find_cli(cli: str | Path | None = None) -> str:
    """Locate the `granum_check` binary."""
    if cli is not None:
        p = Path(cli)
        if p.is_file():
            return str(p)
        raise GranumError(f"granum_check binary not found at {p}")

    env = os.environ.get("GRANUM_CHECK")
    if env and Path(env).is_file():
        return env

    repo_root = Path(__file__).resolve().parent.parent
    for candidate in (
        repo_root / "rust/target/release/granum_check",
        repo_root / "rust/target/release/granum_check.exe",
        repo_root / "rust/target/debug/granum_check",
        repo_root / "rust/target/debug/granum_check.exe",
    ):
        if candidate.is_file():
            return str(candidate)

    found = shutil.which("granum_check")
    if found:
        return found

    raise GranumError(
        "granum_check binary not found. Build it with "
        "`cargo build --release --manifest-path rust/Cargo.toml --bin granum_check` "
        "or set GRANUM_CHECK."
    )


def encode_labels(items: Iterable[Any]) -> tuple[list[int], list[Any]]:
    """Assign dense integers 0..k-1 in order of first appearance."""
    table: dict[Any, int] = {}
    ids = [table.setdefault(item, len(table)) for item in items]
    return ids, list(table.keys())


def check(
    claim_id: str,
    check_obj: dict[str, Any],
    *,
    cli: str | Path | None = None,
    timeout: float = 30.0,
) -> tuple[int, dict[str, Any]]:
    """Send one strict `{id, spec: '0.5', check}` request to `granum_check`.

    Returns `(exit_code, reply_dict)` using Python's exact integer JSON parser.
    """
    binary = find_cli(cli)
    req = {"id": claim_id, "spec": SPEC_VERSION, "check": check_obj}
    proc = subprocess.run(
        [binary],
        input=json.dumps(req, separators=(",", ":")),
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if not proc.stdout.strip():
        raise GranumError(f"granum_check produced empty stdout (stderr: {proc.stderr.strip()})")
    return proc.returncode, json.loads(proc.stdout)


def determines(
    claim_id: str,
    step: Sequence[Sequence[int]],
    map_labels: Sequence[int],
    inputs: Sequence[int],
    observe: Sequence[int],
    *,
    cli: str | Path | None = None,
) -> dict[str, Any]:
    """Run `method: "determines"` and return the full `granum_check` reply."""
    code, reply = check(
        claim_id,
        {
            "method": "determines",
            "step": [list(row) for row in step],
            "map": list(map_labels),
            "inputs": list(inputs),
            "observe": list(observe),
        },
        cli=cli,
    )
    if code != 0 or reply.get("tag") is not None:
        raise GranumError(f"{claim_id} did not settle cleanly: {reply}")
    return reply


def endpoints(
    claim_id: str,
    step: Sequence[Sequence[int]],
    map_labels: Sequence[int],
    inputs: Sequence[int],
    *,
    cli: str | Path | None = None,
) -> dict[str, Any]:
    """Run `method: "endpoints"` and return the full `granum_check` reply."""
    code, reply = check(
        claim_id,
        {
            "method": "endpoints",
            "step": [list(row) for row in step],
            "map": list(map_labels),
            "inputs": list(inputs),
        },
        cli=cli,
    )
    if code != 0 or reply.get("tag") is not None:
        raise GranumError(f"{claim_id} did not settle cleanly: {reply}")
    return reply


def sufficiency(
    claim_id: str,
    retained: Sequence[Any],
    answers: Sequence[Any],
    *,
    candidate: Sequence[Any] | None = None,
    cli: str | Path | None = None,
) -> dict[str, Any]:
    """Audit static tabular sufficiency (`retained -> answers`) via `determines`.

    Separates kernel-verified output (`kernel`) from Python-computed diagnostics
    (`python_summary`, including singleton and minimum unavoidable error counts).
    """
    n = len(retained)
    if n == 0 or len(answers) != n:
        raise ValueError("retained and answers must be non-empty sequences of equal length")
    if candidate is not None and len(candidate) != n:
        raise ValueError("candidate must have the same length as retained")

    labels, retained_palette = encode_labels(retained)
    obs_ids, answer_palette = encode_labels(answers)
    identity_step = [[i] for i in range(n)]
    reply = determines(claim_id, identity_step, labels, [], obs_ids, cli=cli)

    buckets: dict[int, Counter[int]] = {}
    for lbl, ans in zip(labels, obs_ids):
        buckets.setdefault(lbl, Counter())[ans] += 1

    singletons = sum(1 for c in buckets.values() if sum(c.values()) == 1)
    conflicts = sum(1 for c in buckets.values() if len(c) > 1)
    min_unavoidable = sum(sum(c.values()) - max(c.values()) for c in buckets.values())

    witness_rows = None
    w = reply["report"]["witness"]
    if w is not None:
        witness_rows = [
            {
                "index": idx,
                "retained": retained[idx],
                "answer": answers[idx],
                **({"candidate": candidate[idx]} if candidate is not None else {}),
            }
            for idx in w["states"]
        ]

    summary: dict[str, Any] = {
        "rows": n,
        "distinct_labels": len(retained_palette),
        "singletons": singletons,
        "conflicting_labels": conflicts,
        "min_unavoidable_errors": min_unavoidable,
        "witness_rows": witness_rows,
        "answer_palette": answer_palette,
    }
    if candidate is not None:
        summary["candidate_disagreements"] = sum(
            1 for c_val, a_val in zip(candidate, answers) if c_val != a_val
        )

    return {"kernel": reply, "python_summary": summary}


def refine_to_congruence(
    step: Sequence[Sequence[int]],
    initial_labels: Sequence[int],
    *,
    max_rounds: int = 64,
    cli: str | Path | None = None,
) -> dict[str, Any]:
    """Iteratively split `initial_labels` via 1-step `determines` until stable,
    then verify the resulting deterministic quotient with `abstraction: congruence`.

    Works on single-input (`m = 1`) deterministic machines.
    """
    n = len(step)
    if n == 0 or any(len(row) != 1 for row in step):
        raise ValueError("refine_to_congruence expects a non-empty single-input step table")

    labels = list(initial_labels)
    class_counts = [max(labels) + 1]
    for rnd in range(max_rounds):
        reply = determines(f"refine-{rnd}", step, labels, [0], labels, cli=cli)
        rep = reply["report"]
        if rep["holds"]:
            break
        labels = rep["refinement"]
        class_counts.append(max(labels) + 1)
    else:
        raise GranumError(f"refinement did not stabilize within {max_rounds} rounds")

    k = max(labels) + 1
    code, cong_reply = check(
        "refine-congruence",
        {
            "method": "abstraction",
            "projection": {"codomain": k, "map": labels, "mode": "recoverable"},
            "target": {"kind": "congruence", "step": [list(row) for row in step]},
        },
        cli=cli,
    )
    if code != 0 or cong_reply.get("verdict") != "pass":
        raise GranumError(f"congruence verification failed: {cong_reply}")

    return {
        "class_counts": class_counts,
        "final_labels": labels,
        "congruence_reply": cong_reply,
    }
