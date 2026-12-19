"""Runnable demo of the thin Python client (`python/granum.py`).

1. Rule 150 on an 8-cell ring (256 states):
   - `determines` passes for population at tick 4 (F^4 = I).
   - `endpoints` refutes count-only iteration with canonical spurious path
     [1, 3, 3, 3, 3] and survivors [8, 8, 8, 0, 0].
   - `refine_to_congruence` discovers the minimal predictive machine
     (9 -> 19 -> 23 -> 25 classes) and certifies deterministic congruence.
2. Static quotient-sign audit (`sufficiency`):
   - Separates a bad decoder (on {-1, 1, 2, 3}) from missing information
     (on {-1, 0, 1, 2, 3}).
"""

from __future__ import annotations

import granum


def rule150_ring(n_cells: int = 8) -> tuple[list[list[int]], list[int]]:
    step: list[list[int]] = []
    pop: list[int] = []
    for s in range(1 << n_cells):
        pop.append(s.bit_count())
        nxt = 0
        for i in range(n_cells):
            left = (s >> ((i - 1) % n_cells)) & 1
            mid = (s >> i) & 1
            right = (s >> ((i + 1) % n_cells)) & 1
            if (left ^ mid ^ right) == 1:
                nxt |= 1 << i
        step.append([nxt])
    return step, pop


def main() -> None:
    step, pop = rule150_ring(8)

    det = granum.determines("r150-det4", step, pop, [0, 0, 0, 0], pop)
    assert det["verdict"] == "pass"

    end = granum.endpoints("r150-end4", step, pop, [0, 0, 0, 0])
    assert end["verdict"] == "reject"
    witness = end["report"]["witness"]
    surv_counts = [len(s) for s in witness["survivors"]]
    assert witness["labels"] == [1, 3, 3, 3, 3]
    assert surv_counts == [8, 8, 8, 0, 0]

    min_machine = granum.refine_to_congruence(step, pop)
    assert min_machine["class_counts"] == [9, 19, 23, 25]

    print(f"Rule 150 (8-cell ring): determines@4 = {det['verdict']}")
    print(f"Rule 150 (8-cell ring): endpoints@4  = {end['verdict']}, path={witness['labels']}, survivors={surv_counts}")
    print(f"Rule 150 (8-cell ring): minimal predictive classes = {min_machine['class_counts']} (congruence verified)")

    # Quotient-sign audit: x // 2 vs "is x > 0?"
    xs_pos_domain = [-1, 1, 2, 3]
    audit_ok = granum.sufficiency(
        "sign-no-zero",
        retained=[x // 2 for x in xs_pos_domain],
        answers=[x > 0 for x in xs_pos_domain],
        candidate=[(2 * (x // 2)) > 0 for x in xs_pos_domain],
    )
    assert audit_ok["kernel"]["verdict"] == "pass"
    assert audit_ok["python_summary"]["min_unavoidable_errors"] == 0
    assert audit_ok["python_summary"]["candidate_disagreements"] == 1

    xs_with_zero = [-1, 0, 1, 2, 3]
    audit_fail = granum.sufficiency(
        "sign-with-zero",
        retained=[x // 2 for x in xs_with_zero],
        answers=[x > 0 for x in xs_with_zero],
        candidate=[(2 * (x // 2)) > 0 for x in xs_with_zero],
    )
    assert audit_fail["kernel"]["verdict"] == "reject"
    assert audit_fail["python_summary"]["min_unavoidable_errors"] == 1

    print(
        f"Quotient sign without 0: kernel={audit_ok['kernel']['verdict']}, "
        f"min_unavoidable={audit_ok['python_summary']['min_unavoidable_errors']}, "
        f"candidate_errors={audit_ok['python_summary']['candidate_disagreements']}"
    )
    print(
        f"Quotient sign with 0:    kernel={audit_fail['kernel']['verdict']}, "
        f"min_unavoidable={audit_fail['python_summary']['min_unavoidable_errors']}, "
        f"witness={audit_fail['python_summary']['witness_rows']}"
    )


if __name__ == "__main__":
    main()
