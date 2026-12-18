# granum_check — judge one claim with granum_kernel (v0.3.1)

`granum_check` reads **one** suite entry (a JSON object of the same shape as one item of
`entries` or `format_tests` in `tests/wildberger_suite.json` or
`tests/causal_sets/causal_set_suite.json`). It judges the entry with the same code the
conformance harness uses and prints **exactly one line** of JSON to stdout. The judging
code is not reimplemented: both the CLI binary and the conformance test harnesses call the
shared `granum_kernel::checker` module (`src/checker/`).

It always uses v0.2 semantics for the v0.1/v0.2 suite methods. Claims whose `check.method` is `symmetry`, `transport`, or `abstraction` (or a `reject` wrapper around one) are judged by the v0.3 checker; see `KERNEL_SPEC_v0.3.md` and `schemas/granum_v0.3.schema.json`. `GRANUM_SPEC` is forced to `0.2`, whatever the environment says.

## Build and run

```sh
cd rust && cargo build --release
./target/release/granum_check claim.json           # from a file
./target/release/granum_check < claim.json         # from stdin (or FILE = -)
./target/release/granum_check --suite causal claim.json
```

`--suite wildberger|causal` picks the runner. If you leave it out, the binary routes strictly
from the semantic `check` payload (never from non-semantic metadata such as `area`, `source`,
`id`, or `title`), dispatching causal-set methods and order/poset constructs to the causal
runner and everything else to the algebra runner. The guess is right for every entry in both live
suites, but a GUI should pass `--suite` when it knows which suite the entry came from.

## Output (one line)

```json
{"verdict":"pass|reject|undetermined|skip|format_error|internal_error",
 "tag":"<kernel error tag, e.g. KindMismatch, CertificateInvalid[trans], EstimateAsExact[undetermined]> | null",
 "path":"<A1 constructor path of a KindMismatch, e.g. order.R> | null",
 "reason":"<short plain-English explanation>",
 "matches_expected":true|false|null,
 "expected":"<the entry's expect_error[expect_detail] or 'FormatError: <text>'> | null",
 "partial":true|false,
 "id":"<entry id> | null",
 "suite":"wildberger|causal|null",
 "kernel":"granum v0.3.1"}
```

(The output is a single line. It is wrapped here only to make it readable.)

| verdict | meaning | exit |
|---|---|---|
| `pass` | the kernel verified the claim exactly (for a `reject` entry: the inner claim was *accepted*) | 0 |
| `reject` | the kernel raised an error (`tag`), or its exact result differs from the claim (`tag` null) | 0 |
| `undetermined` | the kernel raised `EstimateAsExact[undetermined]` (ADDENDUM A4.5) | 0 |
| `skip` | the kernel does not support the claim (Box[w], width > 128, pdiv_exact/coeff/spr/fct, …). `partial:true` means only the numeric parts were checked (KD-07) | 3 |
| `format_error` | the input is not valid JSON, is not an object, or the entry is malformed (envelope, closed objects, v0.2 shape rules, missing fields) | 2 |
| `internal_error` | unexpected internal checker panic caught at the top-level boundary | 4 |

For a `method: "reject"` entry, `verdict`/`tag` show what the kernel actually concluded about
the **inner** claim, and `matches_expected` shows whether that conclusion is the one the entry
expects (same test as the harness: code, `expect_detail`, `expect_at_step`,
`expect_counterexample`). For a `format_tests` item, `matches_expected` shows whether the
harness counts the refusal as correct. For an ordinary claim with no stated expectation,
`matches_expected` is `null`.

## Examples (real output)

Pass (Wildberger RT-01):

```sh
$ python3 -c "import json;print(json.dumps(json.load(open('../tests/wildberger_suite.json'))['entries'][0]))" | target/release/granum_check
{"verdict":"pass","tag":null,"path":null,"reason":"claim verified exactly by the kernel","matches_expected":null,"expected":null,"partial":false,"id":"RT-01","suite":"wildberger","kernel":"granum v0.3.1"}
$ echo $?
0
```

Reject (Wildberger `RJ-18`, Blue quadrance plus red quadrance is a KindMismatch):

```sh
$ python3 -c "import json;print(json.dumps([e for e in json.load(open('../tests/wildberger_suite.json'))['entries'] if e['id']=='RJ-18'][0]))" | target/release/granum_check
{"verdict":"reject","tag":"KindMismatch","path":null,"reason":"kernel rejected the claim: KindMismatch: add: kind QuadB vs QuadR","matches_expected":true,"expected":"KindMismatch","partial":false,"id":"RJ-18","suite":"wildberger","kernel":"granum v0.3.1"}
$ echo $?
0
```

Pass (v0.3 toggleable space preset: `minkowski_1_1` with mixed `tick`/`px` grains and a rational Lorentz boost):

```sh
$ printf '%s\n' '{"kind":"exact","check":{"method":"symmetry","space":{"preset":"minkowski_1_1","time_grain":"tick","space_grain":"px"},"site":0,"kind":"rational","generators":[[["5/4@1","3/4@tick/px"],["3/4@px/tick","5/4@1"]]],"expect":{"regrain_factor":4}}}' | target/release/granum_check
{"verdict":"pass","tag":null,"path":null,"reason":"claim verified exactly by the kernel","matches_expected":null,"expected":null,"partial":false,"id":null,"suite":"wildberger","kernel":"granum v0.3.1"}
$ echo $?
0
```

Pass (v0.3 replicated space preset: 2-site `euclidean_2d` loop with non-trivial 90° discrete holonomy):

```sh
$ printf '%s\n' '{"kind":"exact","check":{"method":"transport","space":{"preset":"euclidean_2d","grain":"px","sites":2},"edges":[{"from":0,"to":1,"map":[["1@1",0],[0,"1@1"]]},{"from":1,"to":0,"map":[[0,"-1@1"],["1@1",0]]}],"expect":{"flat_loop":false,"holonomy":[[0,"-1@1"],["1@1",0]]}}}' | target/release/granum_check
{"verdict":"pass","tag":null,"path":null,"reason":"claim verified exactly by the kernel","matches_expected":null,"expected":null,"partial":false,"id":null,"suite":"wildberger","kernel":"granum v0.3.1"}
$ echo $?
0
```
