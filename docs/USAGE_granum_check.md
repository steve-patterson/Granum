# `granum_check` — Single-Claim CLI Verifier (`v0.5.1`)

`granum_check` reads **one** JSON claim from a file or stdin (up to `16 MiB`), verifies it with `granum_kernel::checker`, and prints **exactly one line** of JSON to stdout.

## Build and Run

```sh
# From the repository root:
cargo build --release --manifest-path rust/Cargo.toml --bin granum_check

./rust/target/release/granum_check examples/rule150_determines.json
./rust/target/release/granum_check examples/rule150_endpoints.json
./rust/target/release/granum_check < claim.json
./rust/target/release/granum_check - < claim.json
```

## Input Envelope

Every claim must be a strict RFC 8259 JSON object (no duplicate keys, no float tokens) with **exactly three top-level keys**:

```json
{
  "id": "<non-empty string>",
  "spec": "0.5",
  "check": { "method": "...", ... }
}
```

- **Supported `spec: "0.5"` methods (12):** `determines`, `endpoints`, `commutes`, `direct_support`, `truncate`, `rescale`, `symmetry`, `transport`, `abstraction`, `estimate`, `order`, `chromo`.
- Full closed schema: [schemas/granum.schema.json](../schemas/granum.schema.json).

## Output (One Line)

```json
{
  "id": "<claim id | null>",
  "partial": false,
  "verdict": "pass|reject|undetermined|skip|format_error|internal_error",
  "tag": "<kernel ErrorCode tag | null>",
  "reason": "<concise explanation>",
  "report": { ... } | null,
  "kernel": "granum v0.5.1"
}
```

(The actual output is compact single-line JSON.)

| `verdict` | Meaning | Exit Code |
|---|---|---:|
| `pass` | Claim verified (`report.holds: true` for preservation methods; certificate/quantity verified for geometry, order, estimate, or chromo). | `0` |
| `reject` | Preservation claim refuted with canonical witness (`report.holds: false`, `tag: null`), computed result disagreed with `expect`, or kernel invariant/capacity error occurred (`tag` set, `report: null`). | `0` |
| `undetermined` | Three-valued `estimate` comparison had overlapping spans (when no explicit `expect` is supplied). | `0` |
| `skip` | Unsupported `spec` or `method`, or declared work/size budget exceeded. | `3` |
| `format_error` | Malformed JSON, duplicate key, float literal, or schema/shape violation. | `2` |
| `internal_error` | Unexpected internal panic caught at the CLI boundary. | `4` |

## Reading Replies Safely (Python Client Example)

Because `granum_check` emits exact integers that may exceed IEEE-754 binary64 precision (`2^53 - 1`), read stdout with a lossless integer JSON parser (such as Python's `json` module):

```python
import json, subprocess

req = {
    "id": "D02",
    "spec": "0.5",
    "check": {
        "method": "determines",
        "step": [[1], [2], [3], [0]],
        "map": [0, 1, 2, 1],
        "inputs": [0, 0],
        "observe": [0, 1, 2, 1],
    },
}
proc = subprocess.run(
    ["./rust/target/release/granum_check"],
    input=json.dumps(req),
    text=True,
    capture_output=True,
    check=False,
)
reply = json.loads(proc.stdout)
print(proc.returncode, reply["verdict"], reply["tag"], reply["report"])
```

## Worked Examples (Live Output from Repository Root)

### 1. `determines` (pass) — label determines the 2-step observable

```sh
$ printf '%s\n' '{"id":"D02","spec":"0.5","check":{"method":"determines","step":[[1],[2],[3],[0]],"map":[0,1,2,1],"inputs":[0,0],"observe":[0,1,2,1]}}' | ./rust/target/release/granum_check
{"id":"D02","partial":false,"verdict":"pass","tag":null,"reason":"preservation claim verified exactly by the kernel","report":{"method":"determines","holds":true,"witness":null,"answers":[[2],[1],[0]],"refinement":[0,1,2,1]},"kernel":"granum v0.5.1"}
```

### 2. `determines` (refutation) — canonical state-pair witness and coarsest sufficient refinement

```sh
$ printf '%s\n' '{"id":"D01","spec":"0.5","check":{"method":"determines","step":[[1],[2],[3],[0]],"map":[0,1,2,1],"inputs":[0],"observe":[0,1,2,1]}}' | ./rust/target/release/granum_check
{"id":"D01","partial":false,"verdict":"reject","tag":null,"reason":"preservation claim refuted with canonical witness","report":{"method":"determines","holds":false,"witness":{"kind":"pair","states":[1,3],"answers":[2,0]},"answers":[[1],[0,2],[1]],"refinement":[0,1,2,3]},"kernel":"granum v0.5.1"}
```

### 3. `endpoints` — spurious multi-step coarse path with shrinking fine survivors

```sh
$ printf '%s\n' '{"id":"E02","spec":"0.5","check":{"method":"endpoints","step":[[1],[2],[3],[0]],"map":[0,1,2,1],"inputs":[0,0]}}' | ./rust/target/release/granum_check
{"id":"E02","partial":false,"verdict":"reject","tag":null,"reason":"preservation claim refuted with canonical witness","report":{"method":"endpoints","holds":false,"witness":{"kind":"spurious_path","labels":[0,1,0],"survivors":[[0],[1],[]]},"exact":[[2],[1],[0]],"projected":[[0,2],[1],[0,2]]},"kernel":"granum v0.5.1"}
```

### 4. `direct_support` — detecting a closure-only invented order link under coarsening

```sh
$ printf '%s\n' '{"id":"C01","spec":"0.5","check":{"method":"direct_support","map":[0,1,1,2],"order":[[1,1,0,0],[0,1,0,0],[0,0,1,1],[0,0,0,1]]}}' | ./rust/target/release/granum_check
{"id":"C01","partial":false,"verdict":"reject","tag":null,"reason":"preservation claim refuted with canonical witness","report":{"method":"direct_support","holds":false,"witness":{"kind":"closure_only","labels":[0,1,2],"fine_edges":[[0,1],[2,3]]}},"kernel":"granum v0.5.1"}
```

### 5. `truncate` — small residual (`+1`) flipping an `even` predicate on a declared sample

```sh
$ printf '%s\n' '{"id":"P02","spec":"0.5","check":{"method":"truncate","grain":"cell","coeff":[0,2000,1],"below":2,"samples":[1],"test":{"op":"even"}}}' | ./rust/target/release/granum_check
{"id":"P02","partial":false,"verdict":"reject","tag":null,"reason":"preservation claim refuted with canonical witness","report":{"method":"truncate","holds":false,"witness":{"kind":"changed_answer","index":0,"original":false,"simplified":true},"kept":[0,2000],"remainder":[0,0,1],"residual_range":[1,1],"max_abs_index":0},"kernel":"granum v0.5.1"}
```

### 6. `rescale` (tagged computation failure) — symmetric `Z[4]` overflow (`8 > 7`)

```sh
$ printf '%s\n' '{"id":"Q05","spec":"0.5","check":{"method":"rescale","grain":"px","divisor":2,"bits":4,"samples":[16],"test":{"op":"even"}}}' | ./rust/target/release/granum_check
{"id":"Q05","partial":false,"verdict":"reject","tag":"Overflow","reason":"kernel rejected the claim: Overflow: narrow[4](8): exceeds 7","report":null,"kernel":"granum v0.5.1"}
```

### 7. `symmetry` — toggleable `minkowski_1_1` preset with mixed `tick`/`px` grains and rational Lorentz boost

```sh
$ printf '%s\n' '{"id":"G01","spec":"0.5","check":{"method":"symmetry","space":{"preset":"minkowski_1_1","time_grain":"tick","space_grain":"px"},"site":0,"kind":"rational","generators":[[["5/4@1","3/4@tick/px"],["3/4@px/tick","5/4@1"]]],"expect":{"regrain_factor":4}}}' | ./rust/target/release/granum_check
{"id":"G01","partial":false,"verdict":"pass","tag":null,"reason":"claim verified exactly by the kernel","report":null,"kernel":"granum v0.5.1"}
```

### 8. `estimate` — three-valued root-free comparison with overlapping interval spans (`undetermined`)

```sh
$ printf '%s\n' '{"id":"EST-1","spec":"0.5","check":{"method":"estimate","op":"lt","lhs":{"value":"1/2","n":20,"interval":[0,1]},"rhs":{"exact":"1/2"}}}' | ./rust/target/release/granum_check
{"id":"EST-1","partial":false,"verdict":"undetermined","tag":null,"reason":"estimate spans overlap; comparison is undetermined","report":{"method":"estimate","op":"lt","outcome":"undetermined","lhs":{"centre":"1/2","half_width_sq":"1/4"},"rhs":{"centre":"1/2","half_width_sq":"0"}},"kernel":"granum v0.5.1"}
```

### 9. `order` — certifying a 4-element diamond poset with exact height, width, Benincasa–Dowker action & linear extensions

```sh
$ printf '%s\n' '{"id":"ORD-1","spec":"0.5","check":{"method":"order","matrix":[[1,1,1,1],[0,1,0,1],[0,0,1,1],[0,0,0,1]],"expect":{"height":3,"width":2,"bd_action":-6,"linear_extensions":2}}}' | ./rust/target/release/granum_check
{"id":"ORD-1","partial":false,"verdict":"pass","tag":null,"reason":"order certified and verified exactly by the kernel","report":{"method":"order","kind":"reflexive","n":4,"height":3,"width":2,"links":4,"bd_action":-6,"linear_extensions":2},"kernel":"granum v0.5.1"}
```

### 10. `chromo` — exact rational blue spread `s_b((1,0), (3,4)) = 16/25`

```sh
$ printf '%s\n' '{"id":"CH-1","spec":"0.5","check":{"method":"chromo","op":"s_b","a":[1,0],"b":[3,4],"expect":"16/25"}}' | ./rust/target/release/granum_check
{"id":"CH-1","partial":false,"verdict":"pass","tag":null,"reason":"chromogeometry claim verified exactly by the kernel","report":{"method":"chromo","op":"s_b","value":"16/25"},"kernel":"granum v0.5.1"}
```
