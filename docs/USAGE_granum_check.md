# `granum_check` — Single-Claim CLI Verifier (`v0.5.0`)

`granum_check` reads **one** JSON claim from a file or stdin, verifies it with `granum_kernel::checker`, and prints **exactly one line** of JSON to stdout.

## Build and Run

```sh
cd rust
cargo build --release --bin granum_check

./target/release/granum_check claim.json    # from a file
./target/release/granum_check < claim.json  # from stdin
./target/release/granum_check - < claim.json
```

## Input Envelope

Every claim must be a strict RFC 8259 JSON object (no duplicate keys, no float tokens) with **exactly three top-level keys**:

```json
{
  "id": "<non-empty string>",
  "spec": "0.4" | "0.5",
  "check": { "method": "...", ... }
}
```

- **`spec: "0.4"` methods:** `determines`, `endpoints`.
- **`spec: "0.5"` methods:** `determines`, `endpoints`, `commutes`, `direct_support`, `truncate`, `rescale`, `symmetry`, `transport`, `abstraction`.
- Full schema: [schemas/granum.schema.json](../schemas/granum.schema.json).

## Output (One Line)

```json
{
  "id": "<claim id | null>",
  "partial": false,
  "verdict": "pass|reject|skip|format_error|internal_error",
  "tag": "<kernel ErrorCode tag | null>",
  "reason": "<concise explanation>",
  "report": { ... } | null,
  "kernel": "granum v0.5.0"
}
```

(The actual output is compact single-line JSON.)

| `verdict` | Meaning | Exit Code |
|---|---|---:|
| `pass` | Claim verified (`report.holds: true` for preservation methods; certificate verified for geometry/abstraction). | `0` |
| `reject` | Preservation claim refuted with canonical witness (`report.holds: false`, `tag: null`), or kernel invariant/certificate rejected (`tag` set, `report: null`). | `0` |
| `skip` | Unsupported `spec` or `method`, a `"0.5"` method under `"spec": "0.4"`, or work budget exceeded (`WorkLimit`). | `3` |
| `format_error` | Malformed JSON, duplicate key, float literal, or schema/shape violation. | `2` |
| `internal_error` | Unexpected internal panic caught at the CLI boundary. | `4` |

## Worked Examples (Live Output)

### 1. `determines` — refutation with canonical state-pair witness and minimal refinement

```sh
$ printf '%s\n' '{"id":"D01","spec":"0.4","check":{"method":"determines","step":[[1],[2],[3],[0]],"map":[0,1,2,1],"inputs":[0],"observe":[0,1,2,1]}}' | ./rust/target/release/granum_check
{"id":"D01","partial":false,"verdict":"reject","tag":null,"reason":"preservation claim refuted with canonical witness","report":{"method":"determines","holds":false,"witness":{"kind":"pair","states":[1,3],"answers":[2,0]},"answers":[[1],[0,2],[1]],"refinement":[0,1,2,3]},"kernel":"granum v0.5.0"}
```

### 2. `endpoints` — spurious multi-step coarse path with shrinking fine survivors

```sh
$ printf '%s\n' '{"id":"E02","spec":"0.4","check":{"method":"endpoints","step":[[1],[2],[3],[0]],"map":[0,1,2,1],"inputs":[0,0]}}' | ./rust/target/release/granum_check
{"id":"E02","partial":false,"verdict":"reject","tag":null,"reason":"preservation claim refuted with canonical witness","report":{"method":"endpoints","holds":false,"witness":{"kind":"spurious_path","labels":[0,1,0],"survivors":[[0],[1],[]]},"exact":[[2],[1],[0]],"projected":[[0,2],[1],[0,2]]},"kernel":"granum v0.5.0"}
```

### 3. `direct_support` — detecting a closure-only invented order link under coarsening

```sh
$ printf '%s\n' '{"id":"C01","spec":"0.5","check":{"method":"direct_support","map":[0,1,1,2],"order":[[1,1,0,0],[0,1,0,0],[0,0,1,1],[0,0,0,1]]}}' | ./rust/target/release/granum_check
{"id":"C01","partial":false,"verdict":"reject","tag":null,"reason":"preservation claim refuted with canonical witness","report":{"method":"direct_support","holds":false,"witness":{"kind":"closure_only","labels":[0,1,2],"fine_edges":[[0,1],[2,3]]}},"kernel":"granum v0.5.0"}
```

### 4. `truncate` — small residual (`+1`) flipping an `even` predicate

```sh
$ printf '%s\n' '{"id":"P02","spec":"0.5","check":{"method":"truncate","grain":"cell","coeff":[0,2000,1],"below":2,"samples":[1],"test":{"op":"even"}}}' | ./rust/target/release/granum_check
{"id":"P02","partial":false,"verdict":"reject","tag":null,"reason":"preservation claim refuted with canonical witness","report":{"method":"truncate","holds":false,"witness":{"kind":"changed_answer","index":0,"original":false,"simplified":true},"kept":[0,2000],"remainder":[0,0,1],"residual_range":[1,1],"max_abs_index":0},"kernel":"granum v0.5.0"}
```

### 5. `symmetry` — toggleable `minkowski_1_1` preset with mixed `tick`/`px` grains and rational Lorentz boost

```sh
$ printf '%s\n' '{"id":"G01","spec":"0.5","check":{"method":"symmetry","space":{"preset":"minkowski_1_1","time_grain":"tick","space_grain":"px"},"site":0,"kind":"rational","generators":[[["5/4@1","3/4@tick/px"],["3/4@px/tick","5/4@1"]]],"expect":{"regrain_factor":4}}}' | ./rust/target/release/granum_check
{"id":"G01","partial":false,"verdict":"pass","tag":null,"reason":"claim verified exactly by the kernel","report":null,"kernel":"granum v0.5.0"}
```
