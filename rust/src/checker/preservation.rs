//! Strict typed JSON adapter and serializer for `v0.4` / `v0.5` preservation
//! methods (`determines`, `endpoints`, `commutes`, `direct_support`, `truncate`, `rescale`).

use crate::kernel::error::KernelError;
use crate::kernel::grain::Grain;
use crate::kernel::order::{Order, Perm};
use crate::kernel::projection::Projection;
use crate::kernel::relation::Rel;
use crate::library::abstraction::FiniteMachine;
use crate::library::preservation::{
    self, AnswerTable, ChangedAnswer, ClosureOnly, CountPred, Decision, EndpointTable,
    NonCommuting, PairWitness, RescaleEvidence, SpuriousPath, TruncateEvidence,
};
use crate::FormatError;

use super::json::J;

/// Typed preservation report produced for a completed `v0.4` / `v0.5` check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Report {
    /// Result of `determines`.
    Determines {
        /// Whether preservation held.
        holds: bool,
        /// Conflicting state pair when `holds == false`.
        witness: Option<PairWitness>,
        /// Per-label answer sets and canonical coarsest refinement.
        evidence: AnswerTable,
    },
    /// Result of `endpoints`.
    Endpoints {
        /// Whether iterated abstract endpoints match exact attainable endpoints.
        holds: bool,
        /// Canonical spurious abstract path when `holds == false`.
        witness: Option<SpuriousPath>,
        /// Exact vs. iterated-quotient endpoint sets.
        evidence: EndpointTable,
    },
    /// Result of `commutes`.
    Commutes {
        /// Whether the permutation commutes with every transition.
        holds: bool,
        /// First non-commuting `(state, input)` pair when `holds == false`.
        witness: Option<NonCommuting>,
    },
    /// Result of `direct_support`.
    DirectSupport {
        /// Whether every cross-class comparison has a direct fine witnessing pair.
        holds: bool,
        /// Shortest closure-only chain when `holds == false`.
        witness: Option<ClosureOnly>,
    },
    /// Result of `truncate`.
    Truncate {
        /// Whether truncating degrees `>= below` preserves the predicate across all samples.
        holds: bool,
        /// Earliest sample flipping the predicate when `holds == false`.
        witness: Option<ChangedAnswer>,
        /// Symbolic remainder and pointwise residual summary.
        evidence: TruncateEvidence,
    },
    /// Result of `rescale`.
    Rescale {
        /// Whether Euclidean rescaling + checked narrowing preserves the predicate across all samples.
        holds: bool,
        /// Earliest sample flipping the predicate when `holds == false`.
        witness: Option<ChangedAnswer>,
        /// Euclidean quotients/remainders and pointwise residual summary.
        evidence: RescaleEvidence,
    },
}

impl Report {
    /// True iff preservation held.
    pub fn holds(&self) -> bool {
        match self {
            Report::Determines { holds, .. }
            | Report::Endpoints { holds, .. }
            | Report::Commutes { holds, .. }
            | Report::DirectSupport { holds, .. }
            | Report::Truncate { holds, .. }
            | Report::Rescale { holds, .. } => *holds,
        }
    }

    /// Serialize this report to compact JSON matching the wire contract.
    pub fn to_json(&self) -> String {
        match self {
            Report::Determines { holds, witness, evidence } => {
                let w = match witness {
                    None => "null".to_string(),
                    Some(p) => format!(
                        "{{\"kind\":\"pair\",\"states\":[{},{}],\"answers\":[{},{}]}}",
                        p.states[0], p.states[1], p.answers[0], p.answers[1]
                    ),
                };
                format!(
                    "{{\"method\":\"determines\",\"holds\":{holds},\"witness\":{w},\"answers\":{},\"refinement\":{}}}",
                    fmt_i64_matrix(&evidence.answers),
                    fmt_usize_vec(&evidence.refinement),
                )
            }
            Report::Endpoints { holds, witness, evidence } => {
                let w = match witness {
                    None => "null".to_string(),
                    Some(sp) => format!(
                        "{{\"kind\":\"spurious_path\",\"labels\":{},\"survivors\":{}}}",
                        fmt_usize_vec(&sp.labels),
                        fmt_usize_matrix(&sp.survivors),
                    ),
                };
                format!(
                    "{{\"method\":\"endpoints\",\"holds\":{holds},\"witness\":{w},\"exact\":{},\"projected\":{}}}",
                    fmt_usize_matrix(&evidence.exact),
                    fmt_usize_matrix(&evidence.projected),
                )
            }
            Report::Commutes { holds, witness } => {
                let w = match witness {
                    None => "null".to_string(),
                    Some(nc) => format!(
                        "{{\"kind\":\"noncommuting\",\"state\":{},\"input\":{},\"move_then_transform\":{},\"transform_then_move\":{}}}",
                        nc.state, nc.input, nc.move_then_transform, nc.transform_then_move
                    ),
                };
                format!("{{\"method\":\"commutes\",\"holds\":{holds},\"witness\":{w}}}")
            }
            Report::DirectSupport { holds, witness } => {
                let w = match witness {
                    None => "null".to_string(),
                    Some(co) => {
                        let edges: Vec<String> =
                            co.fine_edges.iter().map(|e| format!("[{},{}]", e[0], e[1])).collect();
                        format!(
                            "{{\"kind\":\"closure_only\",\"labels\":{},\"fine_edges\":[{}]}}",
                            fmt_usize_vec(&co.labels),
                            edges.join(","),
                        )
                    }
                };
                format!("{{\"method\":\"direct_support\",\"holds\":{holds},\"witness\":{w}}}")
            }
            Report::Truncate { holds, witness, evidence } => {
                let w = fmt_changed_answer(witness.as_ref());
                format!(
                    "{{\"method\":\"truncate\",\"holds\":{holds},\"witness\":{w},\"kept\":{},\"remainder\":{},\"residual_range\":[{},{}],\"max_abs_index\":{}}}",
                    fmt_i64_vec(&evidence.kept),
                    fmt_i64_vec(&evidence.remainder),
                    evidence.residual_range[0],
                    evidence.residual_range[1],
                    evidence.max_abs_index,
                )
            }
            Report::Rescale { holds, witness, evidence } => {
                let w = fmt_changed_answer(witness.as_ref());
                format!(
                    "{{\"method\":\"rescale\",\"holds\":{holds},\"witness\":{w},\"output_grain\":{},\"quotients\":{},\"remainders\":{},\"residual_range\":[{},{}],\"max_abs_index\":{}}}",
                    super::json::json_string(&evidence.output_grain.to_ascii()),
                    fmt_i128_vec(&evidence.quotients),
                    fmt_i128_vec(&evidence.remainders),
                    evidence.residual_range[0],
                    evidence.residual_range[1],
                    evidence.max_abs_index,
                )
            }
        }
    }
}

fn fmt_changed_answer(w: Option<&ChangedAnswer>) -> String {
    match w {
        None => "null".to_string(),
        Some(c) => format!(
            "{{\"kind\":\"changed_answer\",\"index\":{},\"original\":{},\"simplified\":{}}}",
            c.index, c.original, c.simplified
        ),
    }
}

fn fmt_usize_vec(xs: &[usize]) -> String {
    let items: Vec<String> = xs.iter().map(ToString::to_string).collect();
    format!("[{}]", items.join(","))
}

fn fmt_usize_matrix(rows: &[Vec<usize>]) -> String {
    let items: Vec<String> = rows.iter().map(|r| fmt_usize_vec(r)).collect();
    format!("[{}]", items.join(","))
}

fn fmt_i64_vec(xs: &[i64]) -> String {
    let items: Vec<String> = xs.iter().map(ToString::to_string).collect();
    format!("[{}]", items.join(","))
}

fn fmt_i64_matrix(rows: &[Vec<i64>]) -> String {
    let items: Vec<String> = rows.iter().map(|r| fmt_i64_vec(r)).collect();
    format!("[{}]", items.join(","))
}

fn fmt_i128_vec(xs: &[i128]) -> String {
    let items: Vec<String> = xs.iter().map(ToString::to_string).collect();
    format!("[{}]", items.join(","))
}

/// Failure modes for a preservation check.
#[derive(Debug)]
pub enum CheckErr {
    /// Malformed request shape, type, or domain (`format_error`, exit 2).
    Format(FormatError),
    /// Well-formed request blocked by a kernel error such as `Overflow` or `CertificateInvalid` (`reject`, exit 0).
    Kernel(KernelError),
    /// Request exceeds a work/size limit or unsupported feature (`skip`, exit 3).
    Skip(String),
}

impl From<KernelError> for CheckErr {
    fn from(e: KernelError) -> Self {
        CheckErr::Kernel(e)
    }
}

fn fmt_err<T>(msg: impl Into<String>) -> Result<T, CheckErr> {
    Err(CheckErr::Format(FormatError::new(msg)))
}

fn exact_keys<'a>(j: &'a J, expected: &[&str], ctx: &str) -> Result<&'a [(String, J)], CheckErr> {
    let Some(kv) = j.as_obj() else {
        return fmt_err(format!("{ctx} must be a JSON object"));
    };
    for (k, _) in kv {
        if !expected.contains(&k.as_str()) {
            return fmt_err(format!("{ctx}: unexpected key '{k}'"));
        }
    }
    for &req in expected {
        if j.get(req).is_none() {
            return fmt_err(format!("{ctx}: missing required key '{req}'"));
        }
    }
    Ok(kv)
}

fn req<'a>(j: &'a J, key: &str, ctx: &str) -> Result<&'a J, CheckErr> {
    j.get(key)
        .ok_or_else(|| CheckErr::Format(FormatError::new(format!("{ctx}: missing required key '{key}'"))))
}

fn req_arr<'a>(j: &'a J, what: &str) -> Result<&'a [J], CheckErr> {
    j.as_arr()
        .ok_or_else(|| CheckErr::Format(FormatError::new(format!("{what} must be an array"))))
}

fn req_u32_idx(j: &J, what: &str) -> Result<usize, CheckErr> {
    let Some(v) = j.as_u32() else {
        return fmt_err(format!("{what} must be a non-negative 32-bit integer"));
    };
    usize::try_from(v).map_err(|_| CheckErr::Format(FormatError::new(format!("{what} out of range"))))
}

fn req_i64(j: &J, what: &str) -> Result<i64, CheckErr> {
    j.as_i64()
        .ok_or_else(|| CheckErr::Format(FormatError::new(format!("{what} must be a signed 64-bit integer"))))
}

fn parse_step_table(j: &J) -> Result<(usize, usize, Vec<Vec<usize>>), CheckErr> {
    let rows = req_arr(j, "step")?;
    let n = rows.len();
    if n == 0 {
        return fmt_err("step must be non-empty (n > 0)");
    }
    if n > preservation::limits::MAX_STATES {
        return Err(CheckErr::Skip(format!(
            "state count {n} exceeds limit {}",
            preservation::limits::MAX_STATES
        )));
    }
    let first_row = req_arr(rows.first().ok_or_else(|| CheckErr::Format(FormatError::new("step empty")))?, "step[0]")?;
    let m = first_row.len();
    if m == 0 {
        return fmt_err("step rows must have at least one input column");
    }
    if m > preservation::limits::MAX_INPUTS {
        return Err(CheckErr::Skip(format!(
            "input alphabet {m} exceeds limit {}",
            preservation::limits::MAX_INPUTS
        )));
    }
    let mut table = Vec::with_capacity(n);
    for (r_idx, row_j) in rows.iter().enumerate() {
        let row = req_arr(row_j, &format!("step[{r_idx}]"))?;
        if row.len() != m {
            return fmt_err(format!("step[{r_idx}] has length {}, expected {m}", row.len()));
        }
        let mut parsed = Vec::with_capacity(m);
        for (c_idx, cell) in row.iter().enumerate() {
            let target = req_u32_idx(cell, &format!("step[{r_idx}][{c_idx}]"))?;
            if target >= n {
                return fmt_err(format!("step[{r_idx}][{c_idx}] = {target} out of range 0..{n}"));
            }
            parsed.push(target);
        }
        table.push(parsed);
    }
    Ok((n, m, table))
}

fn parse_surjective_map(j: &J, n: usize) -> Result<Projection, CheckErr> {
    let arr = req_arr(j, "map")?;
    if arr.len() != n {
        return fmt_err(format!("map length {} != {n}", arr.len()));
    }
    let mut map = Vec::with_capacity(n);
    let mut max_c: usize = 0;
    for (i, item) in arr.iter().enumerate() {
        let c = req_u32_idx(item, &format!("map[{i}]"))?;
        if c >= n {
            return fmt_err(format!("map[{i}] = {c} out of range for surjective map of size {n}"));
        }
        if c > max_c {
            max_c = c;
        }
        map.push(c);
    }
    let k = max_c.saturating_add(1);
    let mut seen = vec![false; k];
    for &c in &map {
        if let Some(slot) = seen.get_mut(c) {
            *slot = true;
        }
    }
    if !seen.into_iter().all(|b| b) {
        return fmt_err(format!("map image must be surjective onto 0..{}", k.saturating_sub(1)));
    }
    Ok(Projection::new(k, map)?)
}

fn parse_inputs(j: &J, m: usize) -> Result<Vec<usize>, CheckErr> {
    let arr = req_arr(j, "inputs")?;
    if arr.len() > preservation::limits::MAX_HORIZON {
        return Err(CheckErr::Skip(format!(
            "horizon {} exceeds limit {}",
            arr.len(),
            preservation::limits::MAX_HORIZON
        )));
    }
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let a = req_u32_idx(item, &format!("inputs[{i}]"))?;
        if a >= m {
            return fmt_err(format!("inputs[{i}] = {a} out of range 0..{m}"));
        }
        out.push(a);
    }
    Ok(out)
}

fn parse_pred(j: &J) -> Result<CountPred, CheckErr> {
    let Some(kv) = j.as_obj() else {
        return fmt_err("test must be a JSON object");
    };
    let op_j = req(j, "op", "test")?;
    let Some(op) = op_j.as_str() else {
        return fmt_err("test.op must be a string");
    };
    match op {
        "even" => {
            if kv.len() != 1 {
                return fmt_err("test with op 'even' takes no extra fields");
            }
            Ok(CountPred::Even)
        }
        "gt" | "ge" | "lt" | "le" | "eq" => {
            exact_keys(j, &["op", "value"], "test")?;
            let val = req_i64(req(j, "value", "test")?, "test.value")?;
            Ok(match op {
                "gt" => CountPred::Gt(val),
                "ge" => CountPred::Ge(val),
                "lt" => CountPred::Lt(val),
                "le" => CountPred::Le(val),
                _ => CountPred::Eq(val),
            })
        }
        other => fmt_err(format!(
            "unsupported test.op '{other}' (expected 'even', 'gt', 'ge', 'lt', 'le', or 'eq')"
        )),
    }
}

fn parse_grain(j: &J) -> Result<Grain, CheckErr> {
    let Some(s) = j.as_str() else {
        return fmt_err("grain must be a string");
    };
    Grain::parse(s).map_err(|e| CheckErr::Format(FormatError::new(format!("invalid grain '{s}': {e}"))))
}

fn parse_samples(j: &J) -> Result<Vec<i64>, CheckErr> {
    let arr = req_arr(j, "samples")?;
    if arr.is_empty() {
        return fmt_err("samples must be non-empty");
    }
    if arr.len() > preservation::limits::MAX_SAMPLES {
        return Err(CheckErr::Skip(format!(
            "sample count {} exceeds limit {}",
            arr.len(),
            preservation::limits::MAX_SAMPLES
        )));
    }
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        out.push(req_i64(item, &format!("samples[{i}]"))?);
    }
    Ok(out)
}

fn parse_order(j: &J) -> Result<Order, CheckErr> {
    let rows = req_arr(j, "order")?;
    let n = rows.len();
    if n == 0 {
        return fmt_err("order must be non-empty (n > 0)");
    }
    if n > preservation::limits::MAX_STATES {
        return Err(CheckErr::Skip(format!(
            "order size {n} exceeds limit {}",
            preservation::limits::MAX_STATES
        )));
    }
    let mut rel = Rel::empty(n);
    for (i, row_j) in rows.iter().enumerate() {
        let row = req_arr(row_j, &format!("order[{i}]"))?;
        if row.len() != n {
            return fmt_err(format!("order[{i}] has length {}, expected {n}", row.len()));
        }
        for (k, cell) in row.iter().enumerate() {
            match cell.as_i64() {
                Some(0) => {}
                Some(1) => rel.insert(i, k)?,
                _ => return fmt_err(format!("order[{i}][{k}] must be integer 0 or 1")),
            }
        }
    }
    Ok(Order::order(rel)?)
}

/// Evaluate one `v0.4` / `v0.5` preservation `check` object.
pub fn check(c: &J) -> Result<Report, CheckErr> {
    let method = req(c, "method", "check")?
        .as_str()
        .ok_or_else(|| CheckErr::Format(FormatError::new("check.method must be a string")))?;
    match method {
        "determines" => {
            exact_keys(c, &["method", "step", "map", "inputs", "observe"], "determines")?;
            let (n, m, table) = parse_step_table(req(c, "step", "determines")?)?;
            let proj = parse_surjective_map(req(c, "map", "determines")?, n)?;
            let inputs = parse_inputs(req(c, "inputs", "determines")?, m)?;
            let obs_arr = req_arr(req(c, "observe", "determines")?, "observe")?;
            if obs_arr.len() != n {
                return fmt_err(format!("observe length {} != state count {n}", obs_arr.len()));
            }
            let mut observe = Vec::with_capacity(n);
            for (i, item) in obs_arr.iter().enumerate() {
                observe.push(req_i64(item, &format!("observe[{i}]"))?);
            }
            preservation::check_machine_budget(n, m, proj.codomain(), inputs.len())
                .map_err(CheckErr::Skip)?;
            let mc = FiniteMachine::new(n, m, table)?;
            match preservation::determines(&mc, &proj, &inputs, &observe)? {
                Decision::Preserved(evidence) => {
                    Ok(Report::Determines { holds: true, witness: None, evidence })
                }
                Decision::Refuted { evidence, witness } => {
                    Ok(Report::Determines { holds: false, witness: Some(witness), evidence })
                }
            }
        }
        "endpoints" => {
            exact_keys(c, &["method", "step", "map", "inputs"], "endpoints")?;
            let (n, m, table) = parse_step_table(req(c, "step", "endpoints")?)?;
            let proj = parse_surjective_map(req(c, "map", "endpoints")?, n)?;
            let inputs = parse_inputs(req(c, "inputs", "endpoints")?, m)?;
            preservation::check_machine_budget(n, m, proj.codomain(), inputs.len())
                .map_err(CheckErr::Skip)?;
            let mc = FiniteMachine::new(n, m, table)?;
            match preservation::endpoints(&mc, &proj, &inputs)? {
                Decision::Preserved(evidence) => {
                    Ok(Report::Endpoints { holds: true, witness: None, evidence })
                }
                Decision::Refuted { evidence, witness } => {
                    Ok(Report::Endpoints { holds: false, witness: Some(witness), evidence })
                }
            }
        }
        "commutes" => {
            exact_keys(c, &["method", "step", "permutation"], "commutes")?;
            let (n, m, table) = parse_step_table(req(c, "step", "commutes")?)?;
            let perm_arr = req_arr(req(c, "permutation", "commutes")?, "permutation")?;
            if perm_arr.len() != n {
                return fmt_err(format!("permutation length {} != state count {n}", perm_arr.len()));
            }
            let mut perm_vec = Vec::with_capacity(n);
            for (i, item) in perm_arr.iter().enumerate() {
                perm_vec.push(req_u32_idx(item, &format!("permutation[{i}]"))?);
            }
            let perm = Perm::new(perm_vec)
                .map_err(|e| CheckErr::Format(FormatError::new(format!("invalid permutation: {e}"))))?;
            preservation::check_machine_budget(n, m, 1, 1).map_err(CheckErr::Skip)?;
            let mc = FiniteMachine::new(n, m, table)?;
            match preservation::commutes(&mc, &perm)? {
                Decision::Preserved(()) => Ok(Report::Commutes { holds: true, witness: None }),
                Decision::Refuted { witness, .. } => {
                    Ok(Report::Commutes { holds: false, witness: Some(witness) })
                }
            }
        }
        "direct_support" => {
            exact_keys(c, &["method", "order", "map"], "direct_support")?;
            let rows = req_arr(req(c, "order", "direct_support")?, "order")?;
            let n = rows.len();
            if n == 0 {
                return fmt_err("order must be non-empty (n > 0)");
            }
            let proj = parse_surjective_map(req(c, "map", "direct_support")?, n)?;
            preservation::check_order_budget(n, proj.codomain()).map_err(CheckErr::Skip)?;
            let order = parse_order(req(c, "order", "direct_support")?)?;
            match preservation::direct_support(&order, &proj)? {
                Decision::Preserved(()) => Ok(Report::DirectSupport { holds: true, witness: None }),
                Decision::Refuted { witness, .. } => {
                    Ok(Report::DirectSupport { holds: false, witness: Some(witness) })
                }
            }
        }
        "truncate" => {
            exact_keys(c, &["method", "grain", "coeff", "below", "samples", "test"], "truncate")?;
            let grain = parse_grain(req(c, "grain", "truncate")?)?;
            let coeff_arr = req_arr(req(c, "coeff", "truncate")?, "coeff")?;
            let samples = parse_samples(req(c, "samples", "truncate")?)?;
            preservation::check_numeric_budget(coeff_arr.len(), samples.len())
                .map_err(CheckErr::Skip)?;
            let mut coeff = Vec::with_capacity(coeff_arr.len());
            for (i, item) in coeff_arr.iter().enumerate() {
                coeff.push(req_i64(item, &format!("coeff[{i}]"))?);
            }
            let below = req(c, "below", "truncate")?
                .as_u32()
                .ok_or_else(|| CheckErr::Format(FormatError::new("below must be a non-negative 32-bit integer")))?;
            let test = parse_pred(req(c, "test", "truncate")?)?;
            match preservation::truncate(&grain, &coeff, below, &samples, test)? {
                Decision::Preserved(evidence) => {
                    Ok(Report::Truncate { holds: true, witness: None, evidence })
                }
                Decision::Refuted { evidence, witness } => {
                    Ok(Report::Truncate { holds: false, witness: Some(witness), evidence })
                }
            }
        }
        "rescale" => {
            exact_keys(c, &["method", "grain", "divisor", "bits", "samples", "test"], "rescale")?;
            let grain = parse_grain(req(c, "grain", "rescale")?)?;
            let divisor = req(c, "divisor", "rescale")?
                .as_u64()
                .ok_or_else(|| CheckErr::Format(FormatError::new("divisor must be a positive u64 integer")))?;
            if divisor == 0 {
                return fmt_err("divisor must be >= 1");
            }
            let bits = req(c, "bits", "rescale")?
                .as_u32()
                .ok_or_else(|| CheckErr::Format(FormatError::new("bits must be an integer in 1..=128")))?;
            if bits == 0 || bits > 128 {
                return fmt_err(format!("bits {bits} outside 1..=128"));
            }
            let samples = parse_samples(req(c, "samples", "rescale")?)?;
            preservation::check_numeric_budget(1, samples.len()).map_err(CheckErr::Skip)?;
            let test = parse_pred(req(c, "test", "rescale")?)?;
            match preservation::rescale(&grain, divisor, bits, &samples, test)? {
                Decision::Preserved(evidence) => {
                    Ok(Report::Rescale { holds: true, witness: None, evidence })
                }
                Decision::Refuted { evidence, witness } => {
                    Ok(Report::Rescale { holds: false, witness: Some(witness), evidence })
                }
            }
        }
        other => Err(CheckErr::Skip(format!("unsupported preservation method '{other}'"))),
    }
}
