# Why Granum Is Not Built on Lean 4

> **Short version:** Lean 4 is a remarkable piece of engineering—and its C++ kernel is cleaner than many critics realize. Even with zero classical axioms loaded, however, Lean's trusted kernel bakes in completed infinite function spaces, infinitary inductive types, an impredicative proof-irrelevant `Prop` universe, and non-canonical abstract quotients. Stripping those out via a fork breaks Lean's elaborator, tactics, standard library, and `Mathlib`, leaving you maintaining a complex C++ codebase built for the wrong logic with none of its ecosystem benefits. If your foundational goal is discrete, explicit-grain, finite mathematics enforced *by construction*, building a dedicated kernel is the cleaner path.

---

## 1. The Starting Point: Discrete, Explicit-Grain, Rational Mathematics

Most modern mathematics—and almost every mainstream proof assistant—takes the continuum as given: completed infinite sets, infinitely divisible real numbers, and non-computational existence proofs. Granum is built around a different foundation: **discrete, explicit-grain, rational mathematics**.

Five principles define this perspective:

1. **Every dimensional quantity starts from a declared indivisible *grain*.** You never work with bare, infinitely divisible magnitudes. A length, count, quadrance, time step, or weight is an exact integer multiple of an explicit indivisible unit (such as `px` or `tick`). If a problem requires finer resolution, you explicitly `regrain` to a finer unit rather than assuming a continuum underneath.
2. **Exact arithmetic and exact rational ratios.** Rational numbers are exact reduced integer pairs `(n, d)` with `d >= 1`. Granum never constructs real numbers as equivalence classes of infinite Cauchy sequences or Dedekind cuts. Dimensional measurements start as integer counts of their declared grain, while rational pairs represent **exact ratios of integer grain counts**—whether dimensionless proportions (slopes, spreads, probabilities) or compound rates (such as `px/tick`).
3. **Every mathematical object is genuinely finite.** Numbers, sets, matrices, and structures are finite by construction, and every concrete kernel type carries an explicit bound (*width*). Completed infinities are rejected on **conceptual and ontological grounds**—a finished process with no finish cannot correspond to a coherent mathematical object, even when a formal rulebook manipulates symbols for it without deriving a syntactic contradiction ($P \land \neg P$)—not merely because physical computers have limited RAM.
4. **Finite truth and schematic generality extend beyond brute-force expansion.** Rejecting completed infinities does *not* equate mathematical truth with what a computer can expand digit-by-digit in memory. Two distinct finite mechanisms capture general mathematical truths without completed infinite totalities:
   - **Formal polynomial-tuple equality** (implemented in `granum_kernel::library::mpoly`): an algebraic identity such as $(n + 1)^2 = n^2 + 2n + 1$ is a finite equality of coefficient tuples in $\mathbb{Z}[n]$ (or $\mathbb{Q}[\text{vars}]$), which instantiates schematically for any concrete integer at any sufficient declared width (where no overflow or excluded denominator occurs).
   - **Quantifier-free equational and inductive rules** (in the spirit of Skolem's Primitive Recursive Arithmetic, planned as a surface-language extension): short algebraic derivations establish facts about colossal finite integers—such as the evenness of $2 \cdot 10^{10^{100}}$—without ever expanding the number in RAM.
5. **Finiteness should be enforced by the foundation, not by convention.** Promising to stay finite inside a language whose trusted kernel quietly licenses transfinite ordinals and non-computational quotients is fragile. The kernel itself should make completed infinities unexpressible.

---

## 2. Giving Lean 4 Its Due

When someone asks why we don't simply build Granum on top of **Lean 4**, it helps to inspect Lean's actual trusted C++ kernel (~8,400 lines across `src/kernel/`) rather than arguing against a caricature.

Lean's kernel is cleaner than many outside critics assume:

- **No classical axioms are hardcoded.** The Axiom of Choice (`Classical.choice`) is *not* built into the C++ kernel; it is declared externally via `add_axiom` (`environment.cpp`). From `Classical.choice`, `propext`, and `Quot.sound`, the standard library derives the Law of Excluded Middle (Diaconescu's theorem), and `Mathlib` constructs the real numbers as equivalence classes of rational Cauchy sequences via `Quot`.
- **Dependent types fit the spirit of explicit-grain typing.** Indexing types by grains, widths, nonzero obligations, and sealed finite invariants is conceptually natural in a dependent type theory.
- **Fast finite reduction already exists in pockets.** `type_checker.cpp` supports proofs by reflection (`decide`) and accelerated exact natural-number reduction (`reduce_nat`), guarded by a 128 MB memory limit (`LEAN_NAT_MAX_SIZE`).

Even so, reading the kernel source makes clear why Lean cannot serve as Granum's foundation—neither as shipped nor as a stripped-down fork.

---

## 3. How a Finite Computer "Handles" Infinite Totalities

A natural question arises whenever we say Lean's kernel bakes in completed infinities: *if completed infinities cannot physically exist, and a CPU only has finite RAM, how can Lean's C++ code possibly be dealing with them?*

The answer is that **Lean's C++ never touches an actual infinity**. Every expression in memory (`expr.h`) is a finite syntax tree, and every kernel check finishes in finitely many steps. What Lean actually runs is a **finite symbol-rewriting game whose rules *license* completed infinities**:

- When you define an infinitely branching ordinal constructor `lim : (Nat → Ord) → Ord`, the argument `f` is never an infinite table in RAM—it is a tiny finite formula (`λ n => ...`), and `lim(f)` wraps a constructor tag around that formula.
- When you apply the recursor `Ord.rec` to `lim(f)` (`inductive_reduce_rec`), the kernel does *not* evaluate `f(0), f(1), f(2), ...` to completion. It performs **one finite symbolic substitution**, returning an unevaluated recipe `λ n => Ord.rec (f n)` and moving on.

To be clear, **symbolic manipulation itself is not the objection.** Proving that $2 \cdot 10^{10^{100}}$ is even, or checking $(n + 1)^2 = n^2 + 2n + 1$ as a polynomial identity, *also* operates on finite syntax trees rather than expanding values in RAM. The dividing line is **what the symbol refers to**. A syntax tree for $2 \cdot 10^{10^{100}}$ designates a definite, coherent finite integer; a syntax tree for `lim(f)` manipulates grammar for a structurally infinite totality that cannot be coherently instantiated.

Lean does not crash or prove `0 = 1` because **syntactic consistency is far weaker than ontological coherence**. A finite machine can faithfully police a contradiction-free rulebook whose symbols denote transfinite ordinals precisely because it checks syntax and finite rewrite rules without ever constructing the infinite objects those symbols claim to name.

---

## 4. Four Kernel-Level Mismatches

The friction between Lean 4 and Granum does not live only in `Mathlib` or Lean's optional classical axioms. Four commitments baked directly into Lean's C++ kernel conflict with a discrete, explicit-grain foundation:

### 1. Infinitary Inductives, Completed Function Spaces & Unbounded Universes
Even with zero external axioms, `inductive.cpp` (`check_positivity`) accepts constructors whose arguments are entire infinite functions—such as `lim : (Nat → T) → T`—and automatically synthesizes transfinite induction principles over them. Together with primitive infinite function spaces (`Nat → Nat`) and an unbounded non-cumulative universe hierarchy (`level.cpp`), this commits the core logic to infinitary type theory—and with Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`), its proof-theoretic strength exceeds ZFC (matching ZFC plus infinitely many inaccessible cardinals). Lean's 128 MB `LEAN_NAT_MAX_SIZE` cap is an engineering denial-of-service guard, not a mathematical bound.

### 2. Impredicative `Prop` and Proof Irrelevance
Lean avoids Russell's paradox in `Type` by stratifying types into universe levels (`Type 0`, `Type 1`, `Type 2`, ...), where quantifying over a level lifts the result up a level. `Prop` (`Sort 0`) deliberately breaks that stratification via `mk_imax(u, 0) = 0` (`type_checker.cpp`): a proposition quantifying over *all* propositions—or *all* types in an arbitrary universe—collapses back into `Prop`, treating an unbounded collection as a completed totality that already contains the proposition being defined. Alongside this, `is_def_eq_proof_irrel` makes any two proofs of the same `Prop` definitionally identical.

While Lean does preserve constructive witnesses inside `Type` and `Sigma` types, our objection is foundational: an impredicative, proof-irrelevant `Prop` universe should not exist in the trusted kernel at all. Baking it into the core licenses circular quantification over unbounded totalities and encourages libraries to erase concrete witness data by default.

### 3. Abstract Quotients Without Canonical Forms
`quot.cpp` builds quotient types (`Quot α r`) directly into the kernel, collapsing arbitrary `Prop`-valued relations into equivalence classes with no canonical representative or normalization procedure. From `Quot.sound` and `Quot.lift` alone, Lean derives function extensionality (`funext`) and obtains the exact machinery used to build non-computational objects like Cauchy reals. In a rational, explicit-grain framework, equivalence should mean an explicit canonical form (such as reducing a fraction with `gcd`, or canonicalizing a finite poset) or an explicit finite decision procedure.

### 4. Computational & Representational Mismatch
Even purely on the engineering side, Lean's kernel is a symbolic type checker rather than a native discrete verification engine:

- **Fast arithmetic is a hardcoded escape hatch.** Logically, Lean's `Nat` is unary Peano (`zero` / `succ`). To stay usable, `reduce_nat` (`type_checker.cpp`) hardcodes 15 unsigned `Nat` operations (plus two `ByteArray` operations) in C++. Signed integers, exact rationals, explicit-grain arithmetic, or matrix checks fall back to slow symbolic term rewriting unless new special cases are repeatedly patched into the trusted kernel.
- **Arrays are not native arrays to the checker.** When a recursor inspects a `ByteArray` literal (`byte_array_lit_data` in `inductive.cpp`), the kernel unpacks it into a linked `List` of `UInt8` cons-cells—reasonable for small symbolic proofs, but a poor fit for verifying discrete numerical, bit-matrix, or exhaustive combinatorial certificates directly.

---

## 5. Why Not Fork Lean — and What About Other Provers?

In principle, you could fork Lean's C++ kernel and perform surgery: disable `add_axiom`, delete `quot.cpp`, replace `mk_imax` with predicative `max`, remove `is_def_eq_proof_irrel`, restrict `inductive.cpp` to finitary constructors, drop the universe hierarchy, and bolt on native grains, widths, rationals, and bit matrices.

The problem hits immediately: **the moment you make those cuts, you break Lean's elaborator, tactics, standard library (`Init`), and `Mathlib`**, all of which rely deeply on `Prop`, proof irrelevance, `Quot`, and unbounded `Nat`. You inherit thousands of lines of C++ engineered to police infinite type-theoretic machinery you do not want, with none of the ecosystem advantages that make Lean compelling in the first place.

What about proof systems closer to Granum's spirit than Lean?

- **ACL2** is philosophically much closer: first-order, quantifier-free, inductive, and built natively on exact integers and rationals with no impredicativity or completed infinite sets. However, it uses unbounded integers, carries a large Lisp-based TCB, and has no native grains, measure kinds, explicit bit widths, or `Est[τ]` quarantine.
- **Metamath** offers a tiny (~300-line) foundation-agnostic verifier where strictly finitary axioms can be declared from day one, but it provides no native computational engine for fast exact arithmetic, bit-matrix poset checks, or exhaustive finite sweeps.
- **Agda and Idris 2** offer dependent types and strong totality checking, but like Lean, their kernels still accommodate unbounded inductive types and infinite function spaces.

Studying these systems—especially how ACL2 handles quantifier-free induction and native rational arithmetic—directly informs Granum's design, even when none of them is the right host foundation.

---

## 6. The Better Path: Target Architecture vs. Current Prototype

Reading Lean's kernel highlights a clear structural lesson: most of its ~8,400 lines exist to manage the infinitary apparatus Granum deliberately leaves behind—the universe hierarchy, impredicative elimination, strict positivity for infinitary inductives, quotient reduction, and complex definitional-equality heuristics.

Drop that apparatus and build directly around finite types, declared grains and widths, measure kinds, quantifier-free finitary algebra, native exact integers/rationals/bit-matrices, and explicit finite certificates, and the **target architecture** is a compact, uniform trusted kernel (under ~3,000 lines) that is faithful to the mathematics by construction.

We want to be completely transparent about where the current `v0.5.1` prototype stands relative to that target (physical lines across `rust/src/`, including inline tests and comments):

- **Core kernel primitives (`rust/src/kernel/`):** `4,921` lines of zero-dependency, `#![forbid(unsafe_code)]`, float-free Rust (including our stack-allocated 1024-bit finite `BigInt`).
- **Exact math, preservation & certificate library (`rust/src/library/`):** `6,714` lines (conclusion preservation analyses, symmetry & transport, finite abstraction, `Rat`, `ExactField`, multivariate polynomials & SOS checking, chromogeometry, finite orders, causal-set growth, `Est` registry & comparisons).
- **Single strict JSON claim checker & CLI (`rust/src/checker/`, `format.rs`, `lib.rs`, `bin/granum_check.rs`):** `3,018` lines.
- **Total `rust/src/` today:** **`14,653` lines.**

Right now, `granum_check` is a closed-menu certificate and preservation verifier whose end-to-end TCB is larger than Lean's C++ kernel because domains like preservation analyses, causal sets, chromogeometry, and `Est` comparisons are implemented as Rust modules rather than user-defined Granum libraries. Moving toward the smaller, uniform target kernel requires implementing a static elaborator for a `fold`-only total core language and quantifier-free induction, so those domains move *above* the trusted kernel as ordinary library code.

Nor should we overstate what a small kernel solves. In any serious mathematical language, the trusted kernel is roughly 10% of the engineering work; the other 90%—parsing, elaboration, symbolic width inference, proof automation, and reusable libraries—still has to be built carefully on top of it. Starting from a dedicated Rust kernel does not eliminate that 90%, but it ensures every layer is built on a foundation that matches our mathematics rather than fighting an infinitary kernel at every step.

Lean still has one sensible role: **outside** Granum, as an external bridge if we ever want to formalize meta-theorems about Granum's kernel for a mainstream mathematical audience. As the foundation itself, however, it solves the wrong problem on the wrong assumptions.
