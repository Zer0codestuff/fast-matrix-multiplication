# Proof and formal verification audit

Verified over $\mathbb{C}$ via the standalone Lean 4 + Mathlib package in
[formalization/secant-arithmetic](../../formalization/secant-arithmetic/README.md)
(Lean `v4.38.0-rc2`, Mathlib revision `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`).

## Clean standalone build and axiom audit

`formalization/secant-arithmetic/verify.sh` compiles the standalone package
(`SecantArithmetic.Projection`, `SecantArithmetic.Tape`,
`SecantArithmetic.Barrier`, `SecantArithmetic`) with `lake --wfail build` (zero
warnings, zero `sorry`s) and runs `Audit.lean` with `-DwarningAsError=true`,
scanning every project declaration and its transitive dependencies in the Lean
environment and checking all seven exported declarations:

* `SecantArithmetic.projection_cover`
* `SecantArithmetic.computes_iff_formal`
* `SecantArithmetic.rankLE_iff_cp`
* `SecantArithmetic.mul_barrier`
* `SecantArithmetic.add_barrier`
* `SecantArithmetic.universal_secant_mul_lower`
* `SecantArithmetic.universal_secant_add_lower`

Every declaration depends solely on `[propext, Classical.choice, Quot.sound]`.

## Statement equivalence and scope

- `RankLE r` is proved equivalent (`rankLE_iff_cp`) to explicit sums of $r$ pure
  tensors $\sum_{j=1}^r u_j \otimes v_j \otimes w_j$.
- `Tape X Y` models an unrestricted straight-line rational DAG extending the
  register bank by one register per gate with arbitrary reuse of earlier
  registers (`const`, `scale`, `add`, `sub`, `mul`, `div` over $\mathbb{C}$).
  During promotion to standalone `formalization/secant-arithmetic`, a redundant
  implicit binder on `Tape.snoc` and deprecated Lean tactic/lemma warnings were
  cleaned up without altering any mathematical statement.
- `Tape.guard` accumulates every division denominator numerator without
  cancellation; `computes_iff_formal` proves that computing $P$ on a nonempty
  valid open domain is equivalent to `t.guard ≠ 0` together with the exact
  polynomial identity `(t.pair out).1 = P * (t.pair out).2`.
- `mulCost` counts only `mul` and `div` gates (all scalar-linear operations
  free); `addCost` counts only binary `add` and `sub` gates (all products and
  divisions free). Both integer bounds `h^3 < 2 * t.mulCost + 1` (for
  `3 * h^2 ≤ r`) and `h^3 < t.addCost` (for `1 + 3 * h^2 ≤ r`) are universally
  quantified over all `a b c h r : ℕ` and `{Y : Type}` with no external
  hypotheses.
