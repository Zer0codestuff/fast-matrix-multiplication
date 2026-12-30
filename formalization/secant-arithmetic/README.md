# Universal secant-equation arithmetic lower bounds (Lean 4)

This standalone Lean 4 and Mathlib project formalizes the theorems in
[results/universal-secant-equation-arithmetic-barrier](../../results/universal-secant-equation-arithmetic-barrier/README.md)
over $\mathbb{C}$ with zero `sorry`s, zero external mathematical hypotheses, and
only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main exported theorems

All main statements live in `SecantArithmetic` (`SecantArithmetic/Barrier.lean`,
`SecantArithmetic/Tape.lean`, `SecantArithmetic/Projection.lean`):

- `SecantArithmetic.projection_cover`: every surjective linear map from
  $\mathbb{C}^{a \times b \times c}$ onto a complex vector space of dimension
  at most $h^3$ admits a linear section consisting entirely of tensors of
  ordinary rank at most $3 h^2$.
- `SecantArithmetic.rankLE_iff_cp`: equivalence between the inductive rank
  predicate and explicit sums of $r$ pure tensors.
- `SecantArithmetic.computes_iff_formal`: equivalence between rational-tape
  computation on a nonempty valid domain and the exact formal polynomial
  identity `(t.pair out).1 = P * (t.pair out).2` with `t.guard ≠ 0`.
- `SecantArithmetic.universal_secant_mul_lower`: for any nonzero secant
  equation $P$ vanishing on all sums of $r \ge 3 h^2$ pure tensors, every
  straight-line rational arithmetic DAG computing $P$ satisfies
  $h^3 < 2 \cdot \mathrm{mulCost} + 1$ (with all scalar-linear operations free).
- `SecantArithmetic.universal_secant_add_lower`: for any nonzero secant
  equation $P$ vanishing on all sums of $r \ge 1 + 3 h^2$ pure tensors, every
  straight-line rational arithmetic DAG computing $P$ satisfies
  $h^3 < \mathrm{addCost}$ (with all products and divisions free).

## Build and verify

```sh
bash verify.sh
```

The script runs `lake --wfail build`, executes `Audit.lean` with
`-DwarningAsError=true` to check every project declaration and its transitive
dependencies, and verifies that all 7 named `#print axioms` reports use only
`[propext, Classical.choice, Quot.sound]`.
