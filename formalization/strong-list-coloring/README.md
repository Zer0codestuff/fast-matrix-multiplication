# Lean 4 formalization of sharp asymptotic strong list coloring and prime Ore-degree thresholds

Machine-checked, 100% unconditional Lean 4 (`leanprover/lean4:v4.38.0-rc2` + Mathlib) formalization of [results/sharp-asymptotic-strong-list-coloring](../../results/sharp-asymptotic-strong-list-coloring/README.md), comprising 30 library modules (`StrongListColoring.lean` plus 29 modules in `StrongListColoring/`).

Every declaration in the project (including private and generated declarations) compiles with zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero build warnings, and depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Main unconditional theorems

All names live in namespace `StrongListColoring`:

- **Prime Ore-degree theorem (`primeOre`, `primeOreCoefficient`, `primeOreViaDual`):** For every finite simple graph `G`, every odd prime `p` strictly exceeding the Ore degree `max_{uv in E(G)} (d_G(u) + d_G(v))`, and every partition of `V` into parts of size at most `p - 1` (with `partitionCliques part` adding a clique on each part), the simple graph polynomial of `G ⊔ partitionCliques part` has a nonzero integer coefficient (nonzero modulo `p`) on a monomial with all exponents at most `p - 2`. Consequently:
  - Alon-Tarsi number: `ATBound (G ⊔ partitionCliques part) (p - 1)`
  - List chromatic number: `Choosable C (G ⊔ partitionCliques part) (p - 1)` for any color type `C` and arbitrary lists of size `p - 1`
  - Ordinary strong chromatic number: `Colorable (G ⊔ partitionCliques part) (p - 1)`
- **Exact Strong `2Δ` Conjecture at prime endpoints (`strongTwoDelta`):** For every `Δ >= 1` with `2 * Δ + 1` prime, every finite simple graph `G` of maximum degree at most `Δ`, and every partition into parts of size at most `2 * Δ`, `AT`, list chromatic number, and strong chromatic number of `G ⊔ partitionCliques part` are all at most `2 * Δ`.
- **General maximum degree (`nextPrime`, `leastPrimeBound`, `leastPrimeAbove_spec`):** For every `Δ >= 1` and the least prime `p > 2 * Δ`, `AT`, list chromatic number, and strong chromatic number at part width `p - 1` are at most `p - 1` (giving `(2 + o(1)) Δ` by the Prime Number Theorem; the prime-threshold bound itself is proved unconditionally in Lean with no external hypotheses).

## Proof components formalized

- **Combinatorial Nullstellensatz and Alon-Tarsi (`Grid`, `Orientation`, `Coloring`):** self-contained proofs of `gridWeights`, `combinatorialNullstellensatz`, `alonTarsiIdentity`, `alonTarsiOrientation`, `descendCoefficient`, and `consequences`.
- **Cayley Omega process and filtered polynomial inverse (`Omega`, `Inverse`, `Removal`, `Operators`):** `omega_power`, `filtration`, `polynomialInverse`, explicit polynomial left inverse `leftInverse` in `Ω M`, `removeEdge`, and `graphProduct_survives`.
- **Mod-`p` invariant pairing, cyclic basis, factorization, and clique Vandermonde (`Weights`, `Pairing`, `Adjoint`, `Span`, `Dual`, `Invariance`, `Tensor`, `Moments`, `Cyclic`, `Factorization`, `Vertical`, `Contraction`, `Regular`, `Vandermonde`, `DoubleCopy`):** `pairing_symmetry`, `pairing_nondegenerate`, `cyclicLinearIndependent`, `factorization`, `pairing_factorization`, `projection_sign`, `dualMultigraph`, `projection_cliques`, `clique_factorization`, `doubleCopyCentral`, and `primeOreViaDual`.
- **Direct padded polynomial assembly (`Interpolation`, `Swap`, `Alternation`, `Clique`, `Padding`, `Graphs`, `Main`):** `swap_difference`, `perm_difference`, `alt_ne_zero`, `vandermonde_expansion`, `central_identity`, `cliqueCoefficient`, `padPairs`, `paddedCoefficient`, `clique_dvd`, `primeOreCoefficient`, `primeOre`, `nextPrime`, `strongTwoDelta`, and `leastPrimeBound`.

## Reproduce

With `elan` installed (toolchain `leanprover/lean4:v4.38.0-rc2` and locked Mathlib commit `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
bash verify.sh
```

`verify.sh` runs `lake --wfail build`, executes `Audit.lean` with `-DwarningAsError=true` (traversing all transitive dependencies of every declaration in the `StrongListColoring` namespace), and verifies that all 38 named `#print axioms` checks use only `[propext, Classical.choice, Quot.sound]`.
