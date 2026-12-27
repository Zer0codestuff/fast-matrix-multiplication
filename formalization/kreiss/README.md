# Lean 4 formalization of the sharp Kreiss matrix theorem in every dimension

Machine-checked Lean 4 (`leanprover/lean4:v4.38.0-rc2` + Mathlib) formalization of [results/sharp-kreiss-matrix-theorem-all-dimensions](../../results/sharp-kreiss-matrix-theorem-all-dimensions/README.md).

## Exported theorems

All 12 exported theorems compile with 0 `sorry`, 0 `admit`, 0 custom `axiom`, and 0 `native_decide`:

- `Kreiss.theorem_1a`: `sup_{k >= 0} ||A^k|| <= C*(n) * K(A)` for every `n >= 1`, every `n`-dimensional complex normed space `E`, and every `A : E ->L[C] E` with finite Kreiss constant `K(A)`.
- `Kreiss.theorem_1a_algebra`: same universal bound for any element `A` of a complex Banach algebra annihilated by a nonzero polynomial of degree `<= n`.
- `Kreiss.theorem_1b`: optimality of `C*(n) = n^n / (n-1)^(n-1)` for every `n >= 1` and every `n`-dimensional complex normed space `E`.
- `Kreiss.theorem_1c`: for every `n >= 2` and every `L >= 4 / exp 1`, explicit `n`-dimensional complex normed space `Block (n-1) L` and nilpotent Jordan shift `A` with `A^n = 0`, `K(A) = L`, and `||A^(n-1)|| = C*(n) * L`.
- `Kreiss.theorem_1d` and `Kreiss.theorem_1d_hilbert`: strict inequality `sup_{k >= 0} ||A^k|| < C*(n) * K(A)` for every `n >= 2` and every norm differentiable away from `0` (in particular every finite-dimensional complex inner-product space / Euclidean operator norm).
- `Kreiss.theorem_2` and `Kreiss.theorem_2_algebra`: single-circle isolation showing only `k = n - 1` can approach `C*(n)`, while all `k >= n` stay strictly below `C*(n) - delta(n)`.
- `Kreiss.theorem_3` and `Kreiss.theorem_3_attained`: sharp arc-length bound `<= pi * (n + m) * max_{|w|=1} |g(w)|` for `deg P <= m <= n`, `deg Q <= n` zero-free on the closed unit disc, attained by `g(w) = w^m`.
- `Kreiss.proposition_4`: scalar core Taylor coefficient bound `|g_hat(N-1)| <= (C*(n) - delta(n)) / C*(N)` for all `n >= 2`, `N >= n + 1`.
- `Kreiss.lemma_11`: divided-difference symmetric polynomial bound for the extremal norm construction.

## Reproducing the verification

```sh
lake exe cache get
lake build
lake env lean AxiomsCheck.lean
```

Every theorem listed in `AxiomsCheck.lean` depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
