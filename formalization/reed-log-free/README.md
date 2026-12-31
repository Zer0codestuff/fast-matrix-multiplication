# Lean 4 formalization of log-free asymptotic Reed's conjecture

Machine-checked, 100% unconditional Lean 4 (`leanprover/lean4:v4.38.0-rc2` + Mathlib) formalization of Theorem 1, the linear-clique log-free corollary, the asymptotic Reed conjecture, and the `C_5` blow-up sharpness bound from [results/reed-asymptotic-log-free](../../results/reed-asymptotic-log-free/README.md) (`5,075` lines across 7 modules in `ReedLogFree/`, `ReedLogFree.lean`, and `AxiomsCheck.lean`).

All statements use genuine Mathlib `SimpleGraph`, `SimpleGraph.Colorable`, `SimpleGraph.chromaticNumber`, `SimpleGraph.maxDegree`, and `SimpleGraph.CliqueFree`.

## Exported theorems (22 audited in `AxiomsCheck.lean`)

All 22 exported theorems compile with 0 errors, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, and depend strictly on `[propext, Classical.choice, Quot.sound]`:

- **Theorem 1 (`ReedLogFree.reed_log_free`, `reed_log_free_exists`, `reed_log_free_unrounded`, `reed_log_free_chromaticNumber`, `reed_log_free_chromaticNumber_real`, `reed_log_free_maxDegree`):** for every finite simple graph `G` with maximum degree `<= D` (`2 <= D`) and `G.CliqueFree (w + 1)` (`1 <= w`), `G.Colorable (ceil((D + w) / 2) + floor(21 * min(D / sqrt w, D^(2/3))))`.
- **Log-free linear-clique regime (`ReedLogFree.reed_linear_log_free`):** for `0 < c` and `c * D <= w`, `chi(G) <= ceil((D + w) / 2) + 21 * sqrt(D / c)`.
- **Full asymptotic Reed conjecture (`ReedLogFree.reed_asymptotic_uniform`, `ReedLogFree.reed_asymptotic`):** `chi(G) <= (D + w)/2 + 21 * D^(2/3)` uniformly for all `D >= 2`, `w >= 1`, and `forall eps > 0, exists D_0, D >= D_0 -> chi(G) <= (D + w)/2 + eps * D`.
- **Sharpness (`ReedLogFree.c5_blowup_sharp`):** balanced `C_5` blow-ups showing no weight `eps > 1/2` is possible.
- **All intermediate lemmas:** `lemma1_blank_clique`, `lemma2a`, `lemma2b`, `ineq3`, `lemma3`, `lemma4`, `lemma5`, `lemma6`, `ineq7`, `ineq8`, `ineq9`, `prop7`.

## Reproducing the verification

```sh
lake exe cache get
lake build
lake env lean AxiomsCheck.lean
```
