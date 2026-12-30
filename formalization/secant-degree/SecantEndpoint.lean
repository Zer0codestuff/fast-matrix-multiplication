import SecantEndpoint.CompressionRank
import SecantEndpoint.SmoothedPotential
import SecantEndpoint.Envelopes
import SecantEndpoint.LimitPrinciple
import SecantEndpoint.Converse
import SecantEndpoint.Transfer
import SecantEndpoint.BorderApolarity

/-!
# Three-Factor Secant Endpoint and Compression Rank

Lean 4 formalization of `results/three-factor-secant-endpoint-and-compression-rank`,
sharing the compiled Mathlib build with `SecantDegree` and `SecantThreshold`
without modifying any prior module.

All modules depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero custom axioms.

## Unconditional theorems (zero external hypotheses)

- Section 2 (`CompressionRank`): `compressionRank`, `maxRank`, transpose invariance,
  GL invariance, submatrix monotonicity, Gram-trace bound (Eq. 4a), strict row-prefix
  bound (Eq. 5), Derksen-Makam integer loss `n(L) <= 2*c(L) - 1` (Eq. 4b),
  rank-2 `u = 3` row-span bound `<= 3`, rank-4 contradiction `n(L) <= 6`,
  second unit of loss `n(L) <= 2*c(L) - 2` for `c(L) >= 3`, submodular square
  submatrix reduction (`l x l`) and skew principal submatrix reduction (`<= 2*l <= 8*a - 2`),
  triangle lower bound `3*a <= N_a`, upper bounds `N_a <= 4*a - 1` and `N_a <= 4*a - 2` (`a >= 2`),
  and exact values `N_1 = 3`, `N_2 = 6`.
- Section 4 (`SmoothedPotential`, `Envelopes`): unique simplex maximizer
  `w_i = (x_i - t)_+ / sigma`, Lipschitz continuity, coordinatewise monotonicity,
  sandwich bounds `max n_i <= Phi(n, p) <= max n_i + sigma * p / 2`, tail drop lower bound,
  Abel prefix rank ratio `r_k / k >= 2b / (4b - 1)` and stronger ratio for `C'_lam`,
  price envelopes `C_lam` and `C'_lam`, chord identities, smooth envelope bounds
  `min(K, 4K/(2K+1)) < 2`, stronger `(30 + K)/21` on `[3/2, 5]` and `2K/(K+1)` on `[5, infty)`,
  and unconditional implication from any price envelope to endpoint divergence
  `alpha_{r(d)} / d -> infty` whenever `liminf r(d) / d >= 2` and to the linear lower bounds
  in Eq. (2) and Section 4.
- Section 5 (`LimitPrinciple`): growth bound Eq. (10) (`s > a*(1+2H) + a^2*H` bridging
  to `SecantDegree.TwoBank`), exact split-pair identity Eq. (14) and averaging operator bound,
  mass lower bound `2 <= m * N_a(B - 1)`, and local assertion / telescoping for `Phi`.
- Section 6 (`Converse`): Konig matching-cover theorem for bipartite support of compression
  rank `l`, unconditional congruence scaling Eq. (16) (`D <= I`, `tr D > l - eps`) via
  block SVD, compactness, and variational scaling, and unconditional alternating Pfaffian
  vanishing at block size `a + 1`.
- Section 7 (`Transfer`): `M(r)`, upper bounds `2*r - 1` and `2*r - 2` (`r >= 3`),
  exact values `M(0) = 0`, `M(1) = 1`, `M(2) = 3`, skew doubling `2 * M(r) <= N_a(r)`,
  Derksen-Makam exterior family `M(choose (2j) j) >= choose (2j+1) j`, finiteness of
  `R_thresh c` for `c < 2`, and the Eq. (18) price-transfer lower bound.
- Section 8 (`BorderApolarity`): elementary dimension bound `r * (3*d - 2) < d^3`
  implying a nonzero homogeneous equation on `sigma_r`, `fillingRank 3 >= 5` via
  `SecantThreshold.G 3`, absence of any linear universal upper threshold for full
  border apolarity, strict separation from low-degree necessary-condition tests,
  and an explicit nonsaturated homogeneous ideal witness.

## End-to-end assembly with explicit interfaces

- `SecantEndpoint.theorem_one` and `SecantEndpoint.Pa_limsup_le` (`LimitPrinciple.lean`):
  assemble Theorem 1 (endpoint divergence at `2d`, Eq. (2), and stronger linear degree
  lower bounds) and the upper half of Theorem 2 (`limsup P_a(d)/d <= N_a/2`), conditional
  on the single explicit infinite-dimensional limit interface `BoundedBlockPrinciple`.
- `SecantEndpoint.theorem_two` (`Converse.lean`): combines `Pa_limsup_le` and `Pa_liminf_ge`
  to prove `lim_{d -> infty} P_a(d) / d = N_a / 2` (with exact values `3/2` for `a = 1`
  and `3` for `a = 2`), conditional on `BoundedBlockPrinciple` and `SchurWeylHeightRealization`.
-/
