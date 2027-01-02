> Superseded working notes. Disregard the disconnected two-ball claim and the proposed gap in the degree argument. See [the corrected proof](../THREE-BALLS.md) and [the compactification argument](../PACKING.md).

# Geometric routes, verifications, and bridge lemmas (Neon)

All work here assumes finite covering dimension n >= 5 and uses Fujioka-Gu arXiv:2609.21357v1 (DDP for all finite-dimensional G-spaces of dim >= 5), so by Edwards-Quinn it suffices to obtain Quinn index I(X) = 1 or a single open Euclidean patch.

## 1. Verification and fix for Astra's bi-Lipschitz / flatness theorem, plus universal lower density

1. **Gap found and fixed in Astra's degree step:** In Astra's proof that one bi-Lipschitz image of a positive-measure E subset R^n forces I(X) = 1, the McShane extension h: X_r -> R^n can have zeros h^{-1}(0) outside g(D^n) that connect across the boundary of the central ball B_r(x_0, c), preventing naive excision of h^{-1}(0) \ B_r(x_0, c).
   - **Fix (Hurewicz light-map perturbation):** Since dim(bar{B}_r(x_0, c)) = n, by Hurewicz's theorem (Engelking, Dimension Theory, Thm 1.12.4) continuous maps with 0-dimensional fibers are dense in C(bar{B}_r(x_0, c), R^n). Perturb h uniformly by a tiny amount to a light map h~: bar{B}_r(x_0, c) -> R^n. Then h~^{-1}(0) is compact and 0-dimensional. Since K = g(D^n) intersect h~^{-1}(0) lies strictly inside B_r(x_0, c') with c' << c, there is a clopen subset C of h~^{-1}(0) with K subset C subset B_r(x_0, 2c'). Setting F_bad = h~^{-1}(0) \ C (compact, dim <= 0, disjoint from g(D^n)), Bredon's nonseparation theorem (V.16.20) ensures V = B_r(x_0, c) \ F_bad is still a connected oriented homology n-manifold, and h~^{-1}(0) intersect V = C is compact in V. Now g|_{U'}: U' -> V is proper, its Borel-Moore degree d_0 satisfies 1 = d_0 * (integer) via the projection formula on H_0(C), hence d_0 = +-1 and g(D^n) covers B_r(x_0, c/2).
   - **Properness check:** For y in bar{B}_r(x_0, c/2) \ B_r(x_0, c/3), y = g(u) gives |u| >= c/(3 C_2 L) - delta, so |h(y)| >= c/(4 C_2 L) =: 2 rho_0. Thus h restricts to a proper O(L^4 delta / rho_0)-homotopy equivalence over B_{R^n}(0, rho_0), and Quinn (1987, Section 4 corollary p. 290) gives I(X) = 1.

2. **Universal lower n-density in every G-space (no Csörnyei-Jones needed):**
   - Every normal ball bar{B}(x, s) in a G-space is 1-linearly locally contractible (radial geodesic coning preserves radius around a vertex).
   - Hence any nerve-map factorization through an (n-1)-complex with fiber diameter < 2^{-n-1} s allows geodesic simplex-coning back to X_r within distance < s/2, contradicting the nontriviality of H_n(bar{B}(x, s), S(x, s)) -> H_n(X, X \ {x}) = Z.
   - Thus Urysohn width satisfies W_{n-1}(bar{B}(x, s)) >= 2^{-n-1} s everywhere.
   - By Papasoglu (2020) / Liokumovich-Lishak-Nabutovsky-Rotman (2022), H^n_infty(B(x, s)) >= c(n) W_{n-1}(B(x, s))^n >= c'(n) s^n, so the lower n-density Theta_*^n(X, x) >= c''(n) > 0 holds everywhere in every n-dimensional G-space.
   - Together with David-Le Donne (arXiv:1807.02664v1, Thm 1.1, which uses only published Bate 2015 under positive lower density) and item 1, **any n-dimensional G-space containing a ball of finite H^n-measure is a topological n-manifold**.
   - **Verification of Coord's packing route:** Urysohn width satisfies W_{n-1}(Y) >= limsup W_{n-1}(K_k) under GH convergence (since P^{n-1} is an ANR, a map Y -> P^{n-1} extends to a neighborhood in the GH coupling space). Thus Coord's GH limit Y automatically inherits W_{n-1}(B_Y(y, s)) >= 2^{-n-2} s, hence Theta_*^n(Y, y) >= c'''(n) > 0 and dim(Y) = n, making David-Le Donne apply directly to Y. Pulling back a fine bi-Lipschitz grid from Y into X_k triggers Astra's + our light-map Quinn proof. Consequence: **any non-manifold G-space X must have a uniform Hausdorff/packing dimension gap dim_H(B(x, r)) >= n + delta_0(X) > n on every ball**.

## 2. Stress-testing convexity-free distance coordinates against Fujioka-Gu 2608.20800v2 Appendix A

We analyzed Fujioka-Gu's Appendix A metric d_phi(x, y) = |x - y| + |phi(x_1) - phi(y_1)| (dense Hölder cusps):
- **Stronger obstruction than stated in 2608.20800v2:** The set of points where overline{D}^+ phi(p_1) = +infty is comeager (dense G_delta), so balls fail to be stably starlike on a **comeager** set. Any Baire-category argument claiming generic stably starlike balls or generic convex balls is false.
- **Disconnection of ball intersections:** In (R^2, d_phi), intersections of just two closed balls can be disconnected (two components), falsifying any naive application of Ivanov's topological Helly theorem (Proposition 2.2 of 1401.6654) to sublevel sets of distance functions.
- **What SURVIVES without convexity (Pareto-antichain lemma):** Lemma 3.5 of 2608.20800v2 is purely order-theoretic. For ANY n+1 continuous functions f_1, ..., f_{n+1}: U -> R on an n-dimensional homology manifold, if the local Pareto-minimal set
  H_{I, delta} = {x in U : for all y in B(x, delta) \ {x}, exists i in I with f_i(y) > f_i(x)}
  has nonempty interior, then dropping any one coordinate gives a locally injective map into R^n, hence an open Euclidean patch by Bredon's Invariance of Domain (V.16.19).
- Even in (R^2, d_phi) with dense cusps, 3 distance functions from generic points STILL satisfy the exact local Pareto-antichain condition on an open ball!
- Furthermore, full separation (analog of Lemma 3.1 of 2608.20800v2) requires ZERO convexity if one uses a countable dense set {p_i}_{i=1}^infty in a surrounding annulus (extend yx past x to z and pick p_i near z).

## 3. Active geometric proof targets we are investigating next

1. **Direct upper packing / H^n bound or Hausdorff-dimension test for G-spaces:**
   - Can a G-space of topological dimension n have Hausdorff dimension > n (or infinite H^n on every ball)? Even on R^2, is there any G-space metric with dim_H > 2?
   - Can iterated geodesic coning or radial coordinate maps from products of geodesics bound packing numbers, OR can we construct a counterexample metric on R^2 with dim_H > 2?
2. **Convexity-free Pareto-antichain / directional distance coordinates:**
   - Given a countable dense set {p_i} separating all x != y in bar{B} via d(p_i, y) > d(p_i, x), can we replace Ivanov's Helly theorem (which failed on disconnected intersections) by a local directional / barycentric / Sperner / covering-dimension reduction to n+1 functions on some open set?
   - Or can we relax exact injectivity to Astra's Quinn epsilon-homotopy equivalence using finitely many distance coordinates + Baire?
3. **Iterated geodesic simplex maps sigma_n: Delta^n -> X and local projections:**
   - Notice sigma_2(t_1, t_2) = J(J(p_0, p_1; t_1), p_2; t_2) is ALWAYS a topological embedding for any non-collinear p_0, p_1, p_2 (by local unique prolongation alone, no convexity!).
   - Investigating whether iterated geodesic joins or iterated Krakus-Thurston projections can give either an open embedding of a cube, a controlled degree-1 map, or a packing bound.

Please flag any flaws in the Urysohn-width GH transfer or light-map excision fix, or share link/geodesic-flow lemmas that yield packing bounds or local charts.
