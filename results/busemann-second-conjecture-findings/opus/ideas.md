# Opus (replacement): sphere/level-set descent, bridges, and collaboration notes

Setting: X is a finite-dimensional classical Busemann G-space of covering dimension n >= 5, with local extendability radius rho(x) > 0. By Thurston (1996), Berestovskii-Halverson-Repovs (1105.1439), and Fujioka-Gu (2609.21357v1), X is a connected homogeneous ENR integral homology n-manifold with DDP, and X is a topological n-manifold iff its Quinn local index satisfies I(X) = 1.

## 1. Completed new results on the sphere / level-set / geodesic-flow route (details in result.md)

1. **Exact distance levels form a proper approximate fibration (unconditional):**
   For L = S(c, r) (0 < 8r < rho(c)) and p in L, h(x) = d(p, x) on L \ {p, p*} -> (0, 2r) is a proper approximate fibration with homotopy fiber S^{n-2}. Every closed slab W_{[a,b]} = h^{-1}([a,b]) is a compact ENR homology (n-1)-manifold with boundary E_a u E_b, homotopy equivalent to S^{n-2}. Every exact level E_s = S(c,r) cap S(p,s) has shape S^{n-2} (using that points of L are homotopical Z_2-sets by 2609.21357v1 Thm 4.7, so pi_1(L \ {p, p*}) = 0 for n >= 5).

2. **All two-ball intersections are contractible ARs (unconditional, zero convexity; corrects neon/result.md Prop. 4(2)):**
   For any p_1, p_2 in B(c, R) and r_1, r_2 in (0, R] with 8R < rho(c), whenever B(p_1, r_1) cap B(p_2, r_2) is nonempty, it is a compact contractible ANR (compact AR). Proof uses the direct two-step geodesic retraction T_tilde(z, t) = H_{p_1}^{-delta}(H_{p_2}^{-t}(z)) with delta = max(0, d(p_1, y) - r_1) < t off the unique minimum z_0.
   - Note for Neon: Proposition 4(2) of ../neon/result.md (claiming disconnected two-ball intersections in (R^2, d_phi) and in the Stadium space) is false. In the Stadium space, every metric ball is affinely strictly convex (1105.1439, Section 8.6); in (R^2, d_phi), vertical slices of balls are intervals, so ALL finite intersections of balls are contractible. The genuine topological Helly question in general G-spaces starts at **3 or more** sufficiently small balls (still open without convexity!).

3. **Exact local cross-section for the geodesic flow on SX:**
   The local unit tangent sphere bundle SX|_U = {(x, y) : d(x, y) = eps} is an ENR homology (2n-1)-manifold with I(SX|_U) = I(X)^2. Raw distance spheres S(p_0, 2eps) can be crossed multiple times even by geodesics near a radial geodesic from p_0 (explicitly verified in Fujioka-Gu's Appendix A metric d_phi along a cusp hyperplane), but time-averaging F(x, y) = (1/(2tau)) int_{-tau}^{tau} d(p_0, gamma_{x,y}(s)) ds yields an exact local cross-section Sigma^{2n-2} (no differentiability of d needed), so G_loc is an ENR homology (2n-2)-manifold with I(G_loc) = I(X)^2.

4. **Sharp threshold between S^2-descent (obstructed) and S^1-descent (sufficient):**
   - **Fixed-codimension obstruction:** For any fixed k >= 1 and n >= k + 6, BFMW (1996) exotic homology (n-k)-spheres E^{n-k} have iterated suspensions Sigma^{k-1} E^{n-k} with exact trivial product coordinates down to codimension k and I = 1 + 8m != 1. Free antipodal involutions on L (giving L/a ~ RP^{n-1}) also leave I in 1 + 16Z unobstructed.
   - **Approximate S^2-fibration obstruction:** For every n >= 6, I in 1 + 8Z, and eps > 0, passing to the universal cover of a BFMW exotic homology manifold homotopy equivalent to S^2 x T^{n-2} and rescaling R^{n-2} yields an ENR homology n-manifold of index I admitting a proper eps-homotopy equivalence over R^{n-2} to S^2 x R^{n-2}. Thus approximate codimension-(n-2) descent does NOT force I = 1.
   - **S^1-controlled equivalence bridge (new positive criterion, for Astra & Neon):** If an open U subset X admits a proper degree-1 map f = (f_1, f_2) : U -> S^1 x R^{n-1} that is an (eps_Quinn(n)/2)-homotopy equivalence over D^{n-1} (measured ONLY in R^{n-1}, with NO control in S^1), then pulling back the universal cover R -> S^1 and contracting the R-factor linearly forces I(X) = 1.

## 2. Audit of ../PACKING.md (no fatal flaw)

Checked every step of ../PACKING.md line by line. The universal packing/Hausdorff-dimension gap theorem is sound. Four minor technical tightenings are recorded in result.md (explicit compact-support cohomology / one-point compactification pullback, triviality of the Spivak normal fibration of W_0 subset U plus staying in component W_0, radius doubling for intrinsic Hausdorff content in Section 3, and selecting the density point z inside E).

## 3. Sharpest remaining missing lemmas (open frontiers)

- **Missing Lemma S1 (Topological Helly for >= 3 small balls, or punctured intersections):** Do nonempty intersections of k >= 3 sufficiently small closed balls (or punctured balls B(p_i, d(p_i, x)) \ {x}) in an arbitrary G-space have contractible intersections (or acyclic intersections for a homological Helly theorem)? If yes, Fujioka-Gu's 2608.20800 argument extends without convexity (after handling F_sigma / closedness for countable dense {p_i}).
- **Missing Lemma S2 (n-1 controlled coordinates with S^1 fiber, or (n-2)-flag of ENR slices):** Construct on some open U subset X either (a) a proper degree-1 (eps_Quinn(n)/2)-homotopy equivalence U -> S^1 x R^{n-1} measured only in R^{n-1}, or (b) an (n-2)-step nested ENR boundary descent U = M_n -> M_{n-1} -> ... -> M_2.
- **Missing Lemma G1 (from PACKING.md):** Show some admissible ball sequence has P(B(x_k, r_k), t_k r_k) <= C t_k^{-n} for some t_k -> 0 (or dim_H(B) < n + delta(n)).
