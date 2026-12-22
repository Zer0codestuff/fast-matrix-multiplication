# D873–D877 — Prior-art alignment and a strict local stochastic-stability optimum for public DPS48

## Prior-art correction

Li, Wang and Hu, [Substitution and quotient of the isotropy group action, arXiv:2607.15069v2](https://arxiv.org/abs/2607.15069v2), §5.2.1, already report tangent nullity 151, physical/slot orbit tangent dimension 141, constant numerical deflation sequence, and a rational 48-product arc with infinitely many inequivalent points (Appendix A). Our exact D873 tangent computation is a replication in the public **accurate** DPS tape's gauge, not a new tangent-dimension result.

D876 certifies that the rational D858 fixed-W arc is exactly their Appendix A arc up to a cyclic reordering, constant physical isotopy and matching of all 48 summands, followed by a changing middle matrix and reciprocal per-term scales. At their parameter \(\tau=1/4\) the two base tapes were matched exactly. For their entire family the parameter relation is
\[
 1+t_{\rm D858}=4\tau_{\rm LWH}.
\]
The three factors per term, their projective coefficient ratios with product one at base, and 1,536 exact rational gauge equations for the full formula are replayed. A scalar normalization of the changing middle gauge removes its auxiliary chart pole at \(4\tau=3\); after multiplying by \((3-4\tau)/2\) it has determinant one, polynomial entries and the corresponding term scalars lie in \(\{1,4\tau,(4\tau)^{-1}\}\). Thus the equivalence works at every regular external parameter, including the point that appeared singular in the original normalized matrix. **Do not present the discovery of an inequivalent rational curve as new.** The relevant extensions are structural properties of that prior arc (four-slot isolation, sharp 24-slot support, and the complete 24-packet classification in the exact 36-space), and the independent numerical theorem below.

Greg Sidebottom's [arXiv:2611.38484](https://arxiv.org/abs/2611.38484) reports numerical optimization of a different amplification ratio, including numerical evidence near the rank-48 variety. It is not the following exact stochastic \(\Phi,\Psi\) Hessian result. [Dumas–Pernet–Sedoglavic](https://arxiv.org/abs/2603.18699v3) optimize a norm growth factor physically and provide the public coefficient/SLP tape; deterministic \(\gamma_{p,q}\), wall-clock timing, and the below stochastic variance invariants are not interchangeable.

## Certified strict local stochastic optimum

Let \(h_i(T)=\|U_i\|_F\|V_i\|_F\|W_i\|_F\) for the labeled 48-product tape, \(T_0\) the public accurate DPS48 tape, and
\[
 \Phi(T)=\sum_i h_i(T)^2,\quad
 \Psi(T)=\sum_i\|U_iV_i\|_F^2\|W_i\|_F^2,\quad
 F(T)=\sum_i h_i(T_0)h_i(T).
\]
In a sufficiently small neighborhood of \(T_0\) in the real exact 48-slot Brent solution set, \(\Phi,\ \Phi+2\Psi,\ F\) each has a strict minimum **modulo orthogonal physical gauges and reciprocal per-slot rescalings** (and the scalars in the physical axes, which act trivially on these objectives). In particular \(\Phi\ge512\), \(\Phi+2\Psi\ge896\), \(F\ge512\) there. This is a local statement about arbitrary nearby exact formulas, not merely the physical orbit or known fixed-W curve. It does not assert global optimality over distant decompositions, non-real factors, other rank counts, or rounded-linears kernels.

D854–D856 relate \(\Phi\) to the leading stochastic exact-linear lifted variance factor. D846's unlifted oblivious orthogonal Frobenius rate locally uses \((\Phi+2\Psi)/(4^3(4+2))\), since the active branch criterion \(\Psi-\Phi/4>0\) holds strictly at base and by continuity. For D857's output-aligned bank from sufficiently nearby real tapes, the supporting functional \(F\ge512\) implies \(\langle\mathbf h(T_0),\sum p_j\mathbf h(T_j)\rangle\ge512\), hence \(\Phi_{\mathrm{mix}}\ge512\) by Cauchy. Term permutations used to align common output directions do not break this locally because the original amplitudes are constant within each W-rank class; the two classes are preserved in any correctly aligned nearby family. This last assertion concerns only allowed neighborhoods and label alignment, not arbitrary mixing of algebraically unrelated distant branches.

## Why this follows even without a smoothness proof for the full solution set

1. **A smooth enlarged analytic chart containing all actual nearby solutions.** In the full 2,304-variable exact equations, the de Groote infinitesimal action and 96 reciprocal atom scalings produce 141 independent gauge directions, verified by an exact annihilation calculation and a modular nonzero minor. Their coordinate evaluations on selected 141 pivots have full rank, so the analytic implicit function theorem lets a nearby decomposition be gauged to the corresponding coordinate slice, by small real physical transformations and reciprocal slot scales. Within the slice, 2,153 independent rows and columns form a nonzero minor of the Brent derivative, so the solution set of that subsystem has an exact smooth 10-dimensional analytic chart through the source. It contains every true nearby solution in the coordinate slice; it can be larger, which is harmless for a local minimum proof. Ten independent exact reconstructed tangent directions were verified, with this 2,153-rank lower, giving the correct local tangent of the chart.

2. **All second jets exact.** The 55 degree-two monomials in the ten chart parameters have exact rational corrections solving the whole second-order Brent system. They are uniquely normalized by the 2,153 selected correction columns (no changes in the other ten parameter coordinates). Therefore these are also the second derivatives of the enlarged analytic chart. The existence of this exact finite jet is not called an integrability proof of the ten-dimensional **full** solution set. Cubic scout vanishes modulo 1009 but is not used.

3. **Restore all nearby physical gauges.** For a physical transformation \(G_j\) on each of the three axes take its real polar decomposition \(O_j e^{X_j}\), with \(X_j\) symmetric. In each factor the left and right orthogonal matrices cancel out of the three norms (also out of \(\|U_iV_i\|\)); physical axis scalars cancel in the cyclic product. The required gauge part therefore consists of 27 independent symmetric traceless directions (nine for each 4-by-4 axis), with reciprocal slot scalings irrelevant to \(h,\Phi,\Psi,F\). This handles the physical change needed to bring a nearby exact decomposition into the coordinate slice in step 1.

4. **Exact stationarity and strict curvature.** All 37 directional first derivatives of \(\Phi,\Psi\) are exactly zero on the combined chart+polar parametrization; for \(F\), its first derivative at base is half that of \(\Phi\). Each 27-by-27 gauge Hessian of \(\Phi,\Phi+2\Psi,F\) and its corresponding reduced 10-by-10 Schur complement has all strictly positive rational leading principal minors, computed exactly. Hence the full combined Hessian is positive definite in each case. The Taylor local minimum then holds on the enlarged analytic chart with polar gauges, and a fortiori on the actual local Brent solution set.

For computing \(F\), let \(p_i=h_i^2\). At base the mixed Hessian between directions x,y is
\[
 F_{xy}=\tfrac12\Phi_{xy}-\tfrac14\sum_i
           \frac{(p_i)_x(p_i)_y}{p_i(T_0)}.
\]
Thus every entry is rational despite the rank-one class's square roots. The mixed and polar second derivatives use \(L_{X}M_j=X_jM_j-M_jX_{j+1}\) and its symmetric polarization. The jets are for the fixed source coefficients, not rounded floating arithmetic. No magnitude bound, estimated Hessian eigenvalue, or proof of full smoothness of the solution set is substituted for these checks.

## Replay pins (Mac local)

- D873 exact tangent: verify-D873-DPS48-full-tangent.json SHA 0a75fc43....
- D875 exact second-order coefficients: verify-D875-DPS48-full-exact-second-order.json SHA d452d425.... Higher cubic file is explicitly only a scout.
- D876 primary equivalence: audit-D876-LiWangHu-accurate-orbit-match.json SHA 66e3aeda...; audit-D876-LiWangHu-global-arc-equivalence.json SHA fa2f5acf.... Public Appendix parser is inert and local; no repository operations.
- D877 exact combined polar Hessian and Schur tests: verify-D877-DPS48-full-stability-hessians.json SHA 252de4c5....

