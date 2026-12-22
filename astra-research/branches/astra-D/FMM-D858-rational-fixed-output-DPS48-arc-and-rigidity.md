# D858 — A rational, locally exhaustive fixed-output DPS48 deformation with negative descent controls

This is a fixed-output local result for the **public DPS48 coefficient tape**. It finds a genuine nongauge family of exact 4-by-4, 48-product formulas. No formula of length 47, globally smaller stability invariant, new best existing output formula, border-rank gain, or claim about unrelated components follows. The archive is local only pending independent scrutiny.

## 1. Exact family, not only a formal jet

Scale all first, second, third coefficient legs by the common respective denominators \((1,4,4)\), and let \(q_0\) be the concatenated scaled U,V factors in slot order \((U_i[:],V_i[:])\). Hold the W factors **literally fixed**. The first-variation equations are linear in 1,536 U/V variables. There are 63 exact gauge directions: 16 middle physical matrix directions and 48 reciprocal per-term scales, with one common-scalar dependence. An explicit modular rank of 63 at the exact gauge coefficient matrix proves no further dependence over Q. The derivative of the 4,096 tensor equations has rank at least 1,472 mod 1009. Setting the 63 independent gauge pivot coordinates fixed leaves only one possible tangent direction modulo gauge. The replay reconstructs a short integer generator \(q_1\) and checks the 4,096 **exact** linear equations, so the remaining dimension is exactly one over Q and C (not a bad-prime indication).

The quadratic residual of the tangent has 203 nonzero entries, so the straight line is not the family. Solving exact gauge-fixed higher-order variations with one tangent coordinate used as the parameter yields a short integer \(q_2\), followed by alternating \(-q_2,q_2,\ldots\) through degree 12. The proposed resummation is
\[
 q(t)=q_0+tq_1+\frac{t^2}{1+t}q_2,\qquad t\ne -1.
\]
It is certified by checking **all five coefficient layers** in the polynomial Brent equations after multiplication by \((1+t)^2\); the right-hand side is precisely the original tensor times \((1+t)^2\), not the unchanged constant tensor. Thus exact for every rational t except the pole, and over \(\mathbb R,\mathbb C\) as well. The sparse lists \(q_1,q_2\), common denominators and coordinate pivots are in the local certificate. The output-factor ranks, term count and interpretation are unchanged; no rank conclusion is inferred from cancellation of leading numerator coefficients at the pole.

The local chart describes **all** nearby fixed-W solutions modulo the 63 gauges. Their coordinate evaluations on the fixed pivot set have invertible differential; choose those 63 parameters in the middle GL and the per-slot scale torus to achieve the coordinate gauge fix by the analytic implicit function theorem. In that coordinate slice, choose one additional coordinate where \(q_1\) is nonzero as the local parameter. The derivative in the remaining 1,472 variables is invertible on a selected subsystem of 1,472 Brent equations, certified by the nonzero modular minor from the jet fixture. Hence the IFT gives a unique local solution to that subsystem for each t, and the explicit rational arc solves all equations and thus exhausts the full fixed-W solutions in that neighborhood. This is a local statement and does not assert that the rational curve is the whole algebraic fixed-W fiber or determine disconnected solutions.

If an infinitesimal external physical gauge from the full physical group preserves W projectively, the relation \(XW_i-W_iY=\mu_iW_i\) holds for each slot. This linear system on \(16+16+48=80\) variables has rank at least 78 mod 1009, and the two scalar directions give a known upper of 78. Thus its only exact directions are the two scalar outer factors. Reciprocal term scalings can absorb them in the fixed-W slice. The new arc's tangent is therefore not a physical-gauge-only direction. This says nothing about a far-away discrete isotropy permuting the slots.

## 2. Neither direct flip contact nor pairspan deletion

For each of three factor axes, compare all \(\binom{48}{2}=1128\) pairs on the rational arc. A projective collision requires their cleared homogeneous 2-by-2 coordinate minors all vanish at the parameter. At each pair, the gcd of these univariate polynomials after removing factors \(t+1\) is a nonzero constant. Thus no proportional factors for any \(t\in\mathbb C\setminus\{-1\}\). For each paired axis, exact 48-by-48 univariate minors of the 256-by-48 pair-factor matrix have gcd a nonzero constant after removing factors \(t+1\): one minor for UV and VW, two for WU. A direct coefficient reassignment that would delete an atom by a linear relation in one of these pairspans is therefore impossible anywhere on this arc. More general nonlinear multi-term recompression, the pole boundary, and other components are outside this certificate.

## 3. Exact stability comparison, including the lane supporting functional

In the printed coordinate gauge,
\[
 \Phi(t)-512
 =\frac{16t^2(9t^2+26t+25)}{(1+t)^2}.
\]
The inner quadratic has discriminant \(-224\), so this is strictly positive on real \(t\ne0,-1\). This printed-gauge inequality alone would **not** preclude a favorable physical reconditioning. For a neighborhood of t=0, compute instead the joint Hessian using the t direction and 27 symmetric-traceless polar directions of the full physical GL product. Orthogonal factors leave every individual amplitude unchanged; scalar physical factors mutually cancel in the cyclic product. The normalized first derivatives are all zero. The 27-by-27 gauge block is positive definite by exact rational positive leading minors. Schur complements for the t variable are:
\[
 \begin{array}{c|c|c|c}
 \text{objective}& \text{raw }tt&\text{gauge correction}&\text{reduced }tt\\
 \Phi=\sum h_i^2&800&544&256\\
 F=\sum_i h_i(0)h_i(t,\mathrm{gauge})&336&240&96
 \end{array}
\]
For \(F\), this uses the rational identities \(h_i^0 \partial h_i=\partial(h_i^2)/2\) and \(h_i^0\partial^2 h_i=\partial^2(h_i^2)/2-\partial(h_i^2)\partial(h_i^2)/(4h_i(0)^2)\). Thus both are strict local minima after physical gauge modulo orthogonal and scalar directions. The positive \(F\)-Hessian matters for D857: each sufficiently nearby lane amplitude vector satisfies \(\langle\mathbf h(0),\mathbf h_{\rm lane}\rangle\ge\|\mathbf h(0)\|^2\), with the same label alignment convention. The base amplitudes are constant within each W-rank class, so permutations preserving that rank do not break this supporting hyperplane. Convex mixing of those nearby lanes cannot beat 512. This is **local** in the rational parameter and polar gauge; it does not certify the orbit minimum of every far chart along the rational arc.

To replay the joint gauge Hessians, a symmetric tangent \(X_j\) acts by \(D_j U=X_j U-U X_{j+1}\) and is self-adjoint on that Frobenius coefficient space; accordingly \(\partial^2\|U\|^2\) in two polar directions is \(4\langle D U,D' U\rangle\). Mixed chart/polar derivative is likewise \(4\langle \dot U,D U\rangle\). Sum the product-rule terms over all three legs, with the arc's t-only second derivative from the exact printed formula. The 27-dimensional positive definiteness is exact, not an approximate checker. No claim is made that the physical Hessian controls unrelated new scalar tapes.

## Reproduction pins

- verify_D858_fixed_output_dps_tangent.py / verify-D858-fixed-output-dps-tangent.json: gauge rank, exact tangent and first nonzero quadratic term.
- verify_D858_fixed_output_dps_jets.py / verify-D858-fixed-output-dps-jets.json: exact short jets with an invertible selected Jacobian minor; jets only motivate the formula.
- verify_D858_fixed_output_dps_arc.py / verify-D858-fixed-output-dps-arc.json: complete rational identity; stabilizer; all factor collision and full pair-rank gates; printed Phi.
- verify_D858_fixed_output_dps_stability.py / verify-D858-fixed-output-dps-stability.json: two positive Schur tests for the full polar gauge and the arc.

Original tape: [Dumas–Pernet–Sedoglavic DPS48](https://arxiv.org/abs/2603.18699v3), exact public arrays pinned in D819. The above tests do not establish literature novelty or exhaust the output-aligned global family.

