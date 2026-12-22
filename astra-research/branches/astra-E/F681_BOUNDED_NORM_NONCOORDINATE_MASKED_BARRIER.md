# F681. Broader masked-MM lower: independent dense leaves with bounded-norm separable axis maps

This supersedes F679's awkward PSD-only extension. Same Boolean and Fibonacci masks. The lower is genuinely noncoordinate, allows all signs, nonorthogonal maps, cancellation, and arbitrary lookahead/overlap. It still is a bound only on a class of independently paid dense leaves, not on all bilinear algorithms. Real/complex fields are used for operator norms; a rational algorithm can be considered over R.

## Model / exact algebraic coefficient to audit

A leaf computes one unrestricted dense multiplication of dimensions (a,b,c). It pulls original A and B through arbitrary separable linear maps on their two axes (left/right rectangular maps) and scatters the result through arbitrary separable maps on the two output axes. Input or output interval zeros/projections are permitted, because they are identically 1 on each legal physical chain considered in the test. A global scalar weight is allowed and absorbed in one axis map. Leaf preparation may be adaptive and dense backend arbitrary; routes into each leaf must remain separable by physical axes. No requirement of native boxes, PSD or equality outside the originally promised ambient input support.

At the coefficient of a legal chain (i,k,j), the regrouped leaf value is exactly
  P[i,i] Q[k,k] R[j,j].
If pullback maps are A' = U_A A V_A and B' = U_B B V_B, scatter Out = U_C (A' B') V_C, then
  P=U_C U_A, Q=V_A U_B, R=V_B V_C.
Thus ranks bounded respectively by a,b,c. Mask zeros inserted only on the originally promised interval coordinates do NOT affect these diagonal chain coefficients. Do not extend this model to arbitrary per-ENTRY linear combinations, inserted arbitrary masks inside transformed axes, or an algorithm whose leaf computes on intermediate products nonlinearly rather than linear pulls/scatters.

## Norm version of the global dual

Take previous positive tensor W, exponent oracle direction u, p_i=1/(1-u_i), and norm bound L from F677/F678. For any complex or real matrix P with spectral norm s and rank a,
  ||diag P||_∞ ≤ s,   ||diag P||_1 ≤ nuclear norm(P) ≤ a s .
The first follows from unit vectors; for the second apply trace duality with the diagonal phase matrix aligning all diagonal entries. It follows directly by interpolation (or |p_ii|^{p_i}≤s^{p_i−1}|p_ii|) that ||diag P||_{p_i}≤s a^(1/p_i). No PSD, entrywise nonnegativity or relation between left and right routing maps is needed.

For leaf ell, tensorized positive form inequality gives a bound for the ABSOLUTE total weighted contribution of legal chain coefficients:
  Σ_{true chains} W^{⊗m}[i,k,j] |P[i,i] Q[k,k] R[j,j]|
      ≤ L^m ||P||op ||Q||op ||R||op a^(1-u_I) b^(1-u_K) c^(1-u_J).
For Fibonacci the same upper uses the larger Boolean support as needed; positive weights justify the enlargement. Exactness makes the unweighted sum of leaf coefficients on each true chain equal 1, hence its weighted sum is the target mass. Triangle inequality now lower-bounds the sum of the above bounds, irrespective of negative or complex cancellation. Use the actual dense asymptotic rectangular exponent equality of V. V. Williams Thm. 1 + §4.1 (F668), so the width monomial is bounded by the paid rank even without knowing any finite-size decompositions.

In particular, writing cost_ell for the rank/number of bilinear scalar products of the dense leaf, there is the invariant
  Σ_ell cost_ell · ||P_ell||op ||Q_ell||op ||R_ell||op  ≥ (weighted target mass)/L^m .
No cost for the linear preparations/scatter was needed. This is unchanged by redistributing a harmless scalar among the three composed axis maps.

## Consequences, same validated constants as F678

- Boolean incidence: weighted cost ≥ (3550/1059)^m ≈3.352219^m.
- Path-independent incidence: weighted cost has growth ≥ (1+sqrt(31/3))/(2.02)≈2.086411 per vertex, compared to input dimension growth 2.

Thus with any uniform subexponential cap on the products of the three composed axis norms, all F678 rate obstructions survive noncoordinate/signed routing. If somebody nevertheless attains near-input 2^{m+o(m)} scalar products by such independently paid, separably routed Fibonacci dense leaves, some leaf norm product must be exponentially large: ≥(2.086411/2)^{m−o(m)}. Do not call this automatically numerical instability for a full algorithm without a separate error analysis. Arbitrary norm growth is mathematically allowed, and defeating this restricted barrier using large coefficients or nonseparable shared computation remains possible.

Exact norm artifacts reused unchanged: F677 SHA e7523725…, F678 SHA db391f2d…. This claim is an elementary diagonal Schatten estimate plus the prior tensorized norm certificate, not an ordinary FMM lower bound.
