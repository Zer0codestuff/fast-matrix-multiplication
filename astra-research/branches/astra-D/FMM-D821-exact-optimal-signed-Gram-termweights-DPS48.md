# D821 — Exact global optimum for all positive signed-Gram term weights on the fixed DPS48 tape

Fix the public balanced DPS48 4×4 rational real formula in D818–D820 and single out the output coefficient leg C in the weighted Cauchy bound. Among **all** 48 independent positive term weights a_t, the optimal one-macro signed propagation certificate squared is
\[
  \inf_{a_t>0} g(a)^2 = 74+28\sqrt6,
\quad
g(a)^2 =
\lambda_{\max}\!\left(\sum a_t\,(A_t\otimes B_t)(A_t\otimes B_t)^T\right)
\lambda_{\max}\!\left(\sum a_t^{-1} C_t C_t^T\right).
\]
Here A_t,B_t,C_t denote vectorized scalar factor matrices. Thus the exact best **per binary size level** for this one certificate family is \((74+28\sqrt6)^{1/4}\in(3.45556449,3.45556450)\). This is not a lower bound for actual roundoff, for other gauge coordinates, for singled-out A/B, or for sharper certificate classes. The finite-u D820 bounds for the published program are unchanged.

## Exact stationary witness

Let \(\rho_t=\|C_t\|^2\) in the published ordinary coordinates. Put \(r=(6+5\sqrt6)/14\). A minimizing weight vector has \(a_t=r\rho_t\) on the first 32 atoms (physical rank one), and \(a_t=\rho_t\) on the remaining 16 atoms. Common scaling leaves the product unchanged. An algebraic pencil check over \(\mathbb Q(\sqrt6)\) verifies:

- for the pair, largest eigenvalue \(16+7\sqrt6\) of multiplicity 2;
- for the singled-out leg, largest eigenvalue \((-4+35\sqrt6)/19\) of multiplicity 4;
- the average normalized top projectors in the respective 48-dimensional weighted term Grams have identical diagonals, term by term. The common diagonal is \(189/6176-35\sqrt6/6176\) on each first-cohort term and \(1/772+35\sqrt6/3088\) on each remaining term.

To see why this is a global certificate, write \(x_t=\log a_t\). The log of each top eigenvalue is a convex function of x: it is the supremum over unit directions of log-sum-exp of affine functions, omitting vanishing squared projections. For a top eigenvector the log-derivative of \(\lambda_{\max}\) at that active direction equals the squared coordinates of the unit top eigenvector in the weighted term Gram, with signs + for the pair and − for the singled-out leg. At ties any convex combination gives a subgradient; take the uniform density on each full top eigenspace. The asserted diagonal agreement makes zero a subgradient of the total log objective, so the displayed feasible vector is globally minimizing without restricting the weights to the two cohorts. The eigenvalue product is exactly \(74+28\sqrt6\).

## Exact certificate method and checks

For rational raw pair Gram H and diagonal D of the nominated weights, the normalized symmetric Gram is \(D^{1/2} H D^{1/2}\). Prove the nominated top eigenvalue \(\lambda\) by semidefinite elimination in \(\lambda D^{-1}-H\), and then compute the basis Y of the right kernel of \(HD-\lambda I\), which is similar to the symmetric Gram's kernel. The d-dimensional normalized projector has diagonal \(D_{ii} [Y(Y^T D Y)^{-1}Y^T]_{ii}/d\). Doing this exactly on both sides uses a quadratic field, not transcendental logarithms or numerical eigenspace choices. Square roots from the similarity never enter the verification. The exact PSD ranks are 46 and 44; all 48 gradient-coordinate comparisons are exact.

Replay: verify_D821_DPS48_exact_optimal_signed_weights.py, output verify-D821-DPS48-exact-optimal-signed-weights.json. The auxiliary symbolic pencil reconnaissance is separate and not needed for this certificate. General spectral convexity is standard; the new part is the closed expression and exact all-term optimality at this fixed DPS48 coefficient table. Different physical gauges can already decrease this certificate in numerical scouts, so a fixed-gauge claim must not be conflated with a full gauge optimum.
