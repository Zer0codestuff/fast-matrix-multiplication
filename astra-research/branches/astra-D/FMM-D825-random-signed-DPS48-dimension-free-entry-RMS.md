# D825 — Dimension-independent per-entry RMS for the randomized rank-48 DPS program

Recursively use the published real dyadic DPS48 4×4 straight-line program. Before each macro call, independently sample three uniform real signed permutation matrices \(R,S,T\) of order 4. On that call's **block indices**, compute the transformed product on \(R A S^T,S B T^T\), then undo the output permutation/sign with \(R^T\) on the left and T on the right. This is the exact-case **RandABC** wrapper of [Malik–Becker, Definition 2/Eq. 8 and recursive algorithm](https://arxiv.org/pdf/1905.07439v3#page=5), not a newly invented randomization. Changes are exact sign/permutation operations, so no scalar multiplication count or add/sub path of the published 48-product core changes. Draws are uniform conditional on previous history, independent of input values. Random bits and data movement are not free in runtime; no measured speed claim.

Use the D823–D824 conditional unbiased rounding model, with conditional innovation variance at most \(u^2|z|^2\) at exact local pre-round z, exact dyadic shifts and no overflow or underflow. In **joint expectation over the random orientations and the rounding**, on \(N=4^k\) and for arbitrary fixed input matrices, the theorem gives
\[
  \big(\mathbb E|\widehat C_{ij}-(AB)_{ij}|^2\big)^{1/2}
  \le 17u\|A\|_F\|B\|_F \quad(u\le 2^{-8})
\]
for each fixed entry separately, and
\[
  \big(\mathbb E\|\widehat C-AB\|_F^2\big)^{1/2}
  \le 13u(1.318)^{2k}\|A\|_F\|B\|_F\quad(u\le2^{-8}).
\]
For \(u\le1/16\) the respective certified bounds are \(18u\|A\|\|B\|\) and \(13u(1.332)^{2k}\|A\|\|B\|\); this includes normal-range ideal adjacent-neighbor E4M3 stochastic rounding as qualified in D824. The entrywise dimension-independent bound extends to any size by zero padding. It is not the RMS of the maximum entry, not relative entrywise error normalized by the true output entry, not RNE, and not a result for a single fixed seed schedule uniformly over all inputs. There is no measured hardware claim.

## 1. Conditional recursion carries through the RandABC wrapper

Upon conditioning on a node's three orientations and rounded parent input maps, every child output remains centered at the exact product of its actual transformed inputs by D823, now also conditioning over its independent future orientations. The per-child RMS bounds hold under this conditional law, and the centered differences of different children are orthogonal with the sequential filtration. The unpermuted output is likewise centered at the exact untransformed parent product. Frobenius norm is unchanged when undoing the signed row/column permutations. A particular output entry maps to a particular randomized local output block and the same intra-block position, up to exact sign.

Use the same DAG-confirmed PSD envelopes of D823, rather than a heuristic random-error correlation assumption. For term t, let \(M_t^A,M_t^B\) be the conditional second-moment input-form Gram envelopes, each equal to its signed rank-one Gram at u=0. Let \(L_x\) denote one output-block rounding variance envelope on the vector of child product entries (48 coordinates), and \(L=\sum_x L_x\). For Frobenius, the conditional child-error weights are \(w_t=\|W_t\|^2+L_{tt}\). For a specific *local* block x they are \(w_{t,x}=W_t[x]^2+(L_x)_{tt}\). The propagation bound is the largest eigenvalue of the Gram operator
\[
  \sum_t w_t(M_t^A\otimes M_t^B)
\]
(or the local-x version) after averaging its physical conjugations. This order matters: bound the eigenvalue **after** averaging the operator, not the average of individual top eigenvalues. The test against the fixed untransformed two input block Grams is linear in that operator, so expectation commutes before taking the norm bound.

## 2. Exact finite twirl on shared physical indices

In the two-input pair coordinate write \((i,j,h,\ell)\) for A(i,j) times B(h,ℓ). One conjugation multiplies that coordinate by the product of signs at i (R), j and h (S), and ℓ (T). Independent uniform signs force i=i′ and ℓ=ℓ′ for a surviving Gram entry. The shared signs force either j=h and j′=h′, or either order of the same distinct unordered pair \(\{j,h\}=\{j',h'\}\). These are the only survivors. The middle permutations then split each block on the inner pair index into:

- the four diagonal pairs \((j,j)\), common diagonal a and common off-diagonal b;
- the two ordered versions of each distinct pair \(\{j,h\}\), common diagonal c and common swap d.

The eigenvalues are \(a+3b,\ a-b,\ c+d,\ c-d\) (multiplicities 1,3,6,6 on the 16-dimensional inner pair). For the tensor products of symmetric matrices in this proof d=b. For Frobenius the outside i and ℓ are uniform, and one gets the same block for each i,ℓ. At u=0 the exact coefficients are (a,b,c,d)=(5/2,1/6,11/6,1/6), so the four values are **3, 7/3, 2, 5/3**.

For a fixed original output row and column, let p,q be its local coordinates after external permutations. The value of the local weight is \(w_{t,(p,q)}\), so it is important to average jointly with the local input-pair block. If the original A row matches the original output row, the local row i equals p; otherwise i is uniform among the three labels unequal to p. Similarly ℓ is either q or uniform over its other three labels. Average each case jointly over p,q (uniform over 16 possibilities) and then over these conditional i and ℓ sets. Thus there are four outer block classes, each having the above four inner eigenvalues. At u=0 their ordered lists (neither, column only, row only, both) are
\[
 (5/36,89/864,25/288,119/1728),\quad
 (5/24,17/96,5/32,9/64),\quad
 (5/24,17/96,5/32,9/64),\quad
 (1/2,11/32,9/32,13/64).
\]
So the largest entrywise variance amplification is **1/2**, not a number inflated by averaging the maximum over hypothetical output locations. At both nonzero precision endpoints tested it remains strictly below one.

## 3. Additive forcing and finite-u estimates

The output innovations on the exact child products have variance bounded by \(\lambda_{\max}(L)\) (or \(\lambda_{\max}(L_x)\)) times the sum over children of their exact perturbed-product squared norms. The input-transform perturbation through the exact reconstruction is bounded by the squared output map norm times
\[
 \sum_t \operatorname{tr}\big(P_A\otimes P_B\,[M_t^A\otimes M_t^B-U_tU_t^T\otimes V_tV_t^T]\big).
\]
For a single output block its exact output row norm is used, not the full map norm. Averaging these two PSD operators uses the same twirl, including conditional output location in the single-entry case. Path depths and relative innovation envelopes are those of the pinned D819/D823 SLP; taking the final coefficient absolute values instead of preserving path cancellations in the perturbation bound would not justify the theorem.

For normalized squared RMS write \(E_k\le f E_{k-1}+h\), \(E_0\le u^2\). The coefficients of the underlying amplification matrices are PSD polynomials in u² and those of the forcing vanish at u=0, so a fixed exact certificate at \(u_0\) gives a uniform bound via \(f(u)\le f(u_0)\), \(h(u)\le(u/u_0)^2 h(u_0)\). For Frobenius use the geometric growth bound \(f^k[u^2+h/(f-1)]\). For a fixed entry f<1 gives \(E_k\le\max(u^2,h/(1-f))\) for every k. Taking square roots and rounding the resulting rationally checked bounds outward gives the stated prefactors and bases. At the precision endpoints the positive finite-u margins below 1 are part of the exact certificate.

## Prior and replay

[RandABC](https://arxiv.org/abs/1905.07439) already wraps bilinear schemes in exactly this family of independent signed permutations, including exact Strassen in their recursive numerical experiments. Their floating-point Proposition 10 inherits the standard Frobenius rounding envelope, not the signed conditional second-moment contraction proved here. The claimed result is the exact **new variance analysis** on the published 48-product DPS core and dimension-independent fixed-entry RMS under the stated stochastic arithmetic, not priority on the wrapping or random schedule. General stochastic variance/martingale analysis is prior (e.g. [Sum-Product Algorithms under Stochastic Rounding](https://epubs.siam.org/doi/10.1137/24M1710966)).

Replay verify_D825_DPS48_random_signed_orientation_variance.py and verify-D825-DPS48-random-signed-orientation-variance.json evaluate all four outer classes with exact rational PSD/eigenvalue comparisons. An independent index check in verify_D825_twirl_indexing_direct_permutations.py exhausts the 24³ external/middle permutation triples used in each matched fixture equality and directly verifies sign cancellations. It compares 32 conditional-entry/Frobenius equalities on unrelated PSD fixtures with nonconstant output weights; that validates the case indexing rather than serving as a proof of the general algebra.
