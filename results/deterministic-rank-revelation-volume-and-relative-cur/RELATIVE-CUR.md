# Deterministic near-matrix-multiplication CUR with optimal-order actual row and column counts

25 December 2026. **Constructive numerical theorem: optimal-order actual-column/row CUR.** For arbitrary complex compact dyadic m-by-n A, rank target 1<=r<=min(m,n), 0<eps,eta<1/2, write N=max(m,n), E=||A-A_r||_F², where A_r is any best rank-r approximation. In deterministic bit work

    N^(a+o(1)) poly(Lenc, log(N/(eps eta)))

with arbitrary fixed exponent slack and any admitted exact bounded-integer matrix multiplication exponent a, output actual column indices J and actual row indices I, with

    |J|<=min(n,O(r/eps)),  |I|<=min(m,O(r/eps)),
    ||A-A[:,J] U A[I,:]||_F² <= (1+eps) E + eta||A||_F²,       (A)

and a compact dyadic FACTORIZED core U of rank at most r, not a dense intermediate or an arbitrary linear sketch. The returned rank bound is literal even if tiny singular values vanish. Column-only rank-r reconstruction has the same guarantee. If a positive lower bound gamma on E/||A||_F² is supplied, choose the additive floor eta<=eps gamma/2 and allocate half eps internally, obtaining true (1+eps) relative CUR with only polynomial dependence on log(1/gamma). No hidden polynomial in eps^-1 in the time exponent/prefactor except dimension-limited row/column counts (log precision suffices for the arithmetic once ordinary dimensions are fixed). No arbitrary exact relative guarantee when the tail is below the specified floor, no claim of input-sparsity time, no new ordinary MM exponent, no hardware timing. Rank-zero returns zero; all scaling by compact powers of two is literal. Both real and complex coefficients allowed.

**Prior gate:** Boutsidis--Woodruff, *Optimal CUR Matrix Decompositions* (SICOMP 2017), https://arxiv.org/abs/1405.7910v2, Algorithm 4 and §§7.2--7.3, deterministic optimal-order O(r/eps) columns/rows and rank-r core, arithmetic O(m n³ r/eps) in that version. Their randomized input-sparsity-time algorithm is a stronger sparse/low-rank running-time interface and explicitly NOT claimed improved here. Guruswami--Sinop SODA2012 https://arxiv.org/abs/1104.1732 deterministic volume subset error bound, larger polynomial cost. Boutsidis--Drineas--Magdon-Ismail near-optimal CSS, McCurdy NIPS18 deterministic ridge leverage (https://papers.neurips.cc/paper_files/paper/2018/hash/e1d5be1c7f2f456670de3d53c7b54f4a-Abstract.html), Cortinovis--Kressner 1908.06059 deterministic Frobenius/CUR, LAA 2025 *Close to optimal column approximation using a single SVD*, SIAM 2026 adaptive randomized pivoting and volume sampling, 2610.08576 FDVS for the inverse-trace coefficient objective, and Poulson 1905.00165 direct signed LDL DPP sampling all credited. Classical DPP determinantal marginal laws and spectral cardinality are prior. The new mechanism is to differentiate a DPP along virtual low-rank target columns and use an exponentially tilted cardinality law as a simultaneous deterministic prefix potential; recursively batch the few signed Schur jets with logarithmic precision and then use the two-sided weighted cross-error inequality. It is not a new existence/optimality claim for CUR cardinality, DPP determinant identity, or a method for estimating arbitrary determinants. Recent arXiv/GitHub/2025--26 primary scope search found no deterministic near-MM full relative-plus-floor CUR with this optimal-order number of actual indices. The related [coordinate RRQR](COORDINATE-RRQR.md) and [thin volume selection](THIN-VOLUME-SELECTION.md) proofs use small-jet conditioning; this theorem explicitly reproves its recursive perturbation principle. Ordinary deterministic normwise SVD and certified bounded inverse are the already verified public/sourced numerical primitives; No approximation of arbitrary determinants is asserted.

## 1. Analytic target-loss generating law

First consider exact normalized A and any given near-top-r right frame W of size n-by-r with ||W||<=1.01 and nearly orthonormal columns. We will choose W from an ordinary numerical SVD in §5. Choose positive dyadic lambda, and a positive dyadic SQUARE delta (thus sqrt(delta) dyadic), with

    lambda*r/(64n) <= delta <= lambda*r/(16n).

Define a lifted full-column-rank bank and a virtual target bank

    B=[A; sqrt(delta) I_n],   Y=[A W;0],
    M=B B*+lambda I_(m+n),   G=B* B.

The extra vectors only regularize the analytical and actual least-squares subproblem; no extra physical index is ever returned. Let p be the L-ensemble DPP on physical coordinates with L=G/lambda: p(J)=det(L[J,J])/det(I+L). It is positive for EVERY subset because G positive definite, including empty set. Its inclusion kernel K=G(G+lambda I)^-1=B* M^-1 B, with eigenvalues strictly between zero and one. For each J let

    g(J)=||(I-P_(B_J))Y||_F²,

where P_(B_J) is the Euclidean orthogonal projector onto those lifted columns (empty set gives zero projector). Define an auxiliary analytic law p_t, t>=0, on physical subsets by augmenting the DPP with virtual columns sqrt(t)Y (on independent additional labels) and then marginalizing those virtual labels. No algorithm samples from this law. Its physical inclusion kernel is

    K(t)=B* (M+t YY*)^-1 B,
    K'(0)=-B* M^-1 Y Y* M^-1 B.                         (1)

This follows from the usual L-to-K identity on the enlarged bank, then restricting the inclusion kernel to physical coordinates. More directly, summing over all subsets of the virtual bank via the Schur determinant formula gives

    p_t(J)=p(J) det(I+(t/lambda) Y* (I-P_(B_J)) Y) /
                      det(I+t Y* M^-1 Y).                      (2)

Indeed the denominator is the determinant-lemma factor for all columns, and the Schur complement after fixed independent B_J is the virtual projected Gram. Differentiate at t=0:

    partial_t log p_t(J)|0 = g(J)/lambda - mu/lambda,
    mu/lambda=tr(Y* M^-1 Y)=E_p[g(J)/lambda].                   (3)

The expectation identity follows either by summing the derivative of a probability law or directly from (2). For any prefix event F (always positive under p), its log derivative is

    D(F)=partial_t log p_t(F)|0=(E_p[g(J)|F]-mu)/lambda.        (4)

Both laws, their virtual coordinates, and their determinant normalizers are analytical; actual computation only uses a bounded block of K and its first derivative (1). In particular no virtual dimension-dependent combinatorial enumeration, approximate determinant computation, or high-order coefficient extraction.

Crucial target bound independent of ||A||/lambda: the top m-by-m block of M^-1 is

    (lambda I + lambda/(delta+lambda) A A*)^-1

by eliminating the bottom (delta+lambda)I. Consequently A* (M^-1)_top A <= (delta+lambda)/lambda I by scalar spectral calculus, so mu/lambda<=((delta+lambda)/lambda)||W||_F²<=2r. This is valid for ANY near-unitary W, regardless of spectral gap or the accuracy of its top-subspace approximation. Define target potential

    T(F)=1+D(F)/(2r) >= E_p[g(J)|F]/(2 lambda r) >=0.          (5)

At empty prefix T=1. It is a conditional expectation of a nonnegative full-set quantity, because mu/(2lambda r)<=1. We do not compute mu separately. This isolates THE DESIRED r-dimensional target, instead of paying the full residual tail in the conditional expectation. It is the key for actual rank-r reconstruction, not just approximation by the full selected span.

## 2. Simultaneous cardinality via exponential tilt, no extra eps^-1 columns

Let k0 be any known integer upper bound on E_p |J|=tr K. In §5 we take k0=ceil(132r/eps). Consider the positive tilted law q with L-ensemble 2L and inclusion kernel K_2=G(G+(lambda/2)I)^-1. Thus q(J)/p(J)=2^|J| / Z, Z=E_p 2^|J|=det(I+K). The cardinality generating identity (or independent Bernoulli spectral representation) gives ln Z<=tr K<=k0, hence Z<=2^(2k0). Choose Kcut=2k0+12 and w=2^(1+2k0-Kcut)=2^-11, and define the second contribution V(F)=w q(F)/p(F). At a full subset of size at least Kcut it satisfies V>=2. The combined score

    S(F)=T(F)+V(F)                                             (6)

is a conditional p-expectation of a nonnegative full-set quantity; its root value is 1+w<1.001. At each coordinate the true conditional mean of its two child scores is exactly the current score. One child has score <=current. Compute the two candidate scores to error <=1/(1000 n), except that V may be clipped to 4 for purposes of comparison as explained in §3. Choose the smaller computed score. The true score of chosen prefix increases by at most 2/(1000n); by induction it remains <1.01. Any child with true V>=4 cannot be selected by a clipped comparison with these guards because a child of score <1.01 exists and T>=0. At completion |J|<Kcut and g(J) <= (2.02)lambda r, using (5). Use the conservative upper 2.1lambda r. All choices deterministic, no random p or q draws. Compact ratio arithmetic handles very small prefix probabilities; absolute tiny p(F) is never stored, and it is not assumed to be polynomially bounded. If Kcut>=n, optionally just select all physical coordinates: target loss g([n])<=delta||W||_F² by fitting lifted columns with coefficients W, which is already below the stated target guard. In either case a distinct-index set of at most min(n,O(k0)) is obtained. The additive expected-cardinality penalty alone would generally lose eps^-1 when optimizing total (not just target) error; here the exponential tilt with direct likelihood ratios avoids that loss.

## 3. Exact prefix computation via two small signed Schur kernels

Projection DPP machinery is not needed for this law; both K and K_2 are Hermitian positive strict contractions. For a fixed processed prefix F whose excluded subset is E, event probability for DPP with kernel H is

    (-1)^|E| det(H[F,F]-D_E),                                   (7)

from expansion by the diagonal exclusion matrix and principal-minor inclusion probabilities. For H=K(t) the derivative of log of positive event probability at zero is computed locally by signed scalar pivot derivative divided by signed pivot. Use the ring R[t]/(t²) (complex pairs with coefficientwise conjugation) to carry H=K+tK'(0); store only the accumulated first derivative scalar. At the next coordinate i, conditional inclusion probability is the diagonal of the signed Schur kernel conditional on processed flags, and exclusion probability one minus that diagonal. Apply (7) for inclusion or exclusion; the resulting pivot jet is conditional-diagonal jet minus e with exclusion e=0 or1, and its derivative is added divided by its nonzero base. This gives EXACTLY D(F) via determinant factorization, even for negative pivots, with no numerical logarithm. Maintain for the second kernel H=K_2 its ordinary signed Schur conditional diagonal. Update V by multiplying its previous value by q-conditional branch probability divided by p-conditional branch probability. All signs cancel in the positive conditional probability. At each leaf, compute candidate scores (5)/(6) for the two flags, then commit the chosen flag to both fixed orders.

Both kernel spectra obey an explicit lower alpha and upper 1-beta, with alpha>=1/poly(n), beta>=lambda/[poly(N)(||A||²+lambda)], after ordinary scaling. More explicitly alpha can use delta/(delta+lambda), beta=lambda/(2||G||+lambda) for both. Since all principal inclusion blocks H[I,I] >=alpha I and all exclusion blocks (I-H)[E,E]>=beta I, the signed principal matrix has ||inverse||<=1/min(alpha,beta) for EVERY prefix pattern: conjugate block signs on one side, Hermitian part is the two positive principal blocks. This is the same elementary coercivity guard as the prior coordinate-DPP proof, even stronger here since any prefix can be processed. Alternatively the conditional base kernels themselves retain eigenvalues in [alpha,1-beta]: inclusion uses Schur against a positive pivot, which preserves lower eigenvalue and decreases upper; exclusion applies the lower-bound Schur to I-H and increases lower. Thus inclusion probabilities lie in [alpha,1-beta], exclusion probabilities in [beta,1-alpha]; both branch probabilities are at least min(alpha,beta), including rejected branches. No stochastic domination or unproved condition on pivot order. Derivative jets on arbitrary prefix have operator norm polynomial in N, lambda^-1, delta/ lambda inverse, since their explicit inverse derivative formula has only a constant number of guarded inverse factors. The virtual derivative kernel (1) is computed once with ordinary bounded SPD inverses and MM. Both kernels and derivative are supplied to sufficient uniform grid accuracy; conceptual exact references are the kernels defined by exact normalized A,W.

A straightforward scalar implementation costs cubic. Instead recurse over a balanced fixed-order split into L and R, process the first half on its principal small kernel (with its first derivative jet where appropriate), then condition the second half by a single signed Schur product

    H_new=H[R,R]-H[R,L](H[L,L]-D_(accepted exclusions in L))^-1 H[L,R].

Exact jet algebra, with derivative of inverse -H0^-1 H1 H0^-1, and ordinary Schur associativity produce the same ordered conditional decisions. A node stores its original conditional matrix, not a child-modified version, while the accumulated scalar derivative and odds are updated across calls. The signed block inverse is polynomially guarded (the inverse Schur is a subblock of the original signed prefix inverse). Every node uses O(1) bounded dense MM calls and inversions, the latter by bounded Gram and Newton; recurrence 2T(n/2)+O(MM(n) polylog precision) gives near-MM. No actual eigensystem of DPP kernel needs to be computed except ordinary matrix inverse and the unrelated initial target SVD.

Actual finite-bit precision: use fixed-grid symmetrized matrix products/inverse updates and uniform absolute local error zeta0. Exactly as in the preceding rank-revelation proof, every error in a computed right-child Schur jet can be embedded into the corresponding original unprocessed right coordinate block as a matrix jet perturbation. Previous flags and their couplings never change. The left child's internal perturbations only decide its flags; the right child recomputes from the parent's ORIGINAL stored blocks; comparison is to exact reference conditional Schur on the SAME accepted flags. Thus accumulated original perturbation is at most O(log n) zeta0 plus root error. A direct inverse perturbation formula for the full signed prefix, with the global coercivity guard above, controls base and first derivative jets by one fixed polynomial times that sum, not a product of conditioning factors across depth. The accumulated log derivative has n scalar updates, each compared at true reference prefix. Select a uniform ordinary grid of O(log(2+N+lambda+lambda^-1+eps^-1+eta^-1)) bits after normalization with sufficiently large absolute constant (since lambda lower inverse-poly in N/(eps eta), see §5), so absolute derivative error in (5) at any candidate is <=1/(4000n). For each candidate p and q conditional probability use RELATIVE precision 1/(C n²), possible by explicit kernel eigenvalue lower bounds, then the ordinary compact dyadic ratio update of V has multiplicative error at most exp(O(1/n)) across all n choices (choose the constant to give absolute <=1/(4000n) when V<=5). An odds value may be exponentially tiny in n, but its binary exponent width is O(log(n)+log(2+|log(lambda)|)) because n factors lie between inverse-poly(lambda,n) and their reciprocals. Do not truncate a tiny odds to zero; round relatively. For a candidate with huge V, use min(computed V,4) in the score comparison. If true V<=5 the absolute error of this clipped term is small; if true V>=5 both clipped scores are literally 4. The clipping cannot lead to selection of a child with V>=4 as the other has score <1.01 and T>=0. Thus the exact deterministic potential induction closes. This is actual finite-bit computation, not exact huge-event probabilities or a hidden real-oracle ratio. Inverse computation of bounded ordinary SPD B0 with lower beta and normalized upper one by square-residual Newton leaves ||R_new||<=||R||²+round, increasing gap from one until below 1/2 then converging to desired local tolerance. This supplies polynomial magnitude and logarithmic word precision; no product-depth amplification in matrix jet. Complexity uses fixed exact short-word MM bases and polylog overhead, not a new scalar exponent theorem.

## 4. Two-sided CUR from the two target fits, without inverting small singular values

Apply the column selector to A and W_R, and the row selector to A* and W_L. Here W_L and W_R are respective near-orthonormal r-column frames from a conceptual exact SVD of a nearby A0 (see §5). Let actual physical C=A[:,J], R=A[I,:]. Define their regularized positive maps

    H_C=C(C*C+delta_C I)^-1 C*,
    H_R=R*(RR*+delta_R I)^-1 R.

They are Hermitian contractions including when selected rows/columns are dependent. The top block of the best lifted least-squares fit to [A W_R;0] is H_C A W_R (normal equations). Consequently our target guard says ||(I-H_C) A W_R||_F²<=2.1 lambda r; and similarly ||(I-H_R) A* W_L||_F²<=2.1 lambda r. Replacing A,W by conceptual A0 and its EXACT first r left/right orthonormal vectors U0,V0 changes these norms by arbitrarily small absolute amounts, because H_C,H_R contractions and the initial SVD is normwise accurate. Choose internal precision as in §5; we get

    e_L²=||(I-H_C) A0_r||_F² <=3 lambda r,
    e_R²=||A0_r (I-H_R)||_F² <=3 lambda r.                     (8)

The left side is equal to the norm of the target error on A0 V0, and the right to adjoint target A0* U0. No condition on sigma_r(A0) needed.

Let exact conceptual A0 = U_r Sigma_r V_r* + U_t Sigma_t V_t*=A0_r+A0_tail, sorted singulars; write A1=H_C A0_r H_R. Its error has norm squared

    ||A0-A1||F² <= ||A0_tail||F²+3(e_L²+e_R²).                (9)

Proof: expand A0_r-A1=(I-H_C)A0_r+A0_r(I-H_R)-(I-H_C)A0_r(I-H_R). Its norm <=e_L+e_R by alternative expansion (I-H_C)A0_r+H_C A0_r(I-H_R). Tail is Frobenius-orthogonal to each of the first two individual errors because exact singular subspaces on the unmodified side are orthogonal. For the remaining cross inner product with both projections, insert Sigma_r^(1/2) and use Frobenius Cauchy--Schwarz: its absolute value is

    <= ||Sigma_t|| * ||U_t*(I-H_C)U_r Sigma_r^(1/2)||F
                    * ||Sigma_r^(1/2) V_r*(I-H_R)V_t||F
    <= (sigma_(r+1)/sigma_r) e_L e_R <= e_L e_R.

If sigma_r=0 then all tail singular values are zero, and cross product is zero (no division used). Thus error squared <=E0+(e_L+e_R)²+2e_L e_R<=E0+3(e_L²+e_R²). This argument is essential: a naive triangle bound against the full tail would require sqrt(eps) tighter target norm and cost eps^-2 columns. Here we pay only eps^-1. H_C,H_R are contractions, not necessarily projections; the cross bound is valid regardless of gaps or zero singular values.

Output actual selected rows/columns and the rank-r factorized core

    Ucore = [(C*C+delta_C I)^-1 C* Utilde_r] diag(sigmatilde_r)
            [(R R*+delta_R I)^-1 R Vtilde_r]^* .               (10)

All matrices in (10) are computed on ordinary guarded dyadic grids; Utilde,Vtilde/sigmatilde the actual approximate SVD. The exact conceptual version is A1 when expanded with C,R. Their rounded reconstruction is within arbitrarily small absolute error by bounded inverses and near SVD frames, and rank<=r literally because we return factors (inner r), including if some reported sigmas zero. We never invert sigma_r. The ridge maps make inverse norms <=1/delta, all bounds polynomial in n/(eps eta), so construct factors to sufficient accuracy via ordinary SPD inverse and products. Optional explicit middle core formed with exact dyadic product, or the compact low-rank factorization preferred to avoid rounding changing rank. The physical indices/columns/rows are of A, not added regularizers, and the original coefficient scale can be represented as one exact compact power of two multiplying the core. Column-only version replaces one H by I and uses the same orthogonality identity (no cross error).

## 5. Numerical scale, tail and exact bit ledger

If A=0 return zero. Otherwise scale by common dyadic power so the largest real/imag component is in [1/2,1]. Then f²=||A||F² between 1/4 and 2 N². Actual compact arbitrary exponent-spread input entries are rounded onto a global ordinary grid: drop only components whose absolute effect is below the chosen normwise error; no shift across enormous unused exponent ranges. Norm after scaling and bit-width support guard are known. Internal accuracy zeta=(eps eta/N)^C0 for sufficiently large absolute C0; any required polynomial factors below can be absorbed in this one grid choice. Let exact original normalized A be the reference and Abar an ordinary rounded input. Compute deterministic normwise full SVD of Abar at arbitrarily small absolute Frobenius error zeta, via the independently verified finite-bit Hermitian/normal eigensolver 763fb377 and its ordinary dilation SVD application (or the same audited deterministic normwise primitive). Polar align the near-orthonormal reported left/right banks to conceptual orthonormal U0,V0. The ordered reported nonnegative diagonal values define an exact nearby A0=U0 Sigma0 V0* with ||A0-Abar||F<=poly(N) zeta. No true spectral gap or true top subspace accuracy required. Choose W_R=Vtilde_r,W_L=Utilde_r with norm<=1.01, and their target banks using Abar; this is close to exact conceptual nearby weighted target.

Compute f² and E0=sum tail squares with guarded precision; the true E for the input differs by arbitrarily small absolute amount because ||A-A0||F tiny and distance to rank-r set is 1-Lipschitz. Select T with

    E+eta f²/100 <= T <= 2(E+eta f²/100)

via these computed estimates, adding the positive floor and conservative rounding. Choose dyadic lambda with eps T/(128r)<=lambda<=eps T/(64r); select dyadic squares delta_C and delta_R downward from lambda r/(16n), lambda r/(16m) respectively, within the factor-four intervals of §1. Then lambda is bounded below by eps eta/poly(N). For actual Abar, its tail ≈E up to tiny zeta, so for each selector tr K<=r+(tail+n delta)/lambda<=ceil(132r/eps), using (for rows replace n by m) the bound of one per leading-r eigenvalue and `s/(s+lambda)<=s/lambda` for every remaining eigenvalue s=sigma_i²+delta (no constraint s<=lambda). Increase k0 by an extra absolute constant to absorb rounding/very small zeta; k0=ceil(132r/eps)+1 suffices. Thus both selected counts O(r/eps), even when all original singular values are tiny after large compact rescale (the scale is tracked exactly). No unknown inverse numerical condition assumed: all regularized inverses have lower bounds inverse-poly(N/eps eta) by construction.

From (8)/(9), conceptual two-sided squared error <=E0+18lambda r<=E0+(18/64)eps T. Since T<=2(E+eta f²/100), this is <=E+.563 eps E+small eta f², apart from tiny surrogate error. Precision zeta chosen small enough that (10), replacing rounded selected columns/rows by the EXACT original normalized compact input coordinates, and rescaling changes squared Frobenius error by at most eta f²/4, and E0 differs from E by at most eta f²/4. The coefficients in (10) have polynomial norm bounds (use delta guard or simple bounds on Gram inverse and bank), so replacement error is controlled uniformly, not conditioned by unknown column rank. This proves (A). For true relative with supplied gamma, take internal eps/2 and eta=eps*gamma/2. If exact tail zero, the promised additive floor still applies; no exact floating rank determination claimed. If a strictly positive tail is promised but no numerical lower bound supplied, use the same certified normwise SVD at geometrically doubling working bit lengths until an estimated tail has a certified positive lower bound and a matching factor-two upper bound. The Lipschitz distance-to-rank-r argument already given supplies that certificate. This stops for E>0 and costs at most polylogarithmic overhead in the final working precision; choose the floor from the lower bound. Thus true relative error is available with bit cost polynomial in log(2+||A||_F²/E), rather than needing that quantity as input. For E=0 use the stated always-terminating additive-floor theorem; no exact-zero test or exact-rational core is implied by the adaptive positive-tail variant. Return scaled compact factors or exact factorized core; every output product rank bound remains literal.

All matrices needed for K, K'(0), K_2, ordinary SVD and core fits have order O(N) after padding and only bounded poly(N/(eps eta)) magnitudes; bit words polylog(N/(eps eta)) and input encoding cost charged. Each stage invokes a polylog number of bounded ordinary matrix products/inversions/sign operations and two balanced Schur recursions, hence near-MM actual bit work for any fixed admitted bounded-integer rank exponent slack. Small r does not imply a near-input-size runtime here, no claim against faster randomized sparse algorithms. No dependence proportional to the numerical condition of unregularized A or exponent spread; true relative error incurs explicit log lower tail bound. This is a new deterministic target-conditional construction and two-sided rank-r transfer, not a determinant approximation algorithm.

## 6. Reproduction scope

Exact rational controls enumerate physical and virtual DPP determinants and derivatives, full/prefix target-risk likelihood, tilted cardinality normalization, actual first-jet recursive signed Schur decisions and compact ratios, and literal rank-r two-sided error inequality on known-spectrum rational matrices, including rank-deficient examples with ridge. The checker verifies actual rounded local inverse/Schur decisions (integer/Fraction products) but is not an asymptotically fast implementation or timing benchmark. The finite replay supplements, rather than replaces, the mathematical proof.
