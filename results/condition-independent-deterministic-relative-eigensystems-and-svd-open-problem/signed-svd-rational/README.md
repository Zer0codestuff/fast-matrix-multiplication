# Strongly polynomial rational signed eigendecomposition and rectangular SVD with both actual relative actions

**Theorem.** In the elementary rational arithmetic/comparison model, for input arbitrary real rational symmetric or Gaussian-rational Hermitian H, or arbitrary rectangular real/Gaussian-rational A of dimensions m,n, and rational 0<ε<1/2, there exist deterministic algorithms using O(N^5 log²(2N/ε)) elementary operations, N=max(m,n) (N=order for H), with all intermediate rational bit heights poly(N,b,log(1/ε)), b the maximum input bit height. The algorithms use no actual square-root evaluations, exponent searches, random seeds, or condition-number bound.

* Signed H: return a full set of rational nonzero mutually orthogonal vectors q_i and rational coefficients a_i=(q_i* H q_i)/(q_i*q_i)^2. For B=Σ_i a_i q_i q_i*, the exact nullspaces agree and ||(B−H)H†||, ||H†(B−H)|| ≤ ε. Thus inertia, separately sorted signed eigenvalues, all singular magnitudes and inverse actions are relatively approximated; exact zeros stay zero. The conceptual unit eigenvectors are q_i/||q_i||; normalization is not evaluated.
* Rectangular A: determine exact rank r, return rational nonzero mutually orthogonal left bank u_i (i=1,…,r), right bank q_i (i=1,…,r), and positive rational coefficients β_i. Their spans are exactly ran A and ran A*. The actual rational B=Σ_i β_i u_i q_i* has matching nullspaces and ||(B−A)A†||, ||A†(B−A)||≤ε. Both Gram forms and inverse actions are relatively approximated and all positive singular values, sorted, approximate multiplicatively. The squared represented singular values β_i²(u_i*u_i)(q_i*q_i) are actual rational outputs, not evaluations of square roots. The thin banks return ordinary orthogonal, not generally unit, vectors; this is the rational counterpart of a unitary SVD.

Here and below ||·|| denotes the operator 2-norm unless a Frobenius subscript is explicit. Both theorems are consequences and extensions of the [full-rational strongly polynomial DTK PSD eigendecomposition](../psd-rational/README.md) (its §§1–5, algorithmic hypothesis and explicit height proof). They are not a claim that arbitrary exact square-root arithmetic preserves polynomial rational heights.

**Prior and scope.** Diakonikolas–Tzamos–Kane STOC 2023 [2212.03008](https://arxiv.org/abs/2212.03008), §8, separately asked deterministic and logarithmic-accuracy strongly polynomial approximate eigendecomposition; our PSD input theorem solves that question in their elementary rational model. Dadush–Ramachandran SODA 2024 [2402.04799](https://arxiv.org/abs/2402.04799) already solves the distinct, more general frame/Forster scaling problem deterministically at logarithmic accuracy; their §1.2 explicitly avoids a full EVD by using a coarse small-eigenvalue sum. No new Forster transform priority is claimed. Sobczyk [2410.21550](https://arxiv.org/abs/2410.21550), ICALP 2025, gives the additive normwise near-MM comparator. Zhou–Tisseur–Webb [2606.28069](https://arxiv.org/abs/2606.28069) and the standard high-relative Jacobi/RRD literature address numerical precision and scaled condition under graded factor hypotheses. Direct current arXiv/GitHub/2025–26 searches for strongly polynomial rational signed EVD, rational orthogonal SVD and relative accuracy found no equal-scope strongly polynomial logarithmic-accuracy theorem with both actual action inequalities. Previous [a9b2d1a1](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/a9b2d1a1), [12a23edf](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/12a23edf), [3bc6381d](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/3bc6381d), [b6f7e1ae](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/b6f7e1ae), [09ec4a7e](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/09ec4a7e) have high-relative integer/fixed-grid/rational representations and genuine bit-rate results there, but not the new height-INDEPENDENT arithmetic count of this rational method and the simultaneous physical action bounds. Clearing an arbitrary rational input to fixed grid gives polynomial bit height, not a condition-independent elementary arithmetic count. The companion [square-root Real RAM SVD](../svd-gsvd-real-ram/README.md) and [signed EVD](../signed-real-ram/README.md) have the stronger near-MM arithmetic rate but no rational-height guarantee. We retain those as distinct models. No near-MM bit exponent, new ordinary MM exponent, finite precision native performance, or generalized singular pencil claims are made here.

## 1. Signed Hermitian: simultaneous rational tapered magnitude banks

Apply §§1–3 of the preceding rational PSD construction to the original rational PSD H² (not its recursively compressed descendants), using its small tolerance parameter t=ε/(10^5 N³) or smaller with constant safety slack. We need only the construction through its global rational Gram–Schmidt stage, not its final local Jacobi steps. It gives exact rational orthogonal raw positive banks with metric entries g_i∈[1,4], a true group decomposition of ran H²=ran H with H² magnitudes in [s_g,2s_g], s_g>0 rational, and the following proved estimates. Let U be conceptual orthonormal true group banks, Q the conceptual normalized output raw banks, C=U*Q, and S_2 be diagonal repeating s_g on group g. The true U can rotate internally in each group as in the PSD proof. Its columns need not be individual signed eigenvectors, only bases of true invariant groups. They are invariant also under H, since spectral subspaces of H² reduce H. In analysis write S=S_2^{1/2}. No entries of S or U are computed.

The entrywise taper/conditioning estimates of that proof §§2–3 say for the pre-global-QR basis V, D=U*V satisfies |D_ij−δ_ij|≤t min(s_i/s_j,s_j/s_i), and the actual conceptual QR upper Cholesky R satisfies the same bound with 8t, including diagonal, for R−I. In that proof C=D R^−1 exactly. The weighted entrywise estimates imply, by Frobenius domination, BOTH

    ||D−I||≤Nt,     ||S(D−I)S^−1||≤Nt,
    ||R−I||≤8Nt,    ||S(R−I)S^−1||≤8Nt.

Indeed multiplying a taper cell by S_ii/S_jj=sqrt(s_i/s_j) leaves magnitude at most its unweighted constant t or 8t, including arbitrarily different adjacent scales. Neumann inversion and multiplication now give

    ||C−I||≤10Nt,   ||S(C−I)S^−1||≤10Nt.              (1)

These are operator norms of actual conceptual normalized matrices inferred from the *entrywise* two-sided taper, not from arbitrary diagonal-similarity norm contraction. All raw Q banks remain exactly rational as the preceding PSD construction, with polynomial heights.

Let H0=U*H U. It is an actual signed Hermitian block diagonal form, whose group-g magnitudes lie in [sqrt(s_g),sqrt(2s_g)]. Thus S commutes with H0, and ||H0 S^−1||≤sqrt(2), ||S H0^−1||≤1. Set H1=Q*H Q=C*H0 C. With V0=C−I, (1) gives ||V0||≤v=10Nt, ||H0 V0 H0^−1||≤sqrt(2)v. The expansion

    (H1−H0)H0^−1
       = V0* + H0 V0 H0^−1 + V0* H0 V0 H0^−1

has norm≤4v for v<1/10. Put e=4v. The actual same-group pinching Hpin=blockdiag(H1) has the same relative bound to H0, because multiplication by block diagonal H0^−1 commutes with this projection and block pinching of any matrix contracts the operator norm (each diagonal compression has norm at most the full norm). Each block of Hpin is thus invertible, with singular magnitudes in [(1−e)sqrt(s_g),(1+e)sqrt(2s_g)]. In particular signed cancellation cannot create a zero in such an actual compressed group. The Neumann bound on H1H0^−1 then proves

    ||(Hpin−H1)H1^−1|| ≤ 2e/(1−e).                 (2)

The adjoint gives the left action bound because the signed matrices are Hermitian. This is a relative comparison of actual physical forms in the same vector coordinates, not only same-label eigenvalues or a signed Loewner comparison to H itself.

## 2. Rational local scale and metric Jacobi, without evaluating any sqrt(s_g)

For one group, put W for its actual raw rational bank, G=diag(g_i)=W*W with 1≤g_i≤4, and M=W*H W for its actual raw compression. Conceptually H_g=G^−1/2 M G^−1/2 is its block in Hpin. For s=sqrt(s_g) (analysis only), we already have s/2≤σ_min(H_g)≤||H_g||≤2s. Since G has singular magnitudes bounded, ||M||≤8s and σ_min(M)≥s/2. Define the actual positive rational scale

    α = max_{ij} max(|Re M_ij|, |Im M_ij|).

No complex modulus or square root is needed. If the dimension of this group is k, ||M||≤sqrt(2) k α, so α∈[s/(2 sqrt(2) k),8s]. It follows the conceptual signed Hermitian normalized form H_g/α has operator norm≤6k and every singular magnitude≥1/16. The exact raw entries M/α have real and imaginary parts bounded by one; the scale is fixed for the duration of this group, not repeatedly re-estimated.

Use the same short rational metric Jacobi (the preceding rational PSD proof §4), now with observables computed from M, G and α. The normalized offdiagonal squared Frobenius J=Σ_{i≠j}|M_ij|²/(g_i g_j α²) is exactly rational. If J≤ζ² for ζ=ε/1000 finish; otherwise select a maximal normalized offdiagonal b of magnitude at least ζ/k. The exact small-angle Jacobi rotation of the conceptual 2×2 signed Hermitian block is the same formula as that proof: it depends only on the diagonal difference and on b, never on positivity. All scalar inputs are polynomially bounded in k: the initial normalized raw cell components are at most one, and subsequent cells are at most 24k because the fixed conceptual unitary form has operator norm at most 6k and the fixed raw squared norms are at most four. The constant-depth interval evaluation and its rotation-parameter sensitivity therefore need only O(log(N/ε)) bits, as before. The only small positive denominator is controlled below by a fixed constant times ζ/k. Evaluate the ideal parameter w_* to a dyadic complex/real w of absolute error ζ/(2^20 N²) by the same fixed-depth rational interval construction using comparisons with squares of bounded dyadic endpoints. This does not evaluate square roots as gates. The actual rational update is

    J(w) = [ [1−ρ|w|², −2ρ conj(w)], [2w, 1−ρ|w|²] ] /(1+ρ|w|²),
    ρ=g_j/g_i.

Its exact metric identity J(w)*diag(g_i,g_j)J(w)=diag(g_i,g_j) holds irrespective of signs. Thus the conceptual transform is exactly unitary and preserves ||H_g/α||≤6k, including after any number of local steps. The rotation norm sensitivity is at most 200|w−w_*| as proved in the PSD input theorem; the resulting selected cell is within 2·6k·200|w−w_*|≤ζ/(2N)≤|b|/2 of zero. Every other affected pair of offdiagonal magnitudes has its sum of squares invariant by the exact unitary change. The same Frobenius decrease by (3/2)|b|² applies. Initially J≤36k³; after O(k² log(N/ε)) rotations it is at most ζ². The final normalized group's literal diagonal approximation therefore differs in action relative to its actual H_g by at most 16ζ, since its normalized minimum singular value is ≥1/16. This proves it is nonsingular and has matching inertia, by the usual continuous straight-line relative perturbation.

Perform this in each group. Block direct sums take the maximum action norm. Compose the local relative error with (2) using Hpin H1^−1, of norm at most 1+2e/(1−e); the total actual relative action error is at most

    (1+16ζ)(1+2e/(1−e))−1 < ε.

The adjoint proves both actions. Rotate the physical raw vectors by the exact rational metric rotations, return a_i=(q_i*H q_i)/(q_i*q_i)^2; conceptual normalized factors have literal Rayleigh diagonals. Exact kernel vectors are obtained by the original input H² polynomial kernel projector, as in the PSD proof, and all their coefficients are zero.

The rational heights inherit the original H² filter ledger (H² entry heights polynomial in original input b). Compute all raw compressions from H and the fixed raw banks, and α directly from this compression. For each group metric and scale are fixed. Each metric rotation uses only the fixed metric and one new short dyadic w of O(log(N/ε)) height. The original common-denominator proof of polynomial product height applies verbatim; α is used only for the observable and short comparisons, not as successively multiplying input scales. Each final Rayleigh coefficient is a constant number of rational operations on bounded-height output vectors and original H. Operation count unchanged at O(N^5 log²(2N/ε)). No hidden irrational oracle enters at any stage.

## 3. Rational rectangular SVD: retain the true diagonal of normalized QR

Assume m≥n, else apply the construction to A* and interchange the factors. Use the full-rational PSD eigendecomposition of G=A*A to sufficiently small tolerance η/(1+η), with η=ε²/(100r) on rank r>0 (or first use n in place of r). It returns rational nonzero perpendicular q_i of the exact active space. Conceptually V_i=q_i/sqrt(g_i), g_i=q_i*q_i. Sort by literal rational λ_i=(q_i*G q_i)/g_i in decreasing order, let Σ=diag(sqrt λ_i) conceptually. All λ_i>0; zero-space labels are separated exactly. Rank=0 is exact.

The PSD Loewner guarantee implies ||Σ^−1 V*G V Σ^−1−I||≤η (shrink input tolerance by another factor two if needed). In analysis form C_0=A V Σ^−1. Its Gram has exact positive definite Cholesky T*T, T upper with squared pivots in [1−η,1+η]. The Frobenius identity

    ||T−I||_F² = tr(C_0*C_0)+r−2 tr T ≤ 3rη

uses the squared pivot minmax and the trace of the Gram. It proves ||T−I||_F≤e_1=sqrt(3rη)<ε/5. If U=C_0 T^−1 is its conceptual thin unitary bank, A=U T Σ V* exactly on the active space. Let T_d=diag(T), then both

    ||T−T_d||≤e_1,     ||Σ^−1(T−T_d)Σ||≤e_1,
    ||T−I||≤e_1,       ||Σ^−1 T Σ−I||≤e_1.           (3)

The weighted inequalities follow because every nonzero upper cell is multiplied by Σ_jj/Σ_ii≤1. This is an entrywise Frobenius contraction on upper triangular, not arbitrary diagonal similarity contraction.

**Actual rational algorithm.** Let raw physical left columns c_i=A q_i. Compute u_i from the exact rational orthogonal residual of c_i onto the complement of the ORIGINAL prefix span {c_j:j<i}, using the exact rational projection C(C*C)^−1 C*. Since A is injective on the active right space, every residual nonzero. Positive column rescaling does not alter the conceptual normalized Gram–Schmidt basis (the triangular QR pivots are positive), so U_i=u_i/sqrt(h_i), h_i=u_i*u_i, is exactly the analysis U. The actual rational approximation is

    B=Σ_i β_i u_i q_i*,     β_i=(u_i*Aq_i)/(h_i g_i)=1/g_i>0.

The equality follows from the literal orthogonal residual u_i of c_i. In normalized coordinates β_i sqrt(h_i g_i)=U_i* A V_i=T_ii Σ_ii, so B=U T_d Σ V* exactly. Unlike returning the hypothetical Σ alone, this retains its true diagonal T_ii factor so the entire output is rational and the two physical banks are actually perpendicular. In particular squared represented singular values are h_i/g_i, rational. Sort these final represented magnitudes by comparing those rational squares; do not alter any earlier QR order.

The actual relative operators are

    (A−B)A† = U(T−T_d)T^−1 U*,
    A†(A−B) = V Σ^−1 T^−1 (T−T_d) Σ V*.

By (3) both norms≤e_1/(1−e_1)≤ε. The nullspaces and actual ranges agree exactly. Therefore the equivalent all-vector inequalities hold for both A and A*, and the two Gram comparisons have factors (1±ε)^2 in Loewner order. Sorted actual singular values follow by minmax. All inverse actions follow from the inverse relative identities in the next section, applied to these equal active spaces. Both output projection banks also give nearly optimal all-Schatten rank truncation residuals (with factor (1+ε)/(1−ε) using the respective Gram bounds): compress A*A or AA* to the orthogonal complement of the selected output singular directions and use eigenvalue minmax against the represented B. The basis vectors need not be normalized by the algorithm; their physical orthogonal projectors are rational. This is a genuine rational two-sided action result, not simply two small separate multiplicative factors around A.

All input Gram formations have polynomial rational height; the full preceding PSD rational procedure is called once. The raw c_i have polynomial height, and each left projection uses a prefix of this ORIGINAL column bank, not sequentially generated high-height elimination matrices. Its Gram inverse is the same polynomial-height Newton/determinant routine of the PSD proof. Thus this adds only one polynomial stage and at most O(N^5) operations, including rectangular multiplication by classical arithmetic. The output β_i, h_i/g_i and range projection each require only bounded-height rational operations. No actual square roots are calculated. Empty or rank-zero inputs and the transpose case require no numerical test.

## 4. Signed eigenvalues and pseudoinverse promises in the rational representation

For Hermitian E=B−H with common exact kernel, ||E H†||≤ε gives E²≼ε² H² by congruence on the range. PSD square-root monotonicity (only used in the proof) yields |E|≼ε |H|, so −ε |H|≼E≼ε |H|. Consequently H−ε|H|≼B≼H+ε|H|; the endpoints commute with H and scale each signed eigenvalue by the appropriate factor 1±ε. Weyl minmax yields all separately sorted signed eigenvalues and exact inertia. The actual action bound also gives (1−ε)²H²≼B²≼(1+ε)²H², so |B| relatively approximates |H|. As in the preceding square-root signed proof, this is a mathematical consequence, not evaluation of |H| by a square-root oracle.

For either ordinary rectangular or Hermitian case restrict to equal exact active domain/codomain. They are equal-dimensional, and both A and B have invertible maps between them. Neumann bounds on both B A† and A† B (with identity on codomain/domain respectively) show

    ||(B†−A†)A|| ≤ ε/(1−ε),
    ||A(B†−A†)|| ≤ ε/(1−ε).

For example (B†−A†)A=−B†(B−A) on the true domain and B†(B−A)=(A† B)^−1 A†(B−A). The other direction uses (B−A)A† and B A†. Extend by zero on the common applicable nullspaces. Rational output B† is available directly: in the signed case replace each nonzero coefficient a_i by 1/[a_i(q_i*q_i)^2] (zero for zero labels), and in the SVD case use Σ_i(β_i h_i g_i)^−1 q_i u_i*. These rational factors have polynomial heights, by the same constant-depth formulas. No actual normalized singular value is needed. All theorem statements can use ε/2 internally if the inverse or Gram target is required at exactly 1±ε.

The exact finite verifier exercises weighted taper and literal signed relative block pinching from actual rational orthogonal raw banks with extreme scale ratios, exact rational metric Jacobi on indefinite two-by-two blocks, and rectangular raw-prefix orthogonalization/relative-action/Gram/inverse identities. The PSD rational subroutine is an explicitly cited prerequisite, not reimplemented by this companion. These finite exact controls do not replace the proof or claim measured native speed.
