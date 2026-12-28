# A rank–conditioning barrier at the quadratic-product threshold

December 28, 2026. **Exact bilinear coefficient geometry over R and C**, not a floating-point rounding-model lower bound, hardware benchmark, or new ordinary arithmetic exponent.

**Robust headline.** For arbitrary independent rectangular jobs with common edge K, d the total complementary flattening dimension and r=d+s scalar product slots, define the coefficient masses Γ and Φ below. If the largest-leg flattening operator error of an approximate bilinear coefficient tensor is at most ε√K with 0≤ε≤1/2, put η=max(1,s,ceil(ε√(dr/K))). For every sequence with r=d+o(d) and K→∞, the normalized coefficient growth Γ/(Kd) diverges, and almost every product slot has increased mass. This holds even for fixed nonzero ε. Section 6 proves quantitative mass and tail bounds, including arbitrary deletion of slots. Equation (9) gives the precise uniform-A, isotropic-B relative RMS meaning of this residual; it is NOT arbitrary inputwise relative error or realized floating-point roundoff. Sections 1–5 give the stronger exact-coefficient bounds and the explicitly adversarial independent single-product perturbation consequence. The quantitative separation is from the unconstrained nuclear reference Kd, not merely from the trivial lower on average slot mass. No ordinary MM exponent, actual floating-point precision, or hardware-performance claim.

## 0. Result and comparison

For K≥2, consider any number of independent ordinary matrix products of shapes (a_b × c_b)(c_b × K)→a_b × K. The shapes a_b,c_b may differ; K is common. Put d=Σ_b a_b c_b. An exact real or complex bilinear scheme with r rank-one terms is allowed to mix terms arbitrarily across the independent problems. Write s=r−d and let

    Γ = Σ_t ||u_t||_2 ||v_t||_2 ||w_t||_2,
    Φ = Σ_t ||u_t||_2² ||v_t||_2² ||w_t||_2².

All norms are ordinary Euclidean coefficient norms on the total physical banks. r≥d by flattening, and r=d is impossible for K≥2. For every such exact scheme,

    Γ ≥ (K d / √160) · sqrt(min(K, sqrt(d/s))),
    Φ ≥ (K² d² / (160 r)) · min(K, sqrt(d/s))                         (1)

when 1≤s≤d/2. For s>d/2 the trivial Γ≥Kd, Φ≥K²d²/r is stronger, and one may use the clipped factor max(1,min(K,sqrt(d/s))). In particular the unweighted best nuclear norm is Kd, achieved by schoolbook multiplication, whereas **any** sequence with K→∞ and r=d+o(d) necessarily has Γ/(Kd)→∞, with a quantitative polynomial loss when the fractional excess is polynomially small. By Cauchy, the same extra factor appears in squared coefficient energy Φ beyond the usual nuclear/Frobenius rank bound.

For the headline Dec16 leading-constant-one exact thin theorem of Uznański (N×N by N×N^β, fixed 0<β<1/2), d=N², K=⌊N^β⌋, r=d+O(N^{2−λ}) for λ>0. Every exact bilinear realization at this product count (not merely the provided construction) therefore has

    Γ/(Kd) ≥ Ω(N^{min(β/2,λ/4)}),
    Φ/(K²d²/r) ≥ Ω(N^{min(β,λ/2)}).

These inequalities are unconditional elementary real/complex coefficient geometry, and the connection to existence of the fast count uses the stated Uznański preprint. No assumption on accuracy/stability/coefficients of his actual algorithm, no claim of faster ordinary MM. This is an intrinsic incompatibility between an asymptotically input-optimal product count and asymptotically optimal nuclear-growth coefficient. It is not a new lower on all numerical algorithms, arbitrary nonlinear rounding/errors, or componentwise product-relative error. Γ is the Dai–Lim bilinear growth measure; Φ is also a leading idealized independent-product-error coefficient in appropriate models, but (1) is **pure geometry**, so no noise assumptions or lower-error conclusions are needed. No claim for fixed K to diverge. For square r≫d this bound reduces to the old trivial bound. No communication/hardware assertions.

Prior gate (Dec28 2026): direct primary Dai–Lim arXiv:2207.08769 establishes growth factor and tensor nuclear norm, and classical Cauchy Φ≥(Kd)²/r; no rank-excess quantitative bound found. See https://arxiv.org/abs/2207.08769 and Derksen, On the nuclear norm and the singular value decomposition of tensors (2016). Direct Uznański https://github.com/izulin/thinmatmul and main.tex Theorem 1.1 and README exact leading count; no norm conclusion assumed. Current 2025–26 direct comparators Dumas et al., Towards automated generation of fast and accurate algorithms for recursive matrix multiplication (doi source https://www.sciencedirect.com/science/article/pii/S0747717125001063), optimized base/orbit bounds; Xie et al. fp8 coefficient-energy optimization (https://arxiv.org/abs/2609.26077), rank-7 2×2 result; Solomonik–Bläser simultaneous aggregation (https://arxiv.org/abs/2610.26563), particular designs/error analysis. These do not state (1) in reviewed scope; no equal-scope rank-excess law was found across the current arXiv/GitHub/2025–26 searches. Prior check repeated after proof before any novelty claim. Independently exact verifiers are controls of the finite sign moment identities and literal flattening, not a substitute for proof.

## 1. Flattening and common traceless error space

Normalize the nonzero second and third vectors v_t,w_t to norm 1, moving their scalar norms into u_t. Zero terms can be ignored (or use arbitrary unit v_t,w_t, u_t=0). Set λ_t=||u_t||, so Γ=Σλ_t, Φ=Σλ_t². Work with the ordinary multilinear complex coefficient array, not sesquilinear multiplication; transpose below is the algebraic transpose, adjoint only for inner products.

Vectorize the source B,C banks across blocks. On their two-factor tensor view z_t=v_t⊗w_t as a rectangular matrix. In block b, reshape the two vectors into V_{tb}∈F^{a_b×K}, W_{tb}∈F^{c_b×K}, swapping the labels v,w if needed. Thus the same-block subarray in z_t has entries V_{tb}[i,h] W_{tb}[j,k]. Coefficient space of the big leg A is F^d. The image of its flattening is the direct sum H of the spaces M_{a_b,c_b}⊗I_K in same-bank pair blocks; cross-bank blocks are zero. The map J from F^d to H, J(X)_b=X_b⊗I_K/√K, is an isometry. The tensor flattening is √K J^T (in physical coordinates), since it contracts the common K index. Decompose z_t=J(x_t)+y_t with

    x_t = (V_{tb} W_{tb}^T / √K)_b,     y_t ∈ H^⊥.

Let U be the d×r matrix with columns u_t, X the d×r matrix with columns x_t, Y the orthogonal residual column matrix y_t in the full pair-bank space. Then

    U X^T = √K I_d,       U Y^T=0.                                  (2)

The coefficients of J are real, so these identities hold exactly also for complex arrays. U has rank d, and rank Y≤r−d=s. Since both stacked V_t=(V_{tb})_b and W_t have Frobenius norm 1, ||x_t||²≤1/K. Thus y_t≠0 and s≥1. For any traceless K×K matrix G, the vector

    E_t(G) = (V_{tb} G W_{tb}^T)_b

is a fixed linear contraction of y_t: in each same-bank block contract inner h,k against G_{hk}; the projection onto H disappears since tr G=0. Therefore dim span_t E_t(G)≤s, even for completely oblique decompositions across separate products. This exact global rank-excess identity is the key.

Usual lower: trace of (2) gives √K d ≤ Σ_t λ_t||x_t||≤Γ/√K; hence Γ≥Kd, and Cauchy gives Φ≥K²d²/r. This is credited background.

## 2. Finite isotropic sign test (no Gaussian, no rounding)

Take 1≤s≤d/2, m=⌊d/(2s)⌋≥1, ℓ=min(⌊K/2⌋,⌊√m⌋)≥1. Let H_1,...,H_m have independent Rademacher ±1 entries over R; over C use independent real and imaginary Rademacher signs. Equivalently H_j=Σ_b ε_{jb} B_b for the usual real orthonormal basis of the real Hilbert space of real/complex K-square matrices (elementary matrices, plus i times them over C). Let Π(H)=H−(tr H/K)I and G_j=Π(H_j). This is an orthogonal projector for the real Frobenius inner product. Define P to be orthogonal projection in F^d onto complement of E=span_{t,j} E_t(G_j). For every full realization, rank P≥d−m s≥d/2. Crucially this P is common to all terms and kills each E_t(G_j). No actual data/input sampling.

Fix a single t and keep its coefficients fixed. S is the orthogonal spectral projection onto top ℓ right singular vectors of the stacked V_t. Set

    D = −[K/(K−ℓ)](S−ℓ I/K),      c = K/(K−ℓ)≤2,
    α_j = Re tr(D^* H_j),
    L = I + (1/m)Σ_j α_j G_j.

These are merely test coefficients, chosen separately for each t. D is traceless and ||D||_F²=ℓK/(K−ℓ)≤2ℓ; I+D=c(I−S). Rademacher covariance gives E[α_j H_j]=D, E[α_jG_j]=D, hence E L=I+D. All G_j are traceless and tr L=K identically. For every realization P (V_{tb} W_{tb}^T)_b = P (V_{tb} L W_{tb}^T)_b, because all individual E_t(G_j) are annihilated, even though multipliers α_j vary with t.

The mean full stacked product satisfies ||V_t (I+D) W_t^T||_F² ≤4/(ℓ+1): on the orthogonal complement of top ℓ singular vectors of V_t, squared operator norm≤1/(ℓ+1) since ||V_t||_F²=1; ||W_t^T||_F=1. Selecting corresponding same-bank blocks only reduces this norm. For complex matrices, transposition preserves Frobenius norm, and adjoints define S; no real restriction on factors.

For completeness the exact finite fourth sign identity for real scalars d_b and Hilbert-space vectors Z_b is

    E[(Σ ε_b d_b)² ||Σ ε_b Z_b||²]
     = (Σ d_b²)(Σ||Z_b||²) + 2||Σ d_b Z_b||² − 2Σ d_b²||Z_b||²
     ≤ 3(Σ d_b²)(Σ||Z_b||²).                                      (3)

It follows by grouping the four signs by even multiplicities, accounting for the quadruple-equal case once, using the real inner product, including for complex Hilbert spaces viewed as real. Apply with d_b=Re tr(D* B_b), Z_b=V_t Π(B_b) W_t^T. Parseval gives Σ d_b²=||D||_F². The squared Hilbert-Schmidt norm of the complex-linear map H↦V_t H W_t^T on the matrix coefficient space is ||V_t||_F²||W_t||_F²=1 (sum over the elementary basis gives products of column squared norms). Over the real Hilbert space it is respectively 1 or 2. Precomposition with orthogonal projection Π cannot increase it. Therefore

    E[α_j² ||V_t G_j W_t^T||_F²] ≤ 12ℓ.

Independence of the H_j gives variance of the mean ≤12ℓ/m, by centering and cancellation of all mixed inner products. Since P is a contraction (no independence from it needed), use the pointwise annihilation identity above and the unprojected mean/variance:

    E||P x_t||² ≤ (1/K)(4/(ℓ+1)+12ℓ/m)
                 ≤ 20/[K min(K,√m)].                             (4)

Indeed ℓ+1≥min(K,√m)/2 and ℓ/m≤1/min(K,√m). No Gaussian coupling or numerical model is involved; finite sign averaging is just a proof of existence/bounds on exact subspaces.

## 3. Trace against the common projection; batch and limits

Multiply (2) by P^T and take trace. Over C use algebraic transpose on P since the factorization is multilinear: trace(P^T)=rank P, and the summands are (P x_t)^T u_t. By ordinary absolute Cauchy,

    √K d/2 ≤ √K rank P ≤ Σ_t λ_t||P x_t||.

Take expectation; the left side is deterministic lower for every sign realization. Jensen and (4) give

    Γ ≥ K d sqrt(min(K,√m)) / (2√20).

When s≤d/2, floor(d/(2s))≥d/(4s), so min(K,√m)≥(1/2)min(K,√(d/s)). Squaring yields Γ²≥K²d² min(K,√(d/s))/160. Cauchy (Σλ_t)²≤rΣλ_t² finishes (1). For s>d/2 use the background bound, which indeed exceeds the claimed clipped absolute-constant bound. All shape and batch dimensions were arbitrary, and no assumptions that the given circuit or decomposition acts separately on products were used. A permutation of physical legs yields the same statement with any chosen edge K and complementary flattening dimension d.

The coefficient-growth conclusions also apply as liminf to any sequence of r-term decompositions whose coefficient tensors converge to the exact target in a fixed finite format: if Γ stayed bounded, normalized unit v_t,w_t and bounded u_t admit a converging subsequence, yielding an exact decomposition with the limiting Γ. The analogous statement for Φ follows compactness or (1). In particular scaling a border algorithm to approximate this fixed target cannot evade the finite exact lower by keeping the masses bounded below it; no finite-error rate asserted here.


## 4. Strong tail law: the instability cannot be concentrated in a few coefficients

For any set H of h<d term indices, define the remaining masses Γ_H=Σ_{t∉H}λ_t and Φ_H=Σ_{t∉H}λ_t². With t0=d−h, one has

    Γ_H ≥ K t0 / √160 · sqrt(min(K, sqrt(t0/s))),
    Φ_H ≥ K² t0²/[160(r−h)] · min(K,sqrt(t0/s))                     (5)

when 1≤s≤t0/2. For larger s use Γ_H≥K t0, Φ_H≥K²t0²/(r−h), and the clipped factor as above if desired. Set m=⌊t0/(2s)⌋ in §2 and additionally include in E the vectors conj(u_t) for t∈H (over R plain u_t). Then rank P≥d−h−m s≥t0/2. The individual finite sign moment proof (4) still holds unchanged for all remaining terms: only a contraction onto a smaller common subspace is used. In the exact trace identity the omitted summands vanish because u_t^T P x_t=⟨conj(u_t),P x_t⟩=0. Thus repeat the expectation proof with t0 replacing d in this one dimension ledger, and Cauchy over r−h terms. For the background case simply project off span(conj(u_t):t∈H) and use ||x_t||≤1/√K. No assumptions on how H was chosen, beyond fixed decomposition and set; simultaneous assertions follow as theorem for every H, not one universal sampled projector. All complex conjugations are explicit.

Consequently, sort the masses in descending order λ_(1)≥...≥λ_(r). Deleting the h largest gives λ_(h+1)≥Γ_H/(r−h). If s=o(d), choose t0=ceil(s(d/s)^θ), h=d−t0, with any fixed 0<θ<1. Then t0/s→∞, h=(1−o(1))d, and r−h=t0+s≤2t0 for large d. Thus at least h+1=(1−o(1))d of the scalar product slots individually satisfy

    λ_t ≥ Ω(K · min(sqrt(K),(d/s)^{θ/4})).                         (6)

For the Dec16 count with K=N^β, s=O(N^{2−λ}), this means almost every retained coefficient mass (fraction tending to one of all r slots) is at least Ω(K N^{min(β/2,θλ/4)}) for every fixed θ<1. In particular the growth penalty cannot be moved into a vanishing fraction of specially large coefficients. This is a geometric tail theorem about exact bilinear decompositions, not a claim that specific floating-point operations incur an error of that mass, nor any new result about arbitrary precision selection or rounding implementations.


## 5. Meaning in the explicitly adversarial single-product perturbation model

This is a numerical consequence in a narrowly specified *model of independent admissible local perturbations*, not a theorem about realized round-to-nearest operations.

Return to the actual exact three-leg bilinear formula (permute its legs so u is the first physical input, v the second, and w the output). Its slot masses λ_t are unchanged by this permutation. The linear forms and the output recombination are exact. Allow the t-th scalar product to be multiplied by 1+δ_t, with arbitrary |δ_t|≤η_t; all these allowances are independent in the sense that any combination in this product of intervals is allowed, including zero perturbation at every other product. This is a traditional worst-case local relative-perturbation sensitivity question. No statistical assumption, round-to-nearest realization, operand-dependent sign choice by an encoder, or hardware implementation is assumed.

For a nonzero slot t, choose the physical inputs A=conj(u_t)/||u_t|| and B=conj(v_t)/||v_t|| and set δ_t=η_t, all other δ=0. Their Frobenius norms are one, and their two evaluations in that slot are ||u_t|| and ||v_t||. Hence the error of this perturbed computation is exactly η_tλ_t in Frobenius norm. This yields the necessary condition

    η_t λ_t ≤ u0   for every t                                       (7)

for a guarantee ||computed C−AB||_F≤u0||A||_F||B||_F for every input and every allowed perturbation in this model. It does not require the other slots or intermediate outputs on these inputs to have any special values; their contributions are unchanged and exact.

Schoolbook multiplication with every product allowance u0 satisfies that normwise guarantee: for one product its error is componentwise bounded by u0 |A| |B|, whose Frobenius norm is at most u0||A||_F||B||_F. For separate batches, square and sum the individual Frobenius bounds, then use Σ_b a_b² b_b² ≤ (Σ_b a_b²)(Σ_b b_b²). Thus u0 is a matching, dimension-independent same-model classical reference, not a purported hardware error.

With r=d+s and s=o(d), (6) and (7) force substantially smaller allowances than u0 at almost every slot in **any** exact near-flattening-optimal scheme (as always, inputs witnessing single-slot sensitivity may differ between slots). For binary relative allowances η_t=2^{-p_t} and u0=2^{-p0}, the Dec16 leading count with fixed 0<β<1/2 and s=O(N^{2−λ}) forces

    p_t−p0 ≥ [β + min(β/2, θ λ/4)] log₂ N − O(1)                  (8)

for at least (1−o(1))N² of its scalar products, for every fixed θ<1. The implicit constant absorbs asymptotic constants in the product count and (6). This is a lower on the *allowance required by a worst-case local perturbation guarantee*: even if a small number of scalar products have zero allowance, the rest cannot all be given the classical allowance. It emphatically is not a lower on actual precision of implementations with correlated rounding, exact or compensated arithmetic, input-dependent changing decompositions, stochastic sign cancellations, or limited machine formats; no realized roundoff or actual hardware performance is inferred.

Additional direct problem credit: Z. Dai's dissertation, Complexity and Numerical Stability in Matrix Computations and Nonconvex Optimization (University of Chicago, 2023), Chapter 5 conclusion explicitly asks to understand the tradeoff between bilinear complexity and growth factor in MM (with 2×2 as example). https://knowledge.uchicago.edu/record/6455/files/Dai_uchicago_0330D_16880.pdf. Equation (1) is a uniform inverse tradeoff at the near-input-count regime, not the specific rank-7 finite-size optimization problem. Direct 2025–26 comparators reviewed again, including Solomonik–Bläser's simultaneous aggregation and Uznanski's leading-count theorem. No equal-scope rank-excess/tail law located.


## 6. Robust approximate bilinear frontier (stronger, no exact coefficient identity assumption)

Retain the same target and arbitrary mixed-batch slots, but now permit their coefficient tensor T_hat to differ from T. Assume the error in the largest-leg flattening has operator norm at most ε√K, for 0≤ε≤1/2; E_X,E_Y below are orthogonal parts of that error. This normalization has a direct accuracy meaning: for every fixed first physical input A, if the second bank B has any isotropic distribution with E[BB*]=I on its vectorized coefficient space, then

    E_B ||T_hat(A,B)−T(A,B)||_F² ≤ ε² K ||A||_F²
                                 = ε² E_B ||T(A,B)||_F².           (9)

The assertion for all A is equivalent to the stated flattening norm bound, because the left expectation is exactly the squared Frobenius norm of the error linear map in B, and the same-bank true maps A_b⊗I_K give the equality on the right. This is a characterization of the *approximate bilinear coefficient tensor* by a second-moment identity; not a rounding or average-to-worst numerical coupling theorem, and not equivalence to generic output-relative guarantees on individual B.

Flattening rank d still forces r≥d. Let s=r−d≥0, and define the integer

    η=max(1,s,ceil(ε sqrt(d r/K))),       F(t)=max(1,min(K,sqrt(t/η))).

For every set H of h<d slots and t=d−h, the remaining coefficient masses obey

    Φ_H ≥ K² t² F(t) / [4096 (r−h)],
    Γ_H ≥ K t sqrt(F(t)) / 1024.                                    (10)

The constants are absolute. No actual rounding errors are asserted. In particular at r=d+o(d), K→∞, any fixed ε≤1/2 still has η=o(d), so the coefficient-growth multiplier diverges even with this nonvanishing coefficient residual. Deleting the h=d−ceil(d/log(2+d/η)) largest masses shows at least (1−o(1))d slots have masses

    Ω(K min(sqrt(K),(d/η)^{1/4}/log(2+d/η)^{1/4})).

Indeed Φ_H≤(r−h)λ_(h+1)², d−h≫s since η=o(d); combine this with (10). For d=N²,K=N^β,r=d+O(N^{2−λ}) and fixed nonzero ε≤1/2, this is in particular

    Ω(K N^{min(λ/4,β/8)} /(log N)^{1/4}).

The extra coefficient growth persists for approximate bilinear maps with uniform-A relative isotropic-B RMS accuracy (9). For single-product perturbation sensitivity **around the approximate bilinear map**, the same aligned-input argument of §5 still applies. Even if comparing to the true T, the two allowed ±η_t perturbations in that slot differ by 2η_tλ_t in norm, so at least one of the two errors relative to T is at least η_tλ_t. No generic actual-rounding claim follows.

### 6.1. Reciprocal conditioning and approximate residual splitting

Continue the §1 normalization: equations (2) become

    U X^T=√K I_d+E_X,          U Y^T=E_Y,
    ||E_X||_op, ||E_Y||_op ≤ ε√K,     ||E_Y||_F² ≤ ε² Kd.

The isometry J has real coordinates, and these are orthogonal source restrictions of the flattening error. The Frobenius bound uses at most d singular values. As before ||x_i||²≤1/K, hence ||X||_F²≤r/K. The first equation makes U full row rank. Let its positive singular values be σ_l, with left singular vectors a_l and right singular vectors b_l. The row a_l* U X^T has norm≥(1−ε)√K, because a_l* E_X has norm at most ε√K. Since a_l*U=σ_l b_l*, and the b_l are orthonormal,

    (1−ε)² K Σ_l σ_l^(−2) ≤ Σ_l ||b_l* X^T||² ≤ r/K.             (11)

This is valid over C: X^T is algebraic transpose, but the orthogonal projection/test of its rows is Hermitian.

Set τ²=(1−ε)²η/r and let R be the Hermitian right singular projection onto the directions b_l with σ_l≥τK. By (11), the count of discarded positive singular directions is at most η (strict threshold ≤); ker U directions are not counted. Thus q=rank R≥d−η. In the complex case use

    Y_g=(R Y^T)^T=Y R^T,        Y_l=Y−Y_g=Y(I−R^T).

Their columns are in the same H^⊥ as Y. rank Y_l≤r−q≤s+η≤2η. The truncated pseudoinverse applied to UY^T=E_Y gives

    ||Y_g||_F² = ||R Y^T||_F²
               ≤ ||E_Y||_F²/(τ² K²)
               ≤ ε² d/(τ² K).                                    (12)

Using YR rather than YR^T would be incorrect over C; (12) arises from transposing a Hermitian projection of the ROW index of Y^T. No need to compute or condition an actual algorithm on these singular spaces.

### 6.2. Common projection and controlled leakage

For a traceless G, denote the map contracting the inner h,k indices of same-bank blocks of the residual by ℱ_G(y). On y_i, this equals (V_{ib} G W_{ib}^T)_b as in §1. Consider the same independent finite sign matrices H_j and G_j=Π(H_j). For t≥4η, set m=floor(t/(4η))≥1 and ℓ=min(floor(K/2),floor(sqrt m))≥1. Let P project orthogonally away from all vectors ℱ_{G_j}((Y_l)_i) across all slots and j, and from conj(u_i) for i∈H. Its rank≥d−h−m(s+η)≥t/2 by the rank bound on Y_l. It need NOT annihilate the contractions of Y_g. Its definition does not use any t-dependent coefficient weight.

For one fixed slot i choose S,D,α_j,L as in §2 from its stacked normalized V_i. Denote by V_i and W_i matrices stacked over all jobs; always select corresponding same-bank blocks when returning a vector in F^d. Write M_i=(V_{ib}W_{ib}^T)_b so x_i=M_i/√K. The exact identity from P eliminating the low-rank contraction is now

    P M_i = P (V_{ib} L W_{ib}^T)_b
              − (1/m) Σ_j α_j P ℱ_{G_j}((Y_g)_i).                (13)

The first term has unprojected mean-square ≤4/(ℓ+1)+12ℓ/m by the identical finite sign proof of §2 (projection even if correlated is a contraction). For the second, apply (3) with Z_b=ℱ_{Π(B_b)}((Y_g)_i), and d_b=Re tr(D* B_b), not with any new probabilistic assumption. The squared Hilbert-Schmidt norm of the map G↦ℱ_G(y) is the sum of the squared entries of the same-bank blocks of y in the complex elementary basis, since outputs contract a K×K matrix at each outer index pair. Over the realified basis it is therefore at most 2||y||_F² (real case factor1); Π cannot increase it. Thus each independent sign experiment satisfies

    E ||α_j ℱ_{G_j}((Y_g)_i)||² ≤ 12 ℓ ||(Y_g)_i||².

Convexity of squared norm of the mean and contraction of P bound the expected second term in (13) by this same quantity, without asserting a zero mean or an independence of P. The outer two terms give factor2. Summing over the remaining slots and using (12),

    Σ_{i∉H} E ||P x_i||²
      ≤ 2(r−h)/K [4/(ℓ+1)+12ℓ/m]
          + 24 ℓ ε² d/(τ² K²)
      ≤ 64(r−h)/[K F_m],       F_m=min(K,√m).                     (14)

For the last inequality the first term is at most 40(r−h)/(K F_m) by §2. Dividing the second by (r−h)/(K F_m) gives

    [24 ε² ℓ F_m dr]/[(1−ε)² η K (r−h)]
      ≤ [6 ε² d r t]/[(1−ε)² η² K (r−h)]
      ≤ 24,

since ℓF_m≤m≤t/(4η), t≤r−h, η²≥ε²dr/K and ε≤1/2. All inequalities are uniform for every set H.

### 6.3. Robust trace, constants and mass tail

For any sign realization, multiply the first perturbed flattening equation by P^T and take trace. P^T is also an orthogonal projection over C (conjugate of P); the trace error satisfies |tr(P^T E_X)|≤rank(P) ||E_X||_op. Therefore

    (1−ε)√K rank(P) ≤ |Σ_{i∉H} (P x_i)^T u_i|.

The omitted terms vanish by the conj(u_i) condition, and rank(P)≥t/2. Hence √K t/4≤√Φ_H √(Σ_{i∉H}||P x_i||²). Take expectation and Jensen; (14) yields

    Φ_H ≥ K² t² F_m / [1024(r−h)].

For t≥4η we have m≥t/(8η), so F_m≥min(K,√(t/η))/√8. In this range the clipped F(t) equals the unclipped factor. This proves the first inequality of (10) with constant1/4096. If t<4η, simply project off span(conj(u_i):i∈H), rank≥t, and use ||x_i||²≤1/K. The same approximate trace now yields Φ_H≥(1−ε)² K²t²/(r−h)≥K²t²/[4(r−h)] (and Γ_H≥(1−ε)Kt). Since F(t)≤2, this proves the clipped statement in the complementary range as well.

For nuclear mass, when t≥2 and s≤t, delete in addition h'=floor(t/2) largest remaining masses, giving t'=t−h'≥t/2. The first part of (10) forces the next largest λ to be at least K t' sqrt(F(t'))/[64(t'+s)]≥K sqrt(F(t'))/192, since s≤t≤2t'. All h' additionally removed masses are at least this large. Using h'≥t/3 and F(t')≥F(t)/√2, Γ_H≥Kt sqrt(F(t))/1024 as claimed. For t=1 or s>t use the simple trace Γ_H≥(1−ε)Kt, which suffices since F(t)=1. This is valid for every choice of original H and no exchange of probabilistic and singular-space choices: the latter are fixed from the coefficient decomposition.

Prior scope check repeated on current arXiv/GitHub/2025–26 direct Dumas et al., Dai–Lim, Solomonik–Bläser, Tunc (hexagon:2612.03138v1) and Uznański, including the 2026 Neural Learning of Fast Matrix Multiplication Algorithms (arXiv:2602.21797) whose empirical residual–growth branches concern particular learned schemes rather than this all-dimensions approximate barrier. No equal-scope uniform rank-excess/finite-residual lower located. The RMS equivalence (9) is elementary isotropic linear second moment, not a Gaussian perturbation or a distribution-coupled algorithm. All claims remain coefficient geometry and explicitly described single-slot sensitivity only.

The exact and robust approximate theorems were independently proof-audited and all literal finite verification checks independently reproduced byte for byte.
