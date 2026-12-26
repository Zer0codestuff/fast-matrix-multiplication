# Local free compression and the high-rate GPTQ pivot law for fast Hadamard rotations

26 December 2026. **Exact-real theorem, not an empirical quantization benchmark.** Let each deterministic real symmetric positive definite input `Sigma_n` have spectrum in a fixed interval [a,1], a>0, and let nu_n be its empirical spectral measure. It is not necessary that nu_n converge. Let H_n be any normalized real Hadamard matrix of order n; for Walsh it is computable by the usual fast transform.

For nu on [a,1] and t in (0,1), define the scalar profile (the notation of the primary GPTQ paper):

    T(s) = integral x/(s+x) dnu(x),    T(s_t)=t,
    h_nu(t)= t s_t/(1-t),              D(nu)=integral_0^1 h_nu(t) dt,
    h_nu(0)=AM(nu), h_nu(1)=HM(nu),
    Delta(nu)=(1/2) log_2(D(nu)/GM(nu)).

For a positive definite matrix B, let pi_k denote the actual k-th diagonal squared Cholesky pivot, equivalently det B_[k]/det B_[k-1] in the stated order. The high-rate basis gap of entropy-coded GPTQ relative to the per-column-step WaterSIC comparison is Delta(B)=(1/2)log_2[(sum pi_k/n)/(det B)^(1/n)], as in the primary paper. This is the high-rate basis gap, not total quantization rate including weight-side entropy or finite-bit/clipping effects.

**Theorem 1 (the missing local upper, with a uniform individual-pivot law).** Choose either:

* (A) R=W_in^T H_n W_out, where W_in,W_out are independent uniform signed permutations. The transpose convention is immaterial if H_n is replaced by its transpose; this is exactly the independent fake-Haar variant.
* (B) R=D1 H_n D2 H'_n P_out, with D1,D2 independent uniform sign diagonals, H_n,H'_n any normalized real Hadamards (the same Walsh matrix is allowed), and P_out an **independent uniformly random output permutation**. No input permutation is needed in this two-round variant.

For B=R^T Sigma_n R, almost surely,

    max_{1<=k<=n} |pi_k-h_(nu_n)(k/n)| -> 0,
    |sum pi_k/n-D(nu_n)| -> 0,
    |Delta(B)-Delta(nu_n)| -> 0.                              (T1)

For each fixed a, tolerance eta>0 and A0>0 the probability that any of these errors exceeds eta is O_{a,eta,A0}(n^(-A0)), uniformly over deterministic Sigma_n with the stated spectrum. This is for each preselected input, not a simultaneous assertion over inputs chosen after the rotation. The constants are not claimed practical for large condition number, and no exponential finite-size tail or actual low-bit performance is asserted.

This resolves the explicitly left-open matching upper for the **independent** fake-Haar rotation in Section A.5 of the primary GPTQ paper, with all-pivot convergence rather than only the rate gap. It also proves the same high-rate limit for two actual sign/Walsh rounds plus one independent randomized output order. For fixed a, the worst limiting gap for both laws is therefore precisely the Haar worst-case of that paper's Theorem 2, using its uniform-in-spectrum statement about the limiting functional; classical conditional Haar analysis is not our contribution. A single shared signed permutation W^T H W makes the order dependent on the inner rotated matrix; the proof here does **not** solve that correlated variant.

**Theorem 2 (a structured fixed-order obstruction).** For the sign-only two-round Sylvester Walsh law R=D1 H_n D2 H_n, with *no* output permutation and ordinary binary lexicographic Cholesky order, take n=2m and

    Sigma_n=diag(lambda_+ I_m, lambda_- I_m),
    0<lambda_-<lambda_+<=1.

Even at fixed bounded condition number, this law fails the paper's condition (L) at t=1/2: its leading-half spectral law is asymptotically the original two-point law, not its free half-compression. Its limiting normalized leading-half log determinant differs strictly from the Haar prediction. For lambda_+=1, lambda_-=1/4 the Haar minus true prefix limit is exactly (1/2) ln(9/8)>0. Thus the fixed-order two-round uniform pivot profile is false, not merely an unresolved finite-n effect. The separate [polarized rate companion](polarization/README.md) determines the full limiting mean pivot on this aligned family and gives a strict, exactly certified difference from Haar even for the full high-rate basis gap at condition 64. The unrestricted fixed-order worst-case rate gap remains open.

Both statements concern a covariance/Hessian and the exact numerical linear algebra of its Cholesky pivots. For Walsh, the rotations themselves use O(n log n) scalar arithmetic per vector, plus linear permutation/sign work. They say nothing about LLM accuracy, finite-rate entropy, wall time or hardware, and do not change the ordinary matrix multiplication exponent.

## 0. Primary comparison and independent scope

Fresh direct arXiv/GitHub/2025–26 literature gate: [How Much Does Random Rotation Help GPTQ? Sharp Worst-Case Rate Gaps in the High-Rate Regime, arXiv:2611.01669v1](https://arxiv.org/html/2611.01669v1), Definition 1, Theorem 1, Proposition 1(a), Proposition 7 and Appendix A.5. Theorem 1 proves the Haar result, including pointwise pivots away from the first boundary, and Theorem 2 determines the sharp worst spectral gap. Appendix A.5 lines 755–814 proves a lower bound for rotations satisfying free compression condition (L), and explicitly leaves the matching upper for fake Haar open, singling out concentration of a diagonal entry of a random leading-block inverse in the independent signed-permutation version. It also reports no evidence for violation of (L) after two sign-only rounds; our fixed-order construction addresses precisely that statement, not a new experimental finding. Section E.3 observes numerically that a randomized GPTQ order can remove attention-head alignment. The result here proves that order remedy at bounded condition and identifies a worst-case aligned obstruction without it.

[Anderson–Farrell, Asymptotically liberating sequences of random unitary matrices, arXiv:1302.5688v4](https://arxiv.org/abs/1302.5688), Corollaries 3.2, 3.5, 3.7 and Theorem 7.1, already prove normalized trace/spectral distribution results for suitable signed-permutation Hadamard rotations. [Vazquez-Becerra arXiv:2006.08902](https://arxiv.org/abs/2006.08902) treats trace fluctuation moments. The fresh December 18 Hexagon [Kline, Strong asymptotic freeness with less randomness, hexagon:2612.03894v1](https://hexagonmath.org/2612.03894v1), Theorem 1 / Corollary 2, claims strong convergence of normalized traces and polynomial operator norms (distinct from the unrelated arXiv identifier with the same digits). That recent preprint concerns preselected strongly convergent families, not uniform *coordinate* entries of compressed inverses or Cholesky pivots. Neither trace nor norm convergence alone gives the local statement used here; e.g., a polynomial can have an excellent empirical and norm limit while its diagonal is nonconstant. We use none of its proof or unverified technical claims.

The general prior [Large permutation invariant random matrices are asymptotically free over the diagonal, arXiv:1805.07045](https://arxiv.org/abs/1805.07045) concerns convergence of conditional moments in expectation/probability, under independent permutation-invariant families. The root-coordinate high-moment bound, independent exact-size subsets, joint uniform convergence over the entire order and individual inverse pivots below have a separate direct proof. [Zilca–Mendelson, arXiv:2604.23418v2](https://arxiv.org/abs/2604.23418v2) concerns one-dimensional marginals and full-vector Wasserstein discrepancy of two Hadamard stages, not inverse-pivot laws. The elementary concentration input below is [Rudelson–Vershynin, Hanson–Wright inequality, arXiv:1306.2872](https://arxiv.org/abs/1306.2872) and the standard scalar without-replacement bounded Hoeffding inequality. All these uses are specified. Current same-scope searches for the explicit A.5 local upper, diagonal Hadamard compression resolvents, and fixed-order two-round obstruction found no equal-scope answer; negative searching is not proof of absence. We make no claim to reinvent free compression or Haar pivots in this proof.

## 1. A local compression lemma from flat centered powers

Suppose X_n is real symmetric with spectrum in [a,1], independent of a uniform coordinate ordering. It can be random. Suppose for each fixed maximum degree d and any A0 there is C=C(d,A0) such that outside probability O(n^(-A0)) every centered power A_j=X_n^j-m_j I, m_j=tr X_n^j/n, 1<=j<=d, satisfies

    max_{u,v}|(A_j)_{uv}| <= C sqrt(log(2n)/n).                 (1)

These are entrywise bounds including the diagonal, not merely a norm or trace bound. We now show every selected diagonal entry of every inverse leading principal block converges uniformly to the free-compression inverse mean of nu_n, where nu_n is the spectrum of X_n. No invariance of its eigenvectors is assumed.

Fix k and a root i conditional on i belonging to the uniform k-set J_k. Then the other k-1 indices form a uniform subset among n-1 positions. Put t=(k-1)/(n-1). We first replace the other indicators by independent Bernoulli(t), keep the root selected, and only at the end condition on their total k-1. Let P be the resulting diagonal projection and Q=P-t I. All nonroot Q_{jj} are independent, centered and bounded by one; Q_{ii}=1-t is a fixed scalar. Their count event has probability at least 1/n, since k-1 is a mode of Bin(n-1,t) and hence has mass at least 1/n. At t=0,1 this probability is one. Conditioning gives exactly the desired uniform subset. The proof works with any n>=2, including k=1,n.

For any fixed ell>=1 and choice of d_j>=1, consider the arbitrary centered alternating interior word

    Z_i = [A_(d_1) Q A_(d_2) Q ... Q A_(d_ell)]_{ii}.

Conditional on X with (1), expand its even h-th moment, h a fixed positive even integer. Each copy of Z_i is a path with ell matrix factors of size <= b_n=C sqrt(log(2n)/n), and ell-1 internal vertices each carrying a Q. In the product of h paths the endpoints are fixed at i. A nonroot internal label that occurs only once forces that term's expectation to zero, regardless of repeated actual matrix entries. Therefore the number of distinct nonroot labels in a surviving term is at most h(ell-1)/2. There are finitely many equality patterns of this many slots, at most C_{h,ell}, and at most n^{h(ell-1)/2} assignments of actual distinct nonroot positions. Root occurrences may be arbitrary and contribute bounded scalars. Each term is bounded by b_n^(h ell), since Q factors have magnitude <=1. For a real matrix h even makes the power equal |Z_i|^h. Thus

    E[|Z_i|^h |X] <= C_{h,ell,d,A0} n^(-h/2) log(2n)^(h ell/2).     (2)

This argument includes repeated labels, zero matrix entries, diagonal factors, ell=1 with no internal Q, and coincident matrix degrees. It does not import freeness for these coordinate moments. Conditioning on the exact count increases this moment bound by at most n. Choose Markov threshold n^(-1/8): the conditional failure for each i,k is bounded by a constant times n^(1-3h/8) log(2n)^(h ell/2). Union over the n^2 possible k and selected roots i; the nested sets from the actual uniform ordering can be dependent, because only their marginals were used. For each fixed finite word family and any target polynomial failure choose h sufficiently large (and A0 sufficiently large for (1)). Then with the stated probability all those coordinate entries are <=n^(-1/8) simultaneously. Extra Q at an endpoint is just multiplication by Q_{ii}; no change in this estimate.

## 2. Algebraic reduction and the free comparison scalar

The only facts of free probability needed here are the defining vanishing of traces of alternating centered words in free variables and the free-compression harmonic-mean identity already stated in the primary paper.

For any fixed d>=1, the entry at selected root i of (P X P)^d is an actual word in X,P. It is identical to the entry of the d-th power of the principal block X[J_k,J_k] in its own coordinates. Expand this word using X^j=m_j I+A_j and P=t I+Q. Merge adjacent factors of the same kind whenever a scalar term removes an intervening factor: products of polynomials in X are polynomials in X, which can again be split into scalar plus centered powers; powers of Q reduce by

    Q²=(1-2t)Q+t(1-t)I.

Each merge or scalar removal reduces the number of alternating factors; there is a finite expansion into I,Q and centered alternating words, with at most d matrix powers in any term and no power of X above d. Coefficients are polynomials in t,m_1,...,m_d with finite constants depending only on the fixed d. They are uniformly bounded on the relevant compact inputs. A product of centered X-polynomials is first multiplied, then centered; it is not assumed to be centered automatically. For a selected root, pure I and Q evaluate to 1 and 1-t respectively; all other reduced words have at least one centered power and vanish to O(n^-1/8) on the event in Section 1. This gives a deterministic scalar b_d(t,m_1,...,m_d) plus an error tending to zero uniformly in k and selected i. The constant term d=0 is one in block coordinates.

To identify b_d, do EXACTLY the same algebraic expansion in the abstract tracial algebra of a positive variable x with law nu_n and a free projection p of trace t. For t>0 the normalized trace in p's corner is tau(p . p)/t. Terms I and q=p-tI have corner means 1 and 1-t. Every nontrivial alternating centered word having an x-factor has zero corner mean: remove q factors at the two ends next to p using p q=q p=(1-t)p (cyclically at the right end if necessary), and expand the remaining left p=tI+q. Both resulting traces are alternating centered traces, hence zero. This also covers a lone centered x-power and alternating endpoints that are both x factors. The corner moment of (p x p)^d is thus b_d, which is exactly the d-th moment of the free compression (nu_n)_t. This algebraic proof identifies the scalar independently of any convergence of nu_n. At t=0 the same polynomial expression defines its continuous extension. Since b_d is a fixed polynomial on compact arguments and |(k-1)/(n-1)-k/n|<=1/n, we may replace t by k/n at an additional O_d(1/n) error. At t=1 this is the original moment. Consequently for every fixed d,

    max_{k,i in J_k}| [X[J_k,J_k]^d]_(i,i) -
                       integral x^d d(nu_n)_(k/n)(x) | -> 0.    (3)

The indices on the left refer to the physical vertex i in the block. The uniform polynomial failure statement for a fixed positive accuracy follows from Section 1; empirical spectra nu_n need not converge, and all estimates are uniform over their values on [a,1].

## 3. Inverse diagonals, all Cholesky pivots, and rate

Every principal block X[J_k,J_k] and each free compression have spectra in [a,1], the former by interlacing and the latter because a p<=p x p<=p in the corner. Use the fixed polynomial

    p_D(x)=sum_{j=0}^{D-1}(1-x)^j,
    sup_{a<=x<=1}|x^-1-p_D(x)| <= (1-a)^D/a.

For any fixed positive target accuracy choose D sufficiently large before n. Apply (3) to its finitely many coefficients. Both approximation errors (literal block inverse in operator norm and the free integral) are bounded by the displayed tail. This yields uniformly over all k,i selected,

    [X[J_k,J_k]^-1]_(i,i) - integral x^-1 d(nu_n)_(k/n)(x) ->0.     (4)

For each accuracy and any polynomial failure exponent the preceding event estimates hold; countably many accuracy choices and summable failures give the almost sure uniform convergence, with no independence across n required. The order can include sign flips on these coordinates; conjugation by a diagonal sign does not change diagonal inverse entries or pivots.

The primary paper Proposition 1(a) identifies the reciprocal of the integral in (4) with h_(nu_n)(k/n), the harmonic mean of the free compression. Every diagonal inverse entry and its target lie in [1,1/a]. The reciprocal is 1-Lipschitz there. At the k-th pivot, the diagonal inverse entry of the leading k-block for its last coordinate is exactly 1/pi_k, by the elementary scalar Schur complement. Thus (4) implies all-pivot convergence in (T1), including k=1. The profiles are monotone decreasing, lie in [a,1], and their Riemann sum differs from the integral by <=1/n uniformly over spectra (upper/lower Darboux sums telescope). The mean-pivot result follows. The GM of X is unchanged by rotation, and the log of a positive mean in [a,1] is 1/a-Lipschitz, proving the Delta statement and its polynomial failure. This completes the local compression lemma.

## 4. Flat centered powers from actual fast rotations

Write a normalized real Hadamard as H with entries h_{ui}/sqrt(n), h_{ui}=±1, orthogonal columns. For any deterministic symmetric C with spectral norm <=1 and an independent fair sign diagonal D, a coordinate entry of H^T D C D H is a Rademacher quadratic form. Its matrix coefficient is the symmetrization of diag(h_:i) C diag(h_:j)/n. Its spectral norm is <=1/n and Frobenius norm is <=1/sqrt(n), by orthogonal signs and ||C||_F<=sqrt(n). Its expectation over D is exactly

    E_D [H^T D C D H]_{ij} = n^-1 sum_u h_{ui} h_{uj} C_{uu}.  (5)

Hanson--Wright gives for v>0 tails <=2 exp[-c min(n v²,n v)]. In particular deviations above C sqrt(log(2n)/n) have arbitrarily small polynomial failure by choosing C. The identity and bound apply to every fixed power C^j of an SPD input, since orthogonal conjugation preserves powers and their norms. We specify the remaining deterministic/conditional means for each law.

(A) Let W_in=D Pi with independent uniform permutation Pi and signs D, so the inner matrix is X=H^T D Pi Sigma Pi^T D H. Its j-th power uses C=Pi Sigma^j Pi^T. For i=j (coordinate labels not powers), (5) equals the trace average exactly. For i!=j the signs h_ui h_uj are balanced, half each by Hadamard orthogonality. Under the uniform permutation, the diagonal entries of Sigma^j are matched to this balanced set by sampling without replacement; each is in [0,1]. Scalar Hoeffding yields a tail <=2 exp(-c n v²) for the mean (5) about zero. Conditional Hanson--Wright gives the remaining deviation regardless of Pi. Union over n² entries and any fixed number of powers proves (1), with arbitrarily small polynomial failure uniformly over Sigma. X is independent of W_out by construction, so Section 3 applies to the actual sorted order of B=W_out^T X W_out.

(B) Put T=H^T D1 Sigma D1 H from the first sign/Hadamard round. By (5) and Hanson--Wright, only its own centered **diagonals of powers** are needed: for each fixed j, max_u |(T^j)_(u,u)-m_j| <= C sqrt(log(2n)/n) with arbitrarily small polynomial failure, without any random permutation. The second stage is X=H'^T D2 T D2 H'. Conditional on T, (5) for its j-th power has diagonal mean exactly m_j. At an off-diagonal entry the constant diagonal m_j cancels by column orthogonality of H', and the remainder is at most the maximum earlier centered diagonal magnitude. Apply independent second-stage Hanson--Wright to all entries, union and combine the guards. This proves (1) with no input permutation. The independent P_out in law (B) supplies exactly the uniform ordering required in Sections 1--3. No change to either sign distribution, replacement by Gaussians, or assumption that mixing produces a Haar orthogonal matrix. It only supplies the needed flat powers.

The worst limiting rate gap in each law follows from (T1) and the primary Theorem 2. Indeed the uniform per-input probability estimate rules out any preselected optimizing sequence with a larger limiting gap, while deterministic diagonal quantile matrices for an extremizing measure attain the corresponding Haar gap. Compactness of measures on [a,1] and continuity are already proved in primary Lemma A.4. This transfers the established Haar condition-number extremal value, including its large-kappa asymptotics after taking the n limit for each fixed a. It is not a joint high-condition growth theorem.

## 5. Exact two-round counterexample with natural Walsh order

Write m=n/2, H_n=H_2 tensor H_m, H_2=2^(-1/2)[[1,1],[1,-1]]. Set a0=(lambda_++lambda_-)/2, b0=(lambda_+-lambda_-)/2>0 (a0 is not the previous lower endpoint a). The diagonal Sigma_n in Theorem 2 commutes with the first sign matrix D1. Conjugation by H_n gives exactly

    H_n D1 Sigma_n D1 H_n = [[a0 I_m, b0 I_m],[b0 I_m, a0 I_m]].

Write D2=diag(D_+,D_-), C=D_+D_-=diag(c_1,...,c_m). The c_j are independent fair signs. A second Walsh conjugation gives the literal block diagonal matrix

    R^T Sigma_n R =
       diag(a0 I_m + b0 H_m C H_m, a0 I_m - b0 H_m C H_m).     (6)

Indeed D2 changes the first cross block to b0 C, and H_2 diagonalizes the two-by-two block form. No asymptotic approximation was made in (6). The leading half has eigenvalues a0+b0 c_j, i.i.d. fair draws from the original two-point law nu=(delta_lambda_++delta_lambda_-)/2. By scalar concentration and Borel--Cantelli along Walsh sizes, the leading block's empirical measure converges almost surely to nu. Its centered second moment converges to b0²; the free compression of nu by trace t has centered second moment t b0² (the moment formula follows immediately from centering and freeness, or from the degree-two reduction in Section 2). At t=1/2 these differ. Condition (L) is therefore false for this actual distribution even with fixed condition number.

There is also a direct Cholesky obstruction, stronger than a discrepancy of some unrelated spectral statistic. Sum ln pi_k over the first m pivots equals ln det of the first block in (6). Normalize by n. The almost sure limit is

    F_fixed(1/2) = (1/4)(ln(lambda_+)+ln(lambda_-))
                 = (1/2)ln g,   g=sqrt(lambda_+ lambda_-).

From primary Lemma A.5 and Definition 1 the Haar normalized prefix log determinant is F_Haar(t)=integral_0^t ln h_nu(s) ds. At t=1/2, the root s_t of the two-point equation is g; evaluating the exact envelope formula in Lemma A.5 gives

    F_Haar(1/2) = ln((sqrt(lambda_+)+sqrt(lambda_-))/2).

Indeed (1+lambda_+/g)(1+lambda_-/g)=(sqrt(lambda_+)+sqrt(lambda_-))²/g, and the remaining entropy term is -ln 2. Hence

    F_Haar(1/2)-F_fixed(1/2)
     = ln[(sqrt(lambda_+)+sqrt(lambda_-))/(2 (lambda_+lambda_-)^(1/4))]>0.

For 1 and 1/4, the ratio inside the log is 3/(2 sqrt(2)), so the positive log gap is exactly (1/2)ln(9/8). All eigenvalues and pivots remain uniformly in [1/4,1], so a uniform Haar individual-pivot limit would force the prefix sum to have the Haar integral limit. Even convergence uniformly away from a vanishing fraction at the start would force it by bounded logarithms. This is a genuine counterexample to the fixed-order extension of the profile at all sizes tending to infinity. Theorem 1(B) rigorously removes it with an independent output order. We make no inference from this prefix discrepancy alone about the full mean-pivot worst-case sign-only law. The [companion](polarization/README.md) proves the distinct full-rate comparison by an actual scalar recursion and separated exact inequality.

## 6. Exact reproduction and scope

The standard-library rational checker verifies literal Hadamard sign/permutation powers, exact conditional sign expectations and two-stage diagonal Fourier bounds, all finite centered-word/root Bernoulli expansions and count conditioning in its tested sizes, the algebraic scalar/centered reductions and first free-compression moments, exact block inverse and Cholesky pivot identities (including arbitrary order), and the counterexample's full block entries, leading-block moments and determinants. It verifies deterministic algebra on explicit small instances, not the asymptotic concentration inequalities or free probability itself. The probability proof is in Sections 1--5. This is an exact-real mathematical result, not a new implementation of GPTQ or evidence of actual model accuracy.
