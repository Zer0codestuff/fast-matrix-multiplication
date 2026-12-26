# Unconditional adaptive transpose-free Schatten classification, at arbitrarily slowly growing condition and on known involutions

26 December 2026. **Independent theorem in exact-real numerical information complexity.** A fixed but unknown real m×n matrix is accessed only through arbitrary adaptive forward products A x, one full vector per query, with no transpose/entry/shifted-inverse oracle and unrestricted measurable local computation. All probabilities of success are at least 2/3 on every promised fixed input. Let r=min(m,n), and let (S_p) denote the Schatten norm (or the usual positive-p quasi-norm when p<1).

For every FIXED real 0<p<∞ that is not a positive even integer, and FIXED 0<ε<1, (1±ε) approximation of (S_p(A)) requires

    Ω_(p,ε)( r / (log r)^{C_(p,ε)} )

forward queries, unconditionally. The lower holds even for full-rank square real INVOLUTIONS (A^2=I) with all eigenvalues ±1, multiplicities known, and both ordinary matrix condition and a diagonalizing eigenbasis condition at most a fixed power of log r. No Yang tensor estimate, arbitrary-sketch lower theorem, or unproved statistical assumption is used. It also holds for all rectangular shapes by known zero-padding the active square block, which has maximal possible rank r. For arbitrary full-rank inputs of those shapes the standard right row-space embedding gives O_ε(r) queries, so the polynomial-order classification is tight.

More quantitatively there are fixed constants (M,C_0,c_0,C_1) depending only on p,ε, such that for every sufficiently large r and integer (K) with (C_0≤K≤floor(log r)), the same known-spectrum involution class with

    κ_2(A), κ_2(S) ≤ C_1 (K+1)^M

has query lower

    Ω_(p,ε)( r^{1−12/K}/(K+1)^{3M} ).                               (T)

Here (S) is some real diagonalizing basis. Constants can be increased to cover ordinary finite exceptions. In particular for ANY given divergent condition ceiling (𝒦(r)→∞), no matter how slowly, this class has worst-case query complexity (r^{1-o(1)}); choose the largest K allowed by the explicit bound, capped at log r. In contrast for every fixed condition ceiling 1<κ_0<∞, and fixed ε, even arbitrary full-rank inputs with that ceiling admit an O_(p,ε,κ0)(r^{1−c_(p,ε,κ0)}) one-sided query algorithm with c>0. We prove that upper below by polynomial approximation and credited covariance-moment estimation. This is a polynomial-order transition, not a sharp joint exponent in p,ε,κ or exact logarithmic savings. At κ0=1 full-rank matrix singular values equal and query one suffices.

Together with the independent [operator/even-p theorem](../operator-even-p-and-known-spectrum-obstructions/README.md) for all shapes, fixed even p costs Θ(max(1,r^(1−4/p))) at fixed accuracy; p=∞ costs Θ(r) at fixed relative error, and has the separate sharp growing-factor and shrinking-error laws. Thus the entire positive Schatten family has an unconditional forward-only polynomial query classification. This is not a bound for unrestricted oblivious scalar sketches, arbitrary two-sided queries, streaming, hardware, or ordinary matrix multiplication exponent. The hard Gaussian columns and sphere law are analytical probability distributions on unknown inputs, not an algorithm for sampling Gaussian vectors in finite precision.

## 0. Fresh primary gate and precise novelty

Halikias–Hochstenbach–Townsend, [Transpose-free linear algebra, arXiv:2606.01335v1](https://arxiv.org/html/2606.01335v1), §9 asks explicitly about stronger p-dependent lower bounds for adaptive forward sketches, beyond their rank-one Frobenius-type lower. The earlier [operator/even-p theorem](../operator-even-p-and-known-spectrum-obstructions/README.md) establishes the adaptive orthogonal reduction and exact all-shape operator/even-p results. Li–Woodruff [2202.09797](https://arxiv.org/html/2202.09797) Theorem4 and Cor6, Li–Nguyen–Woodruff SODA14, and Kong–Valiant [1602.00061v5](https://arxiv.org/html/1602.00061v5) Theorem1/Proposition3 are credited for fixed even-p prior lower and covariance-moment upper. Chu–Cortinovis LAA 2025, *Improved bounds for randomized Schatten norm estimation of numerically low-rank matrices*, [DOI primary landing](https://www.sciencedirect.com/science/article/abs/pii/S002437952500151X), improves Gaussian even-moment variance; not the unknown adaptive non-even lower. Thépaut–Verzelen [2111.13551](https://arxiv.org/abs/2111.13551), Annals of Statistics 2024, studies matrix norms from explicitly NOISY entry observations, a distinct estimation model. Sun–Woodruff–Yang–Zhang ICALP19 rank testing is credited, no new p=0 result.

**Corrected recent primary attribution:** the latest official arXiv [2608.22247v3](https://arxiv.org/html/2608.22247v3) (August27) by Lin F. Yang already proves near-quadratic general oblivious *linear measurement* bounds for ALL fixed non-even p>0, not merely the nuclear norm in v1. In particular its Appendix A.5 has the same polynomially bounded fractional-moment pair used in §1 (credit explicitly, not novel here). Appendix F also supplies non-even upper bounds using three row sketches; note their resulting one-sided polylog savings in §5. The earlier conditional scalar-pair approach is not a novelty relative to v3 and is not used in this proof. Our novelty is a substantially simpler direct ONE-SIDED adaptive proof: a truncated rank-one covariance likelihood, matching moments by independent orthogonal-coordinate replacement, and an arbitrary slowly growing condition lower even on known involutions. It uses no Yang particle-path, tensor, Fisher-information, or streaming transfer theorem. Fresh targeted arXiv/GitHub/2025–26 direct and keyword searches for moment-matched spiked covariance priors, Schatten norms from adaptive matvecs, spectrum estimation under condition promises, and known-spectrum involutions found no equal-scope unconditional result in that model. Negative searches are not proof of absence. Related classical spiked covariance second moment and sparse PCA testing are well-established; the single-spike estimate is derived below including large-amplitude truncation and high-order cancellation, rather than claimed as a new Gaussian likelihood identity.

## 1. Credited scalar moment witness, bounds uniform in moment order

Write a=p/2, not an integer. Fix a very large ratio C_* depending on p,ε. For sufficiently large fixed integer M and any integer K≥ceil(a)+1, put x_0=0, x_j=j^M, j=1,...,K+1, B=(K+1)^M. The barycentric weights w_j=1/∏_(l≠j)(x_j−x_l) have alternating signs and satisfy ∑w_j x_j^k=0 for k=0,...,K by Lagrange interpolation leading coefficient. Normalize the positive and negative classes to two probability laws ν_0,ν_1 (same normalizing mass). This is the Yang v3 Appendix A.5 moment-pair construction; include its elementary argument here so no result of that preprint is assumed.

Put R_j=|w_j/w_0|, f_j=(j−1)!/j^(j−1) for j≥1. Then

    f_j^M ≤ R_j ≤ f_j^(M−1) exp(π² j/(3M)).

Indeed split the product at j, use j^M−l^M≥(j−l)j^(M−1) for l<j and ∏l/(j−l)=1. For l>j expand −log(1−(j/l)^M) in its series and bound the sum by the integral ∑_(h≥1)h^-1 j/(Mh−1)≤π²j/(3M). For g_j=j^a f_j,

    g_(j+1)/g_j = ((j+1)/j)^(a−j),
    g_j^M ≤ x_j^a R_j ≤ j^a g_j^(M−1) exp(π²j/(3M)).

There is a unique maximum at j=floor(a)+1 (since a noninteger), and for all j≥J(a) fixed sufficiently large the ratio ≤exp(−1/3). The ratio of any other fixed j contribution upper to this anchor lower goes to zero as M→∞. The tail j≥J is bounded by twice its first term for M large, so it too becomes negligible uniformly over all K. Increase M once so the a-moment ratio is >C_*, larger sign class labeled 1. The larger a moment is bounded below by a positive constant h_*>0 independent of K (normalizing total relative weights bounded). For EVERY fixed b≥0 both Eν x^b are bounded above by a finite constant depending on b,M, uniformly in K: use the same upper formula with j^b f_j and its eventually geometric decay. This gives bounds in particular on moments a, 2a, and max(a−1,0) without dependence on B.

Choose a fixed positive scalar δ≤1 sufficiently small. If 0<a≤1, |(x+δ)^a−x^a|≤δ^a; if a>1 the mean value theorem gives ≤C_a δ(1+x^(a−1)). Thus the means of (δ+x)^a are still separated by any desired fixed constant ratio after taking a sufficiently large C_* and then choosing δ small. Uniform nonzero lower on the larger mean and uniform upper on both second moments persist. Adding also δ^a to both means (one baseline coordinate per spike) preserves a large constant ratio by reducing δ. These bounded moments justify a CONSTANT δ instead of a polynomially small one. The support upper for scaled spike amplitudes λ/δ is H=B/δ, and the scaled laws still have identical moments through K.

## 2. A direct high-order spiked covariance comparison

Here is the key independent lemma. For d≥2, consider q samples (columns) of (N(0,I_d + α u u^T)), u a fresh hidden uniform unit vector in R^d drawn once and held, and amplitude α independently from a law μ on [0,H], H≥1. Let P_μ be the observed d×q matrix distribution. Let μ_0,μ_1 have exactly matching moments through K. For a parameter R≥2 (large dimension reference), write L=log R, take any S≥2, and assume

    q+L ≤ c d/(S H³),       d/(S H²) ≥ C log R                      (1)

with sufficiently small absolute c and sufficiently large C. Then

    TV(P_μ0,P_μ1) ≤ C' S^{-K/2} + C' R^{-10}.                      (2)

The explicit R exponent is just a convenient high-probability reserve and can be increased by constants in (1). We give the proof rather than invoking a multispike model or tensor estimate.

Let P_* be q independent standard Gaussian columns. For fixed α,u, its likelihood ratio is

    L_α,u(Y)=(1+α)^(-q/2) exp[ (α/(2(1+α))) ||Y^T u||² ].

Use the SAME truncation event for every amplitude/direction, with amplitude-dependent threshold:
T_α,u(Y)={||Y^T u||²≤C_T(1+α)(q+L)}, C_T a large fixed constant. Set Ltilde=L times that indicator. Under the alternative, ||Y^T u||²/(1+α) is χ²_q; its upper exponential tail follows from E exp(χ²_q/4)=2^(q/2). Thus every likelihood loses at most R^-40 of mass, uniformly α,u. The mean Ltilde mixtures are subdensities; their L1 difference plus twice this mass error controls the true TV.

For independent sphere directions u,v and amplitudes α,β, set t=<u,v>. The **untruncated** second product moment, wherever (1-αβ t^2>0), is

    E_* L_α,u L_β,v = (1−αβ t²)^(-q/2).                           (3)

To prove this, integrate the Gaussian quadratic form with precision
J=I−a_α uu^T−a_β vv^T, a_α=α/(1+α), a_β=β/(1+β). The first rank-one modification is SPD and its inverse I+α uu^T. The next inverse denominator is (1−αβ t²)/(1+β). Thus J SPD exactly on the asserted event and det J=(1−αβ t²)/((1+α)(1+β)). Gaussian integration gives (3) and under the normalized joint tilt each column is N(0,J^-1). In particular

    u^T J^-1 u = (1+α)(1+β t²)/(1−αβ t²),
    v^T J^-1 v = (1+β)(1+α t²)/(1−αβ t²).                        (4)

These follow by the same rank-one inverse formula. The second moment may actually be infinite on other direction pairs; discarding them from an untruncated computation would be incorrect. We handle their TRUNCATED contribution explicitly.

Let E be the direction-only event (t^2≤1/(2 S H^2)), independent of the amplitudes. On E, αβ t²≤1/(2S)≤1/4 and both variances in (4) are ≤2 times their individual alternative variances. Gaussian chi-square tail at the chosen C_T threshold bounds the probability of either truncation failure under the joint tilt by 2R^-40. Therefore the truncated second product differs from (3) by at most 2R^-40 times (3), on E.

For two independent uniform sphere directions, the exact moments
E t^{2j}=(2j−1)!!/[d(d+2)...(d+2j−2)] imply

    E exp(s t²) ≤ (1−2s/d)^(-1/2) for 0≤2s<d,
    P(|t|>x) ≤ sqrt(2) exp(−d x²/4).

The moment identity follows from polar decomposition of a standard Gaussian (or one-coordinate beta density); take s=d/4 for the probability bound. Thus the expectation of (3) on E is at most E exp(qH² t²)≤2 by (1).

Outside E, the two TRUNCATED likelihoods are pointwise bounded, because their exponents are at most (C_T(α+β)(q+L)/2≤C_T H(q+L)) in product and scalar prefactors ≤1. Their integrated conditional product is consequently bounded by this exponential as well. Averaging over outside directions gives

    E_{u,v} 1_(E^c) E_* Ltilde_α,u Ltilde_β,v
       ≤ sqrt(2) exp[C_T H(q+L) − d/(8 S H²)].

Choose c in (1) small so this is ≤sqrt(2) exp[−d/(16 S H²)]≤R^-40 by sufficiently large C. The bound is uniform for α,β in [0,H], including zero amplitudes, and never invokes the divergent full second product at large overlaps. We have proved
the truncated cross-kernel equals the direction average of 1_E (1−αβt²)^(-q/2), up to a uniform absolute O(R^-40) error.

Let (Δ=μ_0−μ_1) signed measure with total variation norm ≤2. The squared L2(P_*) distance of their truncated mixture densities is the double integral of this cross-kernel against Δ(α)Δ(β). Tonelli for nonnegative components or bounded truncated products justifies interchanging integrals. On E the absolutely convergent binomial series is

    (1−αβ t²)^(-q/2) = Σ_(j≥0) (q/2)_j (αβ)^j t^(2j)/j!.

Every coefficient j≤K vanishes after integrating against Δ⊗Δ, since it is proportional to ((∫x^j dΔ)^2=0). For j>K bound |∫x^j dΔ|≤2H^j and use the exact geometric tilt:

    Σ_(j>K) (q/2)_j H^(2j) t^(2j)/j!
       ≤ S^{-(K+1)} (1−S H² t²)^(-q/2).

The right kernel on E is ≤exp(q S H² t²), because S H² t²≤1/2, and its direction-average is ≤2 by (1). Therefore the L2 squared distance is ≤8 S^{-(K+1)}+O(R^-40). Cauchy-Schwarz, reference P_* probability one, plus the first truncation mass bound, gives (2). All constants uniform over shapes q,d and amplitudes as long as (1) holds; q=0 trivial. No moment mismatch or formal infinite likelihood subtraction occurs.

## 3. Orthogonal-direction hybrid and actual matrix norm separation

Let hard square order N be large, b=floor(N/2), and choose a_0=floor(c_ε b) a sufficiently small fixed positive fraction of b; use name a_0 for this dimension, distinct from fractional exponent a. Let k=floor(a_0/2). Generate a Haar orthonormal k-frame u_1,...,u_k in R^{a_0}, independent of amplitudes λ_i iid from ν_j of §1, j=0 or1. Choose covariance

    Σ = δ I_(a_0) + Σ_(i=1..k) λ_i u_i u_i^T.

Draw a_0×b array X of b independent Gaussian columns with this covariance, i.e. conceptually Σ^(1/2) G with standard rectangular Gaussian G. This matrix law is right-orthogonally invariant, including the case of unknown random covariance independent of G. Its nonzero singular values are those of this actual array; we do NOT replace the fixed input's norm by an expected covariance norm without a concentration argument.

For the first q canonical columns, compare the two prior distributions by k hybrids replacing λ_i one at a time. At each hybrid, reveal (as identical analysis side information on both laws) all the OTHER k−1 orthonormal directions and their amplitudes. The unexposed u_i is uniform on the sphere of their orthogonal complement of dimension d=a_0−k+1 (conditional Haar frame). That complement's covariance, after dividing the samples by sqrt δ, is exactly I_d+(λ_i/δ)u_i u_i^T; the already known coordinates have the SAME independent Gaussian law on the two sides. Condition on other directions/amplitudes, apply §2 in an orthogonal chart of the complement. This conditioning does not reveal the remaining direction, and the lower bound is not pretending that correlated frame vectors are independent. The side information distribution is common; total variation after hiding it is bounded by the uniform conditional comparison. Triangle across k hybrids gives

    TV(first q columns law0,law1) ≤ k C'(S^{-K/2}+N^-10).

Set R=N, H=B/δ, S=N^(12/K), and choose integer K≥C_0 large fixed, K≤floor(log N). Then S≥exp(12)>2 and S≤N^1/4 after taking C_0≥48. H=(K+1)^M/δ≤polylog N uniformly. Hence d/(S H³)≫log N uniformly in this range. All hypotheses (1) hold for q≤c' N/((K+1)^{3M}N^(12/K)) and N sufficiently large (constants fixed). Hybrid TV is then o(1) since S^{-K/2}=N^-6 and k=O(N). By the adaptive canonical-column coupling of [operator theorem §1](../operator-even-p-and-known-spectrum-obstructions/README.md#1-exact-reduction-of-adaptive-queries-under-right-invariance), TV of ANY forward transcript of that budget is also o(1). For clarity the relevant coupling needs only right invariance: orthogonalize new physical query against earlier directions, and rotate the unused canonical directions measurably to align the next canonical basis vector with the new residual. Conditional on known canonical columns, their orthogonal stabilizer acts invariantly on the unknown columns, by disintegration (simultaneous dense-countable group then continuity), so every new answer equals the corresponding canonical column plus already known combinations and the transcript is a common law-independent kernel of q columns. The adaptive rule can use arbitrary measurable real computation and its independent private seed. Dependent queries need no new column. No such reduction is asserted for queries to the transpose.

Next verify separation of the true norms. The covariance has exact eigenvalues δ+λ_i for i≤k and δ for the remaining a_0−k. The normalized a-power trace is

    a_0^-1 tr Σ^a = (k/a_0) [k^-1 Σ_i (δ+λ_i)^a] + (1−k/a_0)δ^a.

By §1, E(δ+λ_i)^(2a) is uniformly bounded in K, so Chebyshev gives uniformly high-probability approximation of this average to its label mean to any fixed small absolute tolerance. The larger mean is bounded below by a fixed positive h_*, both means upper bounded, and they have a strict prescribed constant ratio (k/a_0≈1/2). We can make that ratio as large as needed via C_* and δ in §1; take bounds h_0^+,h_1^- such that h_1^- / h_0^+ is large after all fixed factors below. All constants depend only on p,ε; desired margin >0 fixed.

By the standard Gaussian singular-value concentration (or elementary Gaussian sphere net for sample covariance), taking a_0/b sufficiently small ensures, with probability ≥0.99 uniformly for fixed Σ,

    (1−τ) I <= b^-1 G G^T <= (1+τ) I

for any chosen fixed small τ>0. A net proof: for a fixed unit vector χ²_b/b concentrates with tail exp(−cτ² b), use a 1/4-net of size≤9^{a_0}, choose a_0/b small; symmetry and norm comparison extend to the unit sphere. Congruing by Σ^{1/2} gives Loewner bounds on actual XX^T/b in terms of Σ. Min–max comparison of each eigenvalue and monotonic positive power x^a show that b^(-p/2)||X||_p^p is within factors (1±τ)^a of tr Σ^a, even for quasi-p. This implication is valid without operator-monotonicity of x^a. Thus unconditional norm intervals for the actual matrix X under the two labels are separated with probability ≥0.98 for large N, after taking the power root. Also ||X||≤C sqrt(b(δ+B)) on the same Gaussian event. All failure probabilities are charged only AFTER the TV comparison. The covariance condition can be as large as a polylog but no exponential small singular value is used.

## 4. Full-rank square known-spectrum involution embedding and condition promises

Pad the a_0×b X with known zero rows to a square b×b matrix B_X. For a fixed sufficiently small t0>0 depending on p,ε and the label gap, form Z=B_X/(t0 sqrt b) and define

    A = [ I   Z ]
        [ 0  -I ].

If N odd append a known scalar +1. The positive and negative eigenvalue counts are literally known. A²=I exactly,
A=S diag(I,−I) S^-1 with S=[[I,−Z/2],[0,I]] (and known appended scalar), so

    ||A|| ≤ 1+||Z||,  κ_2(A)=||A||²,
    κ_2(S) ≤ (1+||Z||/2)².

On the high-probability Gaussian covariance event §3 these are ≤C_1 B=C_1(K+1)^M, uniformly K, since δ and t0 are fixed. Condition each prior on this event if a strict condition ceiling is required. The total variation of the resulting oracle transcripts changes by at most the sum of removed probabilities (can make this <0.02), even though the entire input promise is enforced; the unconditioned transcript TV already established is o(1). The event can equivalently be the condition bound, with no need for the side information to be computable.

The spectral norm of A minus its pure off-diagonal bank [[0,Z],[0,0]] (with extra zero if odd) is 1. For p>=1 triangle inequality bounds the difference of their Schatten-p norms by N^{1/p}. The pure bank has norm ||X||_p/(t0 sqrt b), whose label 1 is at least c a_0^{1/p}/t0 with fixed c>0. Since a_0 is a fixed fraction of N, choose t0 small enough that the perturbation bound shrinks the label interval margin by only a fixed small fraction. For 0<p<1, Weyl singular-value inequality and |s^p−t^p|≤|s−t|^p for nonnegative s,t give at most N change in the p-POWER sum instead; the pure-bank higher p-power grows as t0^-p a_0. The same choice of t0 then preserves the label gap after taking the p-th root. We thus get deterministic separated admissible estimate intervals (after (1±ε) enlargement) with probability ≥0.95 on the promised input laws. All constants depend only p,ε and not K or N.

Every A forward query on (x,y) is answered by (x+Z y,−y), one X forward query and known arithmetic, including arbitrary adaptive x,y and odd appended coordinate. Side information of the exact eigenvalues and multiplicity, known block structure, and all scaling parameters is common to both priors. Testing contradiction: any estimator guaranteeing success on every promised input yields binary classification success ≥2/3−0.05, while the indistinguishable prior transcripts have TV at most 0.02+o(1) and equiprobable label success ≤(1+TV)/2. This proves (T), taking N=r and known zero-padding to arbitrary m×n. Maximal rank holds via invertibility of the active square; its positive condition is unchanged under known padding. With K=floor(log r), N^(12/K)=O(1) and (T) is r/polylog. More generally given any divergent ceiling (𝒦(r)), let K(r) be the largest integer ≤floor(log r) with C_1(K+1)^M≤𝒦(r). For large r, K(r)→∞, hence r^(12/K(r))=r^{o(1)}, (K(r)+1)^{3M}=r^{o(1)}. This gives the claimed polynomial-order transition on known involutions. No dependence is claimed for a fixed K before input dimensions are large enough for the quantitative guard; our theorem is asymptotic in r with the stated uniform K range. Query expected worst-case budget has the same lower by constant-factor truncation/Markov, adjusting constant success gap.

## 5. Upper bounds and closest prior

For fixed p and ε all shapes admit O_ε(r) forward queries by a Gaussian subspace embedding of true row space, scaled to preserve every nonzero singular value within 1±O(ε); use n exact standard columns if cheaper. This works also for 0<p<1 since all singulars approximated individually, so the p-th power sum has the same relative factors. For fixed even integer p use the independent reviewed adaptive lower and credited Kong–Valiant cycle upper as in the [operator/even-p theorem](../operator-even-p-and-known-spectrum-obstructions/README.md); for p=∞ use its operator characterization. No unrefereed assumption is required for these polynomial-order bounds.

For fixed condition ceiling κ0 on maximal rank inputs, first estimate ||A||_F² within relative constant using O(1) forward Gaussian probes and let μ be that estimate divided by r. With high probability every nonzero squared singular value divided by μ lies in fixed known compact [c κ0^-2,C κ0²]. Indeed the nonzero squared singular value mean lies between the extremes, and their ratio ≤κ0². The supplied κ0 is an algorithm parameter. For x in this positive interval choose an ordinary REAL polynomial P(x) of fixed degree D>=1 that approximates x^(p/2) to sufficiently small relative error (uniform polynomial approximation on a compact interval, or constructive binomial expansion on a slightly larger rescaled interval). Coefficients and D depend only p,ε,κ0. The normalized target trace is Θ_(p,ε,κ0)(r), bounded away from zero in units r. The constant term of P contributes exactly r P_0 (the count r is known; zero singular values not included). For each j≥1 up to D estimate tr[(AA^T/μ)^j] to a sufficiently small fixed relative tolerance, using independent Gaussian forward samples, cycle moments of Kong–Valiant Theorem1. Conditional on the fixed matrix and successful initial estimate, its covariance dimension is rank r and each target moment is bounded by C_j r. Choose each fixed internal tolerance so sum of absolute coefficient-weighted errors ≤ε' times the lower bound on target. Thus even signed polynomial coefficients cause no difficulty; no cancellation margin is assumed beyond fixed constants. O_(p,ε,κ0)(max(1,r^(1−2/max(2,D)))) queries suffice with constant success, by fresh banks and union. Taking a positive p-th root and restoring μ^{1/2} yields the norm estimate. This proves exponent <1 for each fixed κ0, for every p fixed, not a uniformly optimized condition/accuracy rate. The same proof works given exact rank r of a rank-deficient matrix with bounded nonzero condition; the arbitrary unrestricted lower has known maximal rank.

More refined prior upper: Yang v3 Appendix F.4 actually uses only three ROW sketches GA, WA, YA for general finite non-even p (it reads the exact leading power statistic from the regularized row sketch rather than a right-sketch regression). Applying those square-problem row sketches to A^T needs only forward products on A; its Corollary1.3 consequently also supplies, conditional on that primary upper analysis, an O_p,ε(r/(log r)^{c_p}) one-sided upper on square matrices, c_p=p/8 for p<2 and 1/p² for p>2. This is credited, not an independent contribution, and is not needed for the unconditional lower or classification. For the sharper nuclear prior in §5 the separate right head sketch can be replaced by an independent row sketch on A^T with sufficient rows to preserve the selected low-rank head's singular values; this observation is not used as a new upper theorem here. We make no claim of determining the optimum logarithmic exponents.

## Exact verification scope

The standard-library rational checker exercises the determinant/inverse identity (3)–(4) on explicit rational unit directions and spike amplitudes, the exact truncated-tail binomial coefficient cancellation on moment-matched finite amplitude laws, finite rational sphere moments and threshold inequalities, and the orthogonal-coordinate covariance separation and full involution embedding on actual rational small matrices with exact block queries, determinant and inverse checks. These are exact finite algebra controls, not probability simulations or a verification of Gaussian tail inequalities by samples. The mathematical proof, all current primary attributions, and independent hostile audit are the result.
