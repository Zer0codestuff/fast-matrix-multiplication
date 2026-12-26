# Sharp linear-in-dimension precision frontier for an n-update conjugate gradient guarantee

26 December 2026. **Independent substantial numerical linear algebra theorem, with a precise model boundary.** Let A be real SPD, x_0=0, b≠0, κ=||A||||A^-1||, and target normwise backward error ε (matrix-only error suffices for upper). For conventional Hestenes–Stiefel CG with a separately recomputed true-residual stopping test, exact stored input and no overflow or underflow, actual binary round-to-nearest precision

    p = O(n log(2κ) + log(n/ε))

suffices to accept by n updates. Standard nonfused dot/matvec/AXPY evaluation is included; arbitrary local scalar relative rounding errors of the same size also suffice. This improves the n³ log(nκ/ε) sufficient bound in the September 2026 primary result below, and separates the logarithmic accuracy dependence from the n-loss.

**Matching error-model obstruction:** For every sufficiently large n and dyadic δ=2^-B with B≥C log n, there are real SPD systems with κ comparable to 1/δ, and ε between fixed polynomial factors of δ²/n^4, on which a conventional finite-degree n-update CG recurrence can fail at EVERY iterate under admissible normwise local perturbations of size

    u_* = poly(n,1/δ) sqrt(Δ),   Δ comparable to δ^(n−1) [(n−1)!]^2.

Consequently any universal n-update guarantee based only on the usual per-operation scalar relative-error axioms needs Ω(n log κ) bits in this regime, even for real dense SPD inputs rounded to the working mantissa. We also provide an even simpler Hermitian **pure inexact matvec** obstruction, with no error in other operations and u=Δ: the complex vector's two real components realize two near-coincident high spectral nodes without violating the physical n-dimensional oracle error rule. The real obstruction is NOT a claimed necessary precision theorem for the unique deterministic binary round-to-nearest trajectory. The scalar-relative axioms permit errors even when the exact result would be representable, and do not require each ideal adversarial intermediate to be a p-bit number. A literal p-bit stored-vector variant for a normwise block error model is included. This distinction is essential. No claim about restarting, reorthogonalized methods, exact input perturbation as a prescribed solver, arbitrary algorithms, or hardware timing.

**Primary prior gate (Dec26):** Amsel et al. arXiv:2602.05394v3, Problem2.17, explicitly asks precision for n-step SPD CG. Sinha, *Finite-Precision Symmetric Krylov Methods*, arXiv:2609.08066v1, Thm4, Corollary2 eq(46), gives a sufficient O(n³ log(2+nκ/ε)) bound for the actual nonfused recurrence with residual test; Proposition5/Corollary3 gives only Ω(log κ) worst-case mantissa obstruction in actual RN, and explicitly notes the quantitative gap. We credit its early stopping/scaling framework. Chen arXiv:2608.21268, Paige/Greenbaum 1989, Musco–Musco–Sidford arXiv:1708.07788 and later Chen–Greenbaum–Musco–Musco discuss enlarged spectral models and clustered-interval polynomial lower bounds; these are not by themselves realized adversarial recurrences. The new key is a **constructive reverse folding of an augmented exact CG trajectory to a smaller real physical dimension**, with rank-two high-component wedge identity controlling all local errors. Recent arXiv/GitHub/2025–26 searches including Šimonová–Tichý arXiv:2507.16484 and workshop OpenProblemsInNLA found no such joint linear precision upper and matching relative-error-model lower. Negative searches not proof of absence. Scope is ordinary benign numerical linear algebra.

## 1. Actual n-update sufficient precision, no repeated ε loss

Scale A,b exactly by powers of two so M=||A||, ||b|| in [1/2,1], with inverse scaling of output. As in Sinha, we allow these certified bounds; no hidden exact eigenvalue computation. Let κ≥1 be a known upper bound on condition, so μ=λ_min≥1/(2κ). Use ε0=power of two in (ε/2,ε], ε≤1/2. Exact CG uses states x_i,r_i,p_i and coefficients α_i=R_i²/(p_i^T A p_i), β_i=R_{i+1}²/R_i², where R_i=||r_i||. Let j≤n be the first exact iterate with R_j≤ε0/32. Before j, R_i>ε0/32. Exact energy decrease and conjugacy give

    R_i≤sqrt(κ),  R_i≤||p_i||≤sqrt(κ)R_i,
    ||x_i||≤4κ,  (2κ)^-1≤α_i≤2κ,  0≤β_i≤κ.       (1)

For direction upper: p_i^T A p_i=p_i^T A r_i, by conjugacy with p_{i−1}; Cauchy in energy gives ||p_i||_A≤||r_i||_A. Lower follows r_i perpendicular previous p's. The β bound uses ||r_{i+1}||²≤M||e_{i+1}||_A²≤M||e_i||_A²≤κ||r_i||². All estimates before first accurate iterate; final β after possible zero exact residual is harmless, not used as a divisor.

For binary unit roundoff u, assume no overflow/underflow and 2nu≤1/4. Standard sequential nonfused dot product error is ≤γ_(2n)||v||||w||, γ_t=tu/(1−tu). Matvec row bounds give ≤γ_(2n)|| |A| |v| ||≤γ_(2n)sqrt(n)M||v||; AXPY error ≤γ_2(||v||+|a|||w||); single division has relative u. These follow directly from the product of (1+e) factors in each accumulation, not per-scalar exponential Lipschitz propagation. Write ζ=64 n² u, which bounds every such local relative kernel parameter (even when cancellation makes the actual result smaller). Recompute all inner products conventionally; reuse of a stored squared norm is also fine.

Let D_i=max(||rhat_i−r_i||,||phat_i−p_i||), X_i=||xhat_i−x_i||. Suppose e=D_i/R_i+ζ≤c(2κ)^−8, X_i≤1. At i<j, phat has norm ≤(sqrtκ+1)R_i. Computed q differs from A p_i by ≤Cκ R_i e. Squared norm numerator error ≤C R_i² e; denominator difference ≤Cκ R_i² e because both exact p,q have norms ≤sqrtκ R_i. Exact denominator ≥R_i²/(2κ), so stays positive, with relative error ≤Cκ² e. Division gives |αhat−α|≤Cκ³ e and αhat≤4κ. Residual update then satisfies

    ||rhat_(i+1)−r_(i+1)||≤Cκ^4 R_i e.               (2)

Choose c sufficiently small so this ≤R_i. Hence ||rhat_(i+1)||≤(sqrtκ+1)R_i, and the next squared norm numerator error is ≤Cκ^5 R_i² e. In β the old norm denominator remains ≥R_i²/2, exact β≤κ; so |βhat−β|≤Cκ^5 e. Direction update gives D_(i+1)≤Cκ^6 R_i e. No division by the possibly TINY new R_(i+1); all these comparisons scale by the OLD R_i. The iterate update satisfies

    X_(i+1)≤(1+ζ)X_i+Cκ^6(D_i+ζ R_i)+Cκζ.

Thus for E_i=max(D_i,X_i), K0=(C0(2κ))^12, sufficiently large absolute C0,

    E_(i+1)≤K0(E_i+ζ)                                 (3)

under the bootstrap, using R_i≤sqrtκ. Initial E_0=0. Taking ζ≤ε0/(10^5 K0^(n+2)) yields E_i≤2ζ K0^(i+1)≤ε0/(1000 K0) for i≤j, and because R_i≥ε0/32 before j, the bootstrap holds strictly. Unlike a scalar straight-line perturbation count, the amplification base in (3) depends ONLY on condition, not 1/ε or n; there are n iterations. Computing a residual/direction after exact termination is not needed (one never divides by next residual norm).

Use actual independent residual test after every stored iterate. Compute u_i=fl(b−fl(A xhat_i)) and its rounded Euclidean norm (dot then sqrt), without modifying the CG state. Kernel bounds imply norm error ≤Cκ ζ (since ||xhat_i||≤4κ+1), <ε0/128. Accept if reported norm ≤ε0/8; thus true residual ≤ε0/4, and M||xhat||≥||b||−||r_true||≥1/4, giving ||r_true||/(M||xhat||)≤ε0. At exact target j, true residual of xhat_j ≤ε0/32+E_j, so the test accepts by j. The separately evaluated true-residual test neither feeds back nor refreshes the recurrence. If it is checked before computing an unnecessary next division, all processed divisors are positive. Exact tests could also be used. Choosing

    u ≤ ε0/[64n²·10^5·K0^(n+2)]

proves p=O(n log(2κ)+log(n/ε)). All intermediates bounded polynomially in κ and 1/ε after scaling; for full relative error formulation we explicitly assume unbounded exponent range, or no underflow/overflow in actual run. We do not infer a uniform finite exponent range from mantissa length alone.

## 2. A concrete augmented spectral obstruction

Set m=n−1, δ=2^-B≤n^-C for sufficiently large absolute C and n. Let small nodes λ_i=δ i² for 1≤i≤m, high nodes 1 and 1+Δ, where

    P=δ^m (m!)²,     Δ=2^ceil(log2 P) in [P,2P].

Thus all nodes exact dyadic, distinct, λ_i≤δ m²≤1/16, Σλ_i≤1/16, and Δ extremely small. Δ is determined by ordinary integer factorial and its leading bit; no exponential-size denominator in B*m beyond the explicitly charged O(nB) bits. Let Λ=diag(λ_1,...,λ_m,1,1+Δ), an (n+1)-dimensional positive diagonal. Initial b' has low entries 1 and high entries 3,4 (R_0=sqrt(m+25)); x_0=0. Use exact CG on Λ through n updates.

For any real polynomial q of degree≤n, q(0)=1, Lagrange interpolation gives 1=Σ_l L_l(0) q(λ_l) across these n+1 nodes. For the m small quadratic nodes alone, direct factorial cancellation gives

    |L_i^small(0)| = 2(m!)²/[(m−i)!(m+i)!] ≤2.

Including the two high nodes multiplies each small coefficient by 1·(1+Δ)/[(1−λ_i)(1+Δ−λ_i)]≤4. At either large node, absolute coefficient ≤(1+Δ) P/[Δ ∏_j (1−λ_j)]≤4, since Σλ_j≤1/16 implies product≥15/16. Thus Σ|L_l(0)|≤8m+8≤16n. Every such q has max |q(λ_l)|≥1/(16n), and since every b' entry≥1, ||q(Λ)b'||≥1/(16n).

Consequently EVERY exact CG residual r'_i, 0≤i≤n, satisfies

    1/(16n)≤R_i=||r'_i||≤C sqrt(n/δ),
    R_i≤||p'_i||≤sqrt(2/δ)R_i,
    α_i≤1/δ, β_i≤2/δ.                              (4)

No early breakdown. These bounds are not asymptotic interpolation heuristics: factorial identity and interpolation apply to every degree≤n. Because ordinary CG residual is such a polynomial, all iterates through n are included. The inverse input condition is controlled by min δ and max 1+Δ.

Complex pure inexact oracle example: physical n-by-n A0=diag(λ_1,...,λ_m,1), b=(1,...,1,3+4i). Matvec replies replace high component z by Re z+i(1+Δ)Im z. This differs from A0 v by ≤Δ||v||, real-linearly acts exactly like Λ, preserves all squared norms and the REAL PART of every CG coefficient inner product. The complex CG variant here explicitly takes denominator Re(p* q), as is standard for a Hermitian CG implementation that enforces real coefficients. The imaginary part of p* q under this inexact oracle can equal Δ Re(z) Im(z), and need not be zero. With this specified convention (not a complex-valued denominator), exact complex CG with these replies is exactly augmented real CG. Its residual computed under the true A0 differs in norm by ≤Δ||x_i|| from augmented residual. Its iterate norm ≤2||b'||/δ by exact energy decrease, so for sufficiently large n, all true residuals≥1/(32n). Normwise backward error including ||b|| is ≥c δ/n^(3/2), in particular exceeds δ²/(10^6n^4). Input diagonal and b actual dyadic, errors only matvec, not a complex-linear fixed perturbation. All physical queries within standard normwise oracle budget u=Δ.

## 3. Real reverse folding: a rank-two direction-area identity

To obtain a real n-dimensional obstruction, let A0=diag(λ_1,...,λ_m,1) and physical b0=(1,...,1,5), exactly rational. Split exact augmented r'_i,p'_i into a common m-dimensional low bank and high two-vectors r^H_i,p^H_i. Define signed determinant d_i=r^H_i ∧ p^H_i, d_0=0, and H=diag(1,1+Δ). The exact two-vector recurrence is r^H_(i+1)=r^H_i−α_i H p^H_i, p^H_(i+1)=r^H_(i+1)+β_i p^H_i. Hence

    d_(i+1) = β_i[d_i−α_i (H p^H_i ∧ p^H_i)].
    |H p^H_i ∧ p^H_i|≤Δ||p^H_i||²/2,
    α_i ||p^H_i||²/R_i²≤1,

the last because full p'^T Λ p'≥||p^H||². Using exact β_i=R_(i+1)²/R_i² gives by induction

    |d_i|≤ i Δ R_i²/2.                              (5)

This telescopes even if residual norms are not monotone. Let e_i unit leading left singular direction of the 2-by-2 matrix [r^H_i,p^H_i], with sign chosen below. Then its perpendicular residual Frobenius norm is its smaller singular value ≤sqrt(|d_i|) (product of singular values=|det|). Hence both omitted coordinates are at most sqrt(nΔ) R_i. Let P_i be physical projection keeping the m low coordinates, retaining high e_i^T. e_0=(3,4)/5 makes P_0 b'=b0 exactly.

We need ensure consecutive HIGH coordinate reorientations make only small changes. For M=[r^H_(i+1),p^H_(i+1)], previous line e_i has perpendicular Frobenius residual ≤C δ^-2 sqrt(nΔ)R_i: substitute next r,p recurrence, use Λ high =I+Δ diag(0,1), bounds α,β,||p'|| from (4). New line e_(i+1) has residual ≤sqrt(nΔ)R_(i+1)≤sqrt(2nΔ/δ)R_i. Elementary alignment lemma: if two unit lines e,f in R² have perpendicular residual norms on the same M at most t, some sign of f gives ||(e−f)^T M||≤8t. Proof: if ||M||≤2t trivial; else use leading singular unit vector v; ||(I−ee^T)v||≤t/||M||, similarly f. Orient both toward v, then ||e−f||≤4t/||M|| and Frobenius conversion costs ≤sqrt2. Choose sign of new e consistent with old e; future (5) unaffected. Thus

    ||(P_(i+1)−P_i)[r'_(i+1),p'_(i+1)]||
        ≤ C δ^-2 sqrt(nΔ) R_i.                    (6)

Both (5),(6) involve only exact augmented strong-convex spectral bounds and an elementary line comparison, no assumption of global near-orthogonal physical basis. This is the mechanism allowing TWO nearby high spectral nodes to inhabit ONE real physical coordinate.

## 4. Real perturbed CG recurrence with exact α,β and large true residual

Define actual ideal physical states

    rbar_i=s_i P_i r'_i,   s_i=R_i/||P_i r'_i||,
    pbar_i=P_i p'_i.

By (5), 1≤s_i≤1+2nΔ and ||pbar_i||≥R_i/2. rbar norm equals EXACT augmented residual norm. At initial i=0, rbar=pbar=b0. Define q0_i=P_i Λ p'_i. It differs from A0 pbar by ≤Δ||p'_i||. The true augmented denominator θ_i=p'^T Λ p' differs from pbar^T q0 by only the omitted high product (perp p_H)*(perp H p_H), of magnitude ≤C nΔ δ^-1 R_i² by (5),(4). Set

    c_i=(θ_i−pbar_i^T q0_i)/||pbar_i||²,
    qbar_i=q0_i+c_i pbar_i.

Then physical α=||rbar_i||²/(pbar_i^T qbar_i) exactly equals augmented α, and physical β from next rbar norms exactly equals augmented β. All denominators strictly positive. There is no perturbation in the ideal scalar arithmetic. Matvec defect obeys ||qbar_i−A0 pbar_i||≤C nδ^-1 Δ ||pbar_i|| (increase constants). 

The residual update defect f_i=rbar_(i+1)−(rbar_i−α_i qbar_i) is exactly the sum of reorientation (P_(i+1)−P_i)r'_(i+1), two scale corrections (s_(i+1)−1)P_(i+1)r'_(i+1)−(s_i−1)P_i r'_i, and α_i c_i pbar_i. Thus ||f_i||≤C δ^-3 sqrt(nΔ) R_i. Direction defect g_i=pbar_(i+1)−(rbar_(i+1)+β_i pbar_i) equals −(s_(i+1)−1)P_(i+1)r'_(i+1)+(P_(i+1)−P_i)(p'_(i+1)−r'_(i+1)); (6) bounds it by C δ^-3 sqrt(nΔ)R_i. Because 1/(16n)≤R_(i+1), R_i≤C sqrt(n/δ), both defects satisfy the usual normwise AXPY relative bounds, even allowing a poly(n,δ^-1) factor from R_i/R_(i+1). Define u0=C1 n^5 δ^-6 sqrt(Δ) with sufficiently large absolute C1; this is a conservative public bound on all three kernel errors relative to their operand norms, through n updates (e.g. residual relative denominator ||rbar_i||+|α| ||qbar||≥R_i; direction denominator ≥R_(i+1)). No unbounded hidden conditioning.

Take physical xbar_0=0 and xbar_(i+1)=xbar_i+α_i pbar_i exactly. Then true residual gap obeys

    b0−A0 xbar_i−rbar_i = Σ_(j<i)[α_j(qbar_j−A0 pbar_j)−f_j].

All norm bounds (4) yield ||gap||≤C n^3 δ^-5 sqrt(Δ), much less than 1/(32n) for n sufficiently large and B≥C log n because Δ≤2(δn²)^(n−1). Therefore all physical true residuals ≥1/(32n). Iterates have ||xbar_i||≤Σ α||pbar||≤C n^(3/2) δ^-2. Normwise backward error including b0 denominator is at least c δ²/n^(5/2); choose ε=power of two ≤δ²/(10^6 n^4) and within factor two. No iterate (including zero) satisfies target. This builds a legitimate real n-dimensional perturbed conventional CG trajectory, rather than merely invoking a one-way spectral embedding theorem.

The exponent: -log2 Δ≥(n−1)(B−2log2 n)−1; hence -log2 u0≥(n−1)(B−2log2 n)/2−6B−5log2 n−O(1)=Ω(nB) when n large, B≥C log n. The target log1/ε=2B+O(log n). Since every model with larger relative error tolerance contains our trajectory, it needs Ω(n log κ) precision to guarantee n-update success uniformly in this regime. This matches the upper dependence in §1 for the stated model; for general ε the upper has the usual separate accuracy logarithm. We do not assert joint lower on all intermediate κ,ε.

## 5. Componentwise scalar relative-error lower with stored input; literal block precision variant

To strengthen the real normwise lower to standard scalar relative-error axioms, avoid relying on tiny high-coordinate updates in a sparse matrix. Rotate all physical trajectories by ONE orthogonal O fixing b0. Choose O from the stabilizer of a=b0/||b0||, with Haar action on a^perp. For n large, every coordinate |a_j| is between c/sqrt(n) and C/sqrt(n), bounded away from 1. For fixed nonzero v, normalized O v coordinate j has law c0 a_j+s sqrt(1−a_j²)Z, where s²+c0²=1 and Z is the standard sphere-coordinate in a^perp, density ≤C sqrt(n). If s≤c/sqrt(n), the deterministic parallel term dominates and magnitude≥c'/sqrt(n); otherwise density ≤C n. Thus with probability at least 1−C n t, each coordinate magnitude≥t||v||. Apply union bound to O(n) nonzero vectors {pbar_i,A0 pbar_i,qbar_i} and all n coordinates; t=c n^-4 suffices. There exists O fixing b0 with these bounds. This is an existence argument, no computational Haar primitive needed for lower.

Let A=O A0 O^T, all iterates and defects rotated accordingly. Choose a binary precision p with u=2^-p≥C2 n^12 δ^-10 sqrt(Δ) comparable to this right side (take a dyadic rounded up; polynomial prefactors can be enlarged). Round each A entry to nearest p-bit significand with unbounded exponents, symmetrically, giving stored real SPD Ahat with ||Ahat−A||≤C n u, condition comparable to 1/δ; b0 is already exactly representable. True residual change on every iterate ≤C n u ||xbar||, negligible by Δ guard. For a nonzero rounded entry, |A_jk/Ahat_jk−1|≤u: with binary significand precision p, adjacent spacing around a rounded mantissa at least 1 and <2 is at most 2u, and midpoint relative to the stored value is at most u (also binade endpoints). Zero entries exact under unbounded exponent. Thus in the per-operation textbook model fl(z)=z(1+e), |e|≤u, adversarial errors permit each row multiplication Ahat_jk p_k to return precisely A_jk p_k, separately. Accumulate row exactly except FINAL addition, whose exact sum is (A p)_j; it is ≥t||A p|| in magnitude by the chosen O. Perturb that addition relatively to produce desired rotated qbar_j. Needed relative size ≤||qbar−A p||/(t||A p||)≤poly(n,δ^-1)Δ, below u by our conservative choice. Scalar dot products and divisions exact; they give the augmented α,β. In residual AXPY, perturb the multiplication α q_j by desired residual defect (with appropriate sign), then subtract exactly; qbar entries are ≥t||qbar||. Since α≥cδ and ||qbar||≥cδ||pbar||, the necessary relative perturbation ≤poly(n,δ^-1) sqrt(Δ)<u. Direction AXPY similarly perturb β p_j then add exactly; β≥(16n)^−2/R_i²≥cδ/n³ by (4), and p_j≥t||p||, so same public bound u. All other operations exact, including x update. This realizes the complete real lower with **each individual scalar operation satisfying the conventional relative-error bound**, on a p-bit actually stored SPD input. No claim these chosen exact/perturbed intermediate outputs coincide with the unique RN operation; indeed this axiomatic model permits exact irrational output or perturbation of an exactly representable result. Hence the lower rules out improving worst-case precision via the scalar relative-error axioms alone, not a theorem about actual deterministic RN necessity.

There is also a literal finite-word version for the usual normwise block-relative model (not scalar faithful RN). Take the ideal physical trajectory of §4, store every vector component at nearest p-bit mantissa, likewise Ahat,b, and at each index store desired squared residual norm and denominator rounded to p bits. Their differences from true dot products of stored r,p,q are ≤C n u times product of operand norms, by triangle and the exact ideal coefficients. Use ACTUAL RN divisions for α,β of these stored scalars, giving relative O(u) to ideal α,β. Prescribe next stored r,p,x,q as the corresponding rounded ideal vector states. Since vector target and operands differ from their ideals by relative u componentwise, and ideal kernel defects are ≤u0≪u, triangle gives every matvec error ≤C n u ||Ahat||||p|| and every AXPY error ≤C n u times sum of operand norms (chosen stored vectors, actual stored coefficients). All outputs PRECISELY p-bit vectors/scalars; the four operations are allowed in the specified normwise block model, not claims about unperturbed correct rounding of their exact mathematical result. Initial b0,x0 stored exactly. Rounding each xbar changes true residual by ≤C n u||xbar||, still much smaller than 1/(32n), also on rounded Ahat. Therefore this literal finite-word block model also has the same Ω(nB) mantissa lower, polynomial factors in n and δ do not change it. Upper §1 remains actual scalar RN.

## 6. Exact controls, limitations

Companion verifier uses rational Lagrange factorial identity and lower norm bound, actual exact augmented CG for multiple dyadic δ regimes, exact determinant wedge telescoping, rank-one physical projection selected by a rational column of larger norm (instead of exact leading singular vector) and consistent sign, exact rational high 2-vector line formula with squared norm comparisons, plus finite p-bit block recurrence replay and actual scalar RN upper examples. Mathematical line bound allows either optimal singular line or rational normalized dominant-column line with a constant relaxation; the proof above uses optimal line for clarity, and controls need not round an irrational singular vector exactly. We do not extrapolate empirical fixture failure to all actual round-to-nearest implementations. Exact fixtures accompany the proof; finite arithmetic checks do not replace the mathematical argument. This is a sharp precision frontier under specified error axioms and a materially improved actual RN sufficient precision. The companion [actual RN lower](../cg-actual-rne-lower/README.md) and [FMA/order robustness](../cg-fma-order-robustness/README.md) now give an actual deterministic RN lower in a matching condition/accuracy regime. Other restarted algorithms are not covered.

