# Actual binary round-to-nearest CG needs n log condition bits to guarantee n-step backward accuracy

26 December 2026. **A sharp actual-arithmetic construction, independent strengthening of the immutable two error-model papers.** For the conventional real Hestenes–Stiefel CG recurrence, x_0=0, binary p-bit round-to-nearest ties-to-even, every displayed scalar product rounded before addition (nonfused), standard sequential dot rows, unbounded exponent range, the following holds.

There are absolute C,c>0 such that for every n≥4 and EVERY integer precision p≥C n log_2(2n), there is an exactly representable real SPD **tridiagonal** A and one-coordinate right-hand side b, of condition κ satisfying

    log_2 κ = p/(n−1) + O(log n),

and an exactly specified positive dyadic tolerance ε comparable to 2^(-2p/(n−1)), on which all the first n iterates INCLUDING the nth fail even an exact true-residual normwise backward test. All computed divisors are positive. More precisely, define the actual dyadic δ below; κ lies between c/δ and C n²/δ, and ε=δ². Every actual iterate x_i, i=0..n, has

    ||b−A x_i|| / (||A||||x_i||+||b||) ≥ c δ/n^(3/2) > ε.           (T)

No adversarial rounding error, inexact oracle, extra arithmetic perturbation, stochastic arithmetic, or intermediate nonrepresentable value is substituted for true RN. All input values are p-bit dyadic. This gives a worst-case precision lower Ω(n log κ) even for polynomially conditioned systems and polynomially small ε, by taking p=Θ(n log n). Combined with corrected immutable [41fc2c5f…e024](../cg-precision-upper-and-error-models/README.md) §1 actual RN sufficient O(n log(2κ)+log(n/ε)), it closes the dimension/condition precision scale for standard n-update nonfused CG in this high-condition accuracy regime. It is not a lower for all ε or all near-one κ, arbitrary restart/reorthogonalization/preconditioner, fused variants, or arbitrary solver algorithms. In particular a sufficient precision threshold valid for ALL larger p must be of this order on these parameter families. No hardware throughput claim. The proof does not rely on the earlier arbitrary-error lower 729f9745…240f6.

**Primary prior gate rechecked Dec26:** Amsel et al. arXiv:2602.05394v3 Problem2.17 explicitly asks precision for n-step SPD CG. Sinha, *Finite-Precision Symmetric Krylov Methods*, arXiv:2609.08066v1 Thm4/Corollary2 eq(46), gives a sufficient O(n³ log(2+nκ/ε)) bound for actual scalar RN; Prop5/Corollary3 (nonfused) gives only Ω(log κ) actual two-dimensional condition obstruction and explicitly leaves the quantitative gap. Credit its stopping and scaling definitions. The preceding independent 41fc2c5f sharpened actual sufficiency to O(n log(2κ)+log(n/ε)) and 729f9745 showed the weaker pure normwise inexact-matvec necessary lower. Classical finite-precision ghost phenomena credited: Paige, Greenbaum1989, Chen arXiv:2608.21268, Musco–Musco–Sidford arXiv:1708.07788. Those one-way enlarged-spectrum models or approximation lower bounds do not themselves establish an ACTUAL RN adversarial input. Fresh direct current arXiv/GitHub/2025–26 search including OpenProblemsInNLA IE-20 (still partial) found no same-scope linear-dimension actual RN lower. Absence of hits not proof of absence. New mechanism is a provably nonzero, parity-corrected **actual reciprocal rounding seed**, protected by a special tridiagonal LDL recurrence; its high-coordinate growth is tuned to consume the final CG update while all other coordinates remain controlled. 

## 1. Literal format, exact stored input and exact first-step ghost seed

Unit roundoff u=2^-p, a=3/2. Define z=(a^(n−2) u)^(1/(n−1)). Let e=floor(log2 z), s=ceil(log2(32 n))+1. Choose δ to be the smallest number of the form j·2^(e−s), j integer, at least z. Then

    z≤δ≤z(1+1/(32n)),   h=a^(n−2)u/δ^(n−1)∈[31/32,1].             (1)

The last bound follows (1+x)^−m≥1−mx. The choice needs only rational comparisons with δ^(n−1): no exact transcendental computations. δ has O(log n) significant bits and log2(1/δ)=p/(n−1)−(n−2)log2(a)/(n−1)+O(1/n). For p≥C n log(2n) with a large enough absolute C, δ≤c/n² for any fixed sufficiently small absolute c specified in the subsequent uniform estimates. In particular u≤δ^(n−1)≤δ³. No constants hidden in this smallness depend on n.

Let L be unit lower bidiagonal with subdiagonal first entry −δ and all subsequent entries −1. Put D=diag(a,δ,…,δ), A=L D L^T. Thus A is the literal symmetric tridiagonal

    A_11=a,             A_12=A_21=−aδ,
    A_22=δ+aδ²,         A_(j+1,j)=A_(j,j+1)=−δ  for j≥2,
    A_jj=2δ for j≥3.

The formula gives SPD. ||L||≤2, ||L^-1||≤n since inverse lower-triangular entries have magnitude≤1; hence δ/n²≤λ_min, ||A||≤4a. Conversely ||A||≥a and λ_min≤2δ by the final coordinate Rayleigh quotient. This gives κ in [a/(2δ),4a n²/δ]. Each input coefficient is exactly p-bit representable: δ significand O(log n), aδ² double that plus two, and δ+aδ² on their sum's common dyadic grid has significand width ≤−e+2s+O(1)<p (n≥4 and sufficiently large C). No rounding of A itself, no perturbation of input condition. The actual storage includes extraordinarily small but ordinary dyadic numbers; p grows with n log condition as charged.

Set b=b0 e_1, b0=1−t u with t=3 for EVEN p and t=2 for ODD p. These values below 1 have spacing u and are exactly representable. Under actual nonfused HS recurrence r_0=p_0=b, q_0=fl(A p_0), ρ=fl(r_0^T r_0), θ=fl(p_0^T q_0), α=fl(ρ/θ). Only the high coordinate contributes to each dot; all zero products/additions are EXACT. Use standard nonfused update r_1=fl(r_0−fl(α q_0)).

For EVEN p direct rounding gives

    (q_0)_1=a−4u,  ρ=1−6u,  θ=a−8u,
    α=2/3−(2/3)u, fl(α(q_0)_1)=1−4u.

Indeed a(1−3u)=a−(9/2)u rounds to a−4u on spacing 2u; θ=(a−4u)(1−3u)=a−(17/2)u+12u² rounds to a−8u. ρ=(1−3u)² rounds below1 to 1−6u. Ratio equals 2/3−(2/3)u/(a−8u). Since p even, (2/3)/u has fractional part 2/3 (2^(p+1) mod3=2); subtracting approximately 4/9 rounds down to the claimed α. Finally α(q_0)_1=1−(11/3)u+(8/3)u² rounds to 1−4u. All strict midpoint margins hold for u≤2^-10.

For ODD p:

    (q_0)_1=a−4u,  ρ=1−4u,  θ=a−6u,
    α=2/3−u/3, fl(α(q_0)_1)=1−3u.

The first product a−3u is a midpoint; a/(2u)=3·2^(p−2) is even (p≥3), so ties-to-even selects a−4u. θ exact before rounding equals a−7u+8u², strictly above midpoint a−7u, so rounds to a−6u. The ratio (1−4u)/(a−6u)=2/3 IDENTICALLY. For p odd its grid fraction is 1/3, giving α, and α(q_0)_1=1−(19/6)u+(4/3)u² rounds to 1−3u. In both cases the actual r_1 high coordinate is

    r_(1,1)=u EXACTLY.                                             (2)

The sole other nonzero r_1 coordinate is r_(1,2)=δ+O(uδ), since A_21=−aδ, b0=1+O(u), α=1/a+O(u). Products use actual RN, not an arbitrary rounding choice. The squared residual numerator is δ²+O(uδ²)+u²; u²≤uδ² (since u≤δ³). Only two nonzero norm terms, so actual β_1=δ²+O(uδ²); division by the initial squared norm 1+O(u) preserves this. Therefore p_(1,1)=δ²+u+O(uδ²) and p_(1,2)=δ+O(uδ). The constants are absolute. This small, guaranteed nonzero high-coordinate seed is the source of the eventual rounding-induced duplicate correction.

## 2. Baseline low chain and kernel error bounds

Ignore the initial O(u) perturbation for conceptual comparison only. For unit b=e_1 and exact arithmetic, after initial α0=1/a the exact residual at step i≥1 is r_i^*=δ e_(i+1), the search direction p_i^*=δ² e_1+δ Σ_(j=2..i+1)e_j, for i=1,…,n−1. For i≤n−2,

    A p_i^* = δ²(e_(i+1)−e_(i+2)),   (p_i^*)^T A p_i^*=δ³.

For i=n−1 the q baseline is δ² e_n. These identities follow immediately from the tridiagonal entries; they are also the exact CG trajectory with coefficients α_i=1/δ, β=1 until the final zero residual. The actual b0 differs from 1 by O(u), already handled by the actual base above. We do not subtract a different rounded trajectory: these are literal algebraic comparison vectors.

Use the actual RN operation model with no underflow/overflow. For row i of A at most three nonzero terms; the standard error bound per entry of matvec is γ_5 Σ_j |A_ij p_j|, γ_k=ku/(1−ku)≤2ku for ku≤1/2. Sequential dot length n has error ≤γ_(2n) Σ_j |v_j w_j|, and separate product-plus-add/subtract AXPY error per coordinate ≤3u(|v_j|+|α||w_j|). A division has relative error at most u. These follow from multiplying roundoff factors, and zero product/additions introduce no error. We use absolute-constant big-O in all estimates below, independent of BOTH n and p. Constants L,Θ in the bootstrap are first fixed absolute constants; then choose c in δ≤c/n² sufficiently small to satisfy explicitly stated inequalities. With δ so small, p≥C n log(2n) is sufficient by (1).

Define amplification E_i=u(a/δ)^(i−1) and signed s_i=(−1)^(i−1) E_i for i≥1. From (1),

    E_(i+1)=(a/δ)E_i,
    E_(n−1)=hδ, E_i≤δ² for i≤n−2, E_i≤δ³ for i≤n−3.              (3)

This tuning avoids any hidden exponential-in-n coefficient in the following estimates. In particular n²u≤n²δ³≤δ for nδ≤1.

## 3. Uniform actual-rounding induction before the ghost correction

We prove for i=1,…,n−2 that the actual RN iterates satisfy, with fixed sufficiently large absolute constants L,Θ:

    |r_(i,1)−s_i|≤Θ i δ E_i,
    |p_(i,1)−δ²−s_i|≤Θ i δ E_i,
    ||r_i^low−(r_i^*)^low||_∞, ||p_i^low−(p_i^*)^low||_∞≤L δ E_i.    (4)

Here low ignores first coordinate. Base follows (2). Take δ small so θ_i=Θ iδ≤1/4, Lδ≤1/100, n L²δ²≤1 and n²δ≤1; all possible simultaneously with δ≤c/n². Throughout (4), high deviations ≤(5/4)E_i, and low states each ≤2δ, p_high≤3δ².

Let v=p_i−p_i^*. Low v max Lδ E_i, high ≤(5/4)E_i. The EXACT positive energy representation from LDL is

    v^T A v=a(v_1−δv_2)²
           +δ Σ_(j=2..n−1)(v_j−v_(j+1))² + δ v_n².

For Lδ²≤1/4, high term ≤4E_i² (with slack C if desired). Low contribution ≤4n L²δ³ E_i²≤E_i² after choosing δ small. Thus v^T A v≤C E_i², constant independent L under smallness. Cross term 2(Ap_i^*)^T v≤4Lδ³ E_i in magnitude. Consequently exact denominator differs from δ³ relatively by ≤4L E_i +C E_i²/δ³. Exact residual squared norm differs from δ² relatively by ≤2L E_i+C E_i²/δ² (use n L²δ²≤1). Since E_i≤δ², both tend small uniformly.

For actual matvec, inspection of tridiagonal coefficients and high/low bounds shows every row absolute product sum ≤Cδ². Hence qhat_i−A p_i has max≤C uδ², and ||qhat_i||_∞≤Cδ² (because baseline q and A v obey this bound including high E_i). Dot perturbation changes denominator by at most C n² u δ³ (matrix-vector contribution ≤C n uδ³; sequential dot bound based on p max≤2δ, q max≤Cδ²). Actual squared residual dot relative extra error ≤C n u. Since E_i²/δ³≤δ, n²u≤δ, and L E_i≤δ by Lδ≤1, actual denominator is between δ³/2 and 2δ³, positive. Division gives

    |α_i δ−1|≤C_1(L E_i + E_i²/δ³ + n²u)≤C_2 δ.                  (5)

C_1,C_2 absolute under the smallness conditions. No 1/ε amplification in these estimates.

High q coordinate: baseline p^* gives zero there, and qhat_(i,1)=a(p_(i,1)−δ p_(i,2))+matvec rounding. Thus

    |qhat_(i,1)−a s_i|≤a E_i(θ_i+C Lδ²),

using u≤E_i. In the actual residual high update α q is O(E_(i+1)), so local rounding error ≤C u E_(i+1). The old residual high contributes at most (1+θ_i) δ/a relative to E_(i+1). Since s_(i+1)=−a s_i/δ, (5) now yields

    |r_(i+1,1)−s_(i+1)|/E_(i+1) ≤ θ_i+C_3 δ                     (6)

with absolute C_3 (Lδ≤1). This sign/amplitude tracking ensures later rounding cannot cancel the seed.

For the low residual update, A v on low rows has max ≤aδ|v_1|+Cδ ||v_low||∞≤C δ E_i, again absolute under Lδ≤1. Relative coefficient error times the baseline q contributes ≤C_1[Lδ E_i+E_i²/δ²+n²δ u]≤C E_i by E_i≤δ², Lδ≤1, n²δ≤1. The old low residual error ≤Lδ E_i, propagated q perturbation α·Cδ E_i≤C E_i, and all matvec/AXPY rounding ≤C uδ≤C E_i. Thus for an ABSOLUTE C_r (not depending on L after the above smallness choices),

    ||r_(i+1)^low−(r_(i+1)^*)^low||∞≤C_r E_i.                   (7)

These conclusions hold all the way through i=n−2.

For i≤n−3, we also need the next direction. From (6),(7) the new norm numerator relative to δ² differs by at most

    2C_r E_i/δ + n C_r² E_i²/δ² + C E_i²/δ^4.

The last term comes from high r_(i+1)=O(E_(i+1))=O(E_i/δ). Since E_i≤δ³, it is ≤C E_i/δ. The middle term is ≤E_i/δ by requiring n C_r² δ²≤1. The CURRENT norm rel error from the preceding estimate is also O(E_i/δ) because Lδ≤1. Dot rounding adds O(nu)≤O(E_i/δ) by nδ≤1. Both denominators bounded away from zero relative to δ²; hence actual division gives

    |β_(i+1)−1|≤C_β E_i/δ,    0<β_(i+1)≤2.                    (8)

Here C_β absolute; n C_r² δ²≤1 is another permissible uniform smallness condition. The low direction update, baseline p_(i+1)^*=r_(i+1)^*+p_i^*, gives max error ≤C_r E_i+2Lδ E_i+C_β E_i+C uδ≤(C_r+C_β+C) E_i. Choose L once so L a≥C_r+C_β+C and L a≥C_r. There is NO circular constant choice: C_r,C_β above were absolute under conditions Lδ≤1, nL²δ²≤1, n²δ≤1, and n C_r²δ²≤1, so after selecting their universal bounds choose L and then δ accordingly. Since δ E_(i+1)=a E_i, both low bounds in (4) propagate.

For high direction, subtract δ²+s_(i+1) from actual r_(i+1,1)+β p_(i,1)+roundoff. (6) contributes (θ_i+C3δ)E_(i+1); the β old high error term β(p_(i,1)−δ²)≤3E_i=O(δ E_(i+1)); the (β−1)δ² term≤C_β δ E_i=O(δ² E_(i+1)); local RN error ≤C u (E_(i+1)+δ²) also O(δ E_(i+1)) because E_(i+1)≥a u/δ. Thus high direction error ratio ≤θ_i+C_4 δ with absolute C4. Choose Θ≥max(C3,C4,initial constant)+1 and finally choose δ≤c/n² so θ_i≤1/4 throughout. This establishes (4) by induction, with uniform constants and positivity of all processed divisors. No lower bound on arbitrary roundoff sign after the initial seed: the proof uses actual first RN and only universal error bounds for later actual RN.

## 4. Penultimate step produces a high residual; last update cannot solve the last low coordinate

At i=n−2, (6),(7) give

    r_(n−1,1)=(−1)^(n−2) hδ + error≤(Θ(n−2)δ+C3δ) hδ in magnitude,
    ||r_(n−1)^low−δ e_n||∞≤C_r δ².

Here h≥31/32 from (1), so high magnitude≥(3/4)hδ. (5) held at this step. Both old and new computed squared norms are positive, comparable to δ² with absolute factors: low error squares cost n C_r²δ⁴≤Cδ², high norm≤2δ, and low last coordinate near δ. Therefore the actual β_(n−1) is bounded between positive absolute constants (in particular ≤C_5). No need for (8) at this penultimate critical update.

By the actual direction update, old high p_(n−2,1)≤3δ², so |p_(n−1,1)|≥hδ/2 and ≤Cδ, choosing δ smaller by absolute constants. Low p max≤Cδ using bounded β. For FINAL i=n−1, the exact energy identity

    p^T A p=a(p_1−δ p_2)² + δ Σ_(j=2..n−1)(p_j−p_(j+1))²+δ p_n²

gives ≥c_6 δ², since high magnitude≥hδ/2 and |δ p_2|≤Cδ², h≥31/32. The computed matvec high error is at most C uδ, low error at most C uδ²; actual dot absolute perturbation ≤C n² uδ², much smaller than c_6δ². Thus final denominator remains positive, numerator ≤Cδ², and actual α_(n−1)≤C_7, now an ABSOLUTE O(1) value, NOT of size 1/δ. Every low row of qhat has magnitude ≤Cδ² (row2 coupling to high p≤Cδ² and all other entries ≤Cδ). The final low residual component at coordinate n therefore changes by at most Cδ² under the actual rounded update. Taking δ smaller by a fixed constant if needed,

    r_(n,n)≥δ/2.

All earlier residuals at i≥1 also have a low coordinate ≥δ/2, by (4),(7); signs and baseline last unit preserved. The original high eigen-direction was consumed initially and returns in the last step; the exact last low-chain solution was not obtained. This conclusion holds for every specified p, not just for isolated arithmetic precisions with lucky rounding.

## 5. True residual rather than recursive residual; no successful iterate

We must not mistake the recursively updated residual for the true one. All x updates: initial α0 bounded and p0 supported e1; i=1..n−2 have |α_i|≤2/δ, p entries≤2δ; final α bounded, p entries≤Cδ. Actual rounded updates imply ||x_i||∞≤C n (by (1+u)^n≤2). All x-update defects f^x_i=x_(i+1)−(x_i+α_i p_i) have max≤C n u; all residual update defects f^r_i=r_(i+1)−(r_i−α_i qhat_i) have max≤C u (initial operands bounded, all later residual/αq values bounded). Matvec defect e^q_i=qhat_i−A p_i is zero or O(u) at initial step (actual row products, alpha bounded), O(uδ²) during precritical loop with |α|≤2/δ, and O(uδ) at final step (alpha absolute). Hence ||α_i e^q_i||∞≤C u throughout. Matrix row-sum norm ≤4, so the exact residual gap identity

    b−A x_i−r_i=Σ_(j<i)(α_j e^q_j−A f^x_j−f^r_j)

has max≤C n² u. Since n≥4 and u≤δ³, choosing δ≤c/n² makes this <δ/4. It follows that every true residual i=1..n has a coordinate of magnitude at least δ/4. At i=0 true residual=b and combined backward error=1. Since ||A||≤4a, ||x_i||≤C n^(3/2), ||b||≤1, we get (T) for every i. In particular ε=δ² is strictly smaller by δ≤c/n². This argument permits an EXACT recomputed stopping test; any sound numerical stopping test cannot accept a failing iterate. We did not rely on recursive residual stagnation or underflow.

## 6. Sharp precision regime and comparison

For each n≥4 and every p≥C n log(2n), constructed δ has log2(1/δ)=p/(n−1)−O(1). Since κ is between c/δ and C n²/δ, and p/n≥C log n, we have p=Θ(n logκ), log(1/ε)=Θ(logκ), and failure at that ACTUAL input/working mantissa. For instance p chosen Θ(n log n) gives polynomial κ and polynomial ε^-1. More generally, for a class bound K≥a sufficiently large fixed power of n, all p in the nonempty interval [C0 n log n,(n−1)(log2 K−2log2 n−C1)] have such a failing example with κ≤K and target ε at least c K^-2. Thus for fixed required tolerance c K^-2 (or smaller), an n-update sufficient precision threshold cannot be o(n log K) in that regime. The prior theorem 41fc2c5f actual upper is O(n log(2K)+log(n/ε_target)), matching for target tolerance comparable to c K^-2 (more generally when log(1/epsilon_target)=O(n log K)). This is a sharp genuine RN dimension/condition lower (as distinct from the earlier mathematical error-model lower), not a claim that every p less than threshold fails uniformly at all accuracies. A sufficient threshold is one valid for all p above it. For near-one condition, very weak tolerance, or different recurrence/restart, other rates may hold.

The construction uses a special nonfused reciprocal/AXPY seed; no claim that fused variants specified differently have the same seed. No generic ill-conditioning-only explanation: for polynomial condition, p grows linearly with n despite logarithmic data condition and logarithmic target accuracy, because a single exact RN cancellation error grows geometrically during the small-chain steps and takes the final update.

## Exact controls

Verifier uses ordinary Fraction to implement exact binary p-significand ties-to-even (no underflow or overflow), actual stored input δ construction by integer rational root inequality, actual nonfused sequential row/dot/AXPY/quotient order, parity seed identities, all updates and true residual norms. It exercises polynomial-size examples of multiple n and p (even and odd), including exact comparison of high amplification and final low coordinate; the proof supplies all uniform constants, not sample extrapolation. This is a deterministic arithmetic counterexample family, not a practical timing benchmark, no hidden adversarial errors. Exact cold replay accompanies the proof.

