# The subcritical RNE phase diagram: every even basin and the exceptional ternary law

For the unwrapped **flat-binade** critical Gaussian entrance process (3af968fa…, e2af83a9…, with the same parity mixture), let P(s,μ) be the stored count law at a fixed positive standard-deviation scale s and continuous macro mean count μ measured from an even integer origin. With repeated ordinary ties-to-even averaging above this entrance, equivalently observing P(s·2^(−j/2),μ), the law converges to:

- the nearest even integer, as a point mass, for every μ that is not an odd integer;
- the uniform law on {μ−1,μ,μ+1} when μ is odd.

This identifies **all** phases without a numerical basin certificate. At an odd phase the normalized variance stays 2/3, and correctly rounding the exact macro tends to the central odd word, not to the random limit from the tree. The literal two-factor physical theorem at an odd phase requires controlling entry symmetry and the order of limits; this note gives a direct one-factor physical realization, not a simultaneous limit for arbitrary phase approaches by two-factor inputs.

## 1. Exact symmetry is attracted to a nondegenerate three-word law

Translate an odd count c to 0. The transformed map is Q(x,y)=round to the nearest integer to (x+y)/2, breaking ties to the **odd** integer. This is just a coordinate chart for physical ties-to-even, not a changed hardware tie policy. Q is monotone, commutative and satisfies Q(−x,−y)=−Q(x,y). Set d(x)=(|x|−1)_+. For fixed magnitudes x≥y≥0,

    d(Q(x,y))+d(Q(x,−y)) ≤ d(x)+d(y) − 1_{y≥2}.          (1)

For y=0 use |Q|≤x/2+.5 and take both identical terms; x=0 is exact. For y=1 and x≥2 the two rounded integers sum to x and are both ≥1: when x is even the two adjacent half-ties round to odd, one up and the other down. For x=y=1 both defect terms are zero. For y≥2 and x>y, the defect sum is at most (x+y−1)/2+(x−y−1)/2=x−1, which beats x+y−2 by at least 1. For x=y≥2 it is precisely x−1, so the same slack holds.

If the initial law is symmetric about 0 and not δ₀, symmetry persists and signs are conditionally fair given a nonzero magnitude. Put M_j=E d(X_j) and p_j=P(|X_j|≥2). Averaging (1) gives

    M_(j+1)≤M_j−p_j²/2.

Also ||X_(j+1)||₂≤||X_j||₂/√2+.5, since the *incoming* law is centered and the two copies are independent. Thus any finite second-moment start has a uniform second moment after the initial contraction, p_j→0, and M_j≤||X_j||₂√p_j→0. Quantitatively, once the second moment is uniformly bounded, p_j²≥C M_j^4, so M_j decreases below any fixed positive threshold in a bounded number of additional levels (depending only on that moment bound and the threshold).

Write r_j=P(X_j=+1)=P(X_j=−1) and v_j=P(X_j≠0). Since Q(x,y)=0 iff x+y=0, symmetry implies

    v_(j+1) ≥ 2v_j−(3/2)v_j².

Indeed the atom at zero in the convolution is Σ_x p_x²≤(1−v_j)²+v_j²/2. For v≥.5 the bound stays ≥.5, and for 0<v<.5 it gives growth at least 1.25 until reaching .5. A nontrivial start therefore eventually has r_j≥.25−o(1). Restricting the two parents to the central three points gives r_(j+1)=2r_j−3r_j²+O(p_j); outside parents are charged only by their incident probability. Since 2r−3r²=1/3−3(r−1/3)² and eventually r∈[.2,.5], this is a strict contraction of distance to 1/3 up to o(1). This proves the claimed limit for **every** symmetric nontrivial finite-variance start. Symmetric phase P(s,c) is such a start: at a broad scale its distribution is nontrivial by the Gaussian comparison, and subsequent updates cannot kill all nonzero mass (two identical nonzero parents still give that value). Its second moment is finite directly from the centered contraction above on Gaussian parity-quantized starts with initial second moment O(s²2^D+1), uniformly after D levels.

## 2. Small asymmetric perturbations and the reflected-order certificate

Here symmetry is not assumed. There is a W1-open region around laws supported in {−1,0,1} in which tail probabilities are summable. Use f of the distance d, linearly interpolated from

    f(0)=0, f(1)=1/8, f(2)=3/8, f(3)=7/8, f(4)=1,
    f(t)=t−3 at integers t≥5.

For an outsider x and |y|≤1, 2f(d(Q(x,y)))≤f(d(x))−1/8. Indeed for d(x)=1,…,7 the maximal new distance is respectively 0,1,2,2,2,3,4 (by monotonicity, set y=1 on the positive side). Beyond those cases d(Q)≤(d(x)+1)/2; if the new distance ≤4 the weight is ≤1, otherwise use the linear tail. For two outsiders, f(d(Q))≤[f(d(x))+f(d(y))]/2+4 using d−f(d)≤3 and the half-ulp envelope. For two inside parents no tail arises. Consequently, writing F=E f(d(X)), p=P(d(X)>0),

    F' ≤ F−p/8+(33/8)p²,     p≤8F.

Thus F<1/600 yields F'≤F−p/16 at every subsequent stage. In particular Σp<∞. This uses a linear-at-infinity Lipschitz test, hence needs only W1 to enter. The threshold is chosen strictly below 1/(8·66).

Now assume X stochastically dominates −X, i.e. D_k=P(X≥k)−P(−X≥k)≥0 for every integer k. This order persists by monotonicity of Q. Put D=D_1. Since Q(x,y)≥1 iff x+y≥1 and the difference of the two convolution laws is (P−P^-)*(P+P^-), we have exactly

    D' = Σ_y [P(y)+P(−y)] D_(1−y)
       ≥ [2P(0)+P(1)+P(−1)] D
       = (1+P(0)−p)D.                                     (2)

The weights y=0,1 use D_1 and D_0, which coincide for an integer law. All dropped terms are nonnegative. Assume D>0 on entry to the tail basin. Since Σp is finite and p is uniformly small, the product of (1−p) is positive. Then (2), D≤1 and log(1+P(0)−p)≥log(1−p)+c P(0) for a universal c>0 imply Σ P_j(0)<∞ and inf D_j>0. The recurrence into zero has the nonnegative contribution 2P_j(−1)P_j(+1); therefore that product tends to zero, while their sum tends to one. The sign of D and its positive lower bound force convergence to δ_{+1}. Reflected stochastic order gives δ_{−1} in the opposite case. Mere skewness of the mean does not replace full reflected stochastic order in this argument.

## 3. Gaussian entrances satisfy precisely the needed order and strictness

Following the broad compensated estimate of 1732a566… §§2–3, for s≥256 one has W1(P(s,μ),Q_s^c(μ))≤65536/s³, uniformly for μ in any fixed bounded interval (indeed all μ by even translations and uniform derivative bound). The compensation uses the same fixed two parity variances, unchanged by translating the continuous Gaussian. The limit P(s,μ) is increasing in μ for stochastic order: couple each frontier leaf Gaussian by using the same real residual and the same parity token, then run the monotone tree, and take its W1 limit. Reflection in any integer c maps parity to itself and commutes with ties-to-even, so P(s,2c−μ) is the reflection of P(s,μ). After setting the odd c to 0 this gives the full order in §2 when μ>c, not just sign of its mean.

Strict D_1>0, for every fixed μ>c, holds at *some* broad ancestor s′=s·2^(L/2): for Q^c the two relevant Gaussian tail probabilities at each parity have thresholds at opposite distances (0 or ±1) around c; differentiating their difference in μ gives a lower bound C(μ−c)/s′ for bounded μ−c and s′ sufficiently large. The 2W1 correction is O(s′^−3) since these tests on an integer law are 1-Lipschitz. Also P(s′,μ)(c)>0: its matching parity quantized Gaussian atom is Θ(1/s′), dominating W1. Along **any finite descending path** this central atom persists from two identical parent words, and (2) preserves strict D_1 (the factor is at least twice that atom). Thus no small-gap sign inference at the critical stage itself is needed.

For fixed s, μ↦P(s,μ) is W1-continuous. One direct proof uses frontier Q^c starts with different μ and identical Gaussians/parities: their entry W1 is ≤C|δμ| by summing Gaussian density on each step-two lattice, uniformly at broad spread. The limit of these starts is the same as for uncompensated Gaussian starts (3af968fa… and 1732a566… §§2–3). Along all broad-scale steps at spread t≥256 use the true high-scale W1 comparison (or its finite-depth inductive version) to bound each quarter modulus by O(t^−3). Then the exact coupling growth factors 1+|φ_P|+|φ_Q| have bounded product, since t grows geometrically toward the frontier. The finitely many remaining upper steps cost at most 2 each. This proves local Lipschitz continuity, in particular at c. Alternatively use finite-depth analytic uniform convergence as in the coupling theorem.

At odd c the symmetric limit from §1 provides a finite J such that E f(d(X_J))<1/1200. By continuity, the same J enters the strict <1/600 basin for μ sufficiently close to c. Combine true reflected order and strict D with (2) to get the upper even attractor c+1 just above c and the lower even attractor c−1 just below c. Finally for every μ strictly between neighboring odd c and c+2, sandwich it stochastically between two phases near these endpoints but inside their interval; both maps converge to the **same** even atom c+1. This extends the conclusion throughout the interval, without estimating a continuum of frontiers. In particular the barrier at odd phase is a true discontinuity between even attractors, not a flat interval of undecided output.

## 4. Physical meaning, uniformity, and a direct no-approximation example

**Nonexceptional physical phases.** In an interior-binade two-factor model covered by the fixed-phase physical entrance theorem, take H growing and w/H²→∞, with a fixed limiting macro phase μ not odd. Choose a fixed critical block followed by a fixed number of doublings giving the chosen even attractor's strict W1 basin from 1732a566… §1 (or the controlled outer-grid-constant version of b63ba51e… §2). This is possible since the flat tail argument above gives W1 convergence: while in the ternary basin F decreases and finite ∑p implies F→0 by the uniform second-moment bound from the centered averaging inequality, or use the squared-distance contraction below. Then transfer the strict entrance to actual words using the existing W1 theorem and the distance of the selected word from either binade end, not a fixed-grid conjugacy in remote binades. This gives the point-mass attractor in the simultaneous physical limit for fixed μ away from odd counts under the entrance assumptions. Product input, tie mode, and work do not change. At an exact-rounding half-integer mean one must separately track the correct terminal probability; the even attractor itself is still identified.

For completeness regarding W1 at the end of §2: if only the tail is in question, when exactly one parent is an outsider its distance drops by a factor ≤2/3 (check distances 1,…,7 above, then use (d+1)/2). With two outsiders, d(Q)^2≤2(d(x)^2+d(y)^2). Hence E d(X')²≤(8/9+4p) E d(X)², which gives geometric decay with a finite prefactor because Σp is finite. For any fixed-mean Gaussian entrance the frontier has standard deviation at most s·2^(D/2)+O(1). The centered deviation at each step obeys σ'≤σ/√2+.5 regardless of the incoming mean, since the bounded rounding remainder has variance at most .25. After D steps this gives a uniform variance bound and the mean is bounded by W1 convergence; Fatou gives a finite limiting second moment. Stochastic squeezing between the two nearby phase laws then gives W1 as well as weak convergence for every interior μ.

**Physical odd example, exact for finite H.** Choose any precision with three consecutive stored numbers in the *interior* of a single binade, with the center's stored significand odd. Set one dot factor to 1 and draw the other independently uniformly from those three words. Every product is exact. Every balanced subtotal divided by its dyadic subtree cardinality stays in the same three-value set, by monotonicity; scaling a binary grid by powers of two preserves both the significand parity and exact rounding. In centered units, the three-state uniform law is exactly stationary under Q, so **at every dyadic width** the reported count is uniform on {−1,0,1}. By the law of large numbers the correctly rounded dot is the central word with probability→1 as width→∞. Consequently the hardware ordinary tree is wrong with probability→2/3, normalized RMS→√(2/3), and mean error zero. This uses no random rounding and no distribution of hypothetical independent error gates.

The last example broadens to any symmetric nontrivial independent stored leaves in one flat binade (kept in the binade by monotonicity), with centered support O(H), initial noncentral mass ≥.5, and w/H²→∞. After O(log H) levels with 2^j≥H², the centered second moment is bounded uniformly; §1 enters the tail basin after a fixed additional number of levels and the square distance then decays geometrically. The initial aperiodic word law need not be Gaussian. This does **not** make an odd-phase statement for arbitrary two-factor products: a vanishing irreversible phase asymmetry before the flat stage could still be amplified by (2). The odd-phase assertion for the comparator takes each fixed critical entrance first; the exact-symmetry realization is a different physical theorem.

Compared with Kashyap et al.'s distributed gossip (pair updates preserve the two-player sum), sequential stagnation or randomized roundoff models, this is a deterministic one-output binary reduction, where the parent replaces both children. No new claim about arbitrary reduction shapes, unscoped FMM ranks, wall time, or global generality of the trivial stationary example.

Replay verify_pure_pairwise_subcritical_complete_phase_diagram.py: 1,050,625 exact local threshold checks, 131,841 unsigned sign-averaged Lyapunov checks, 240 complete reflected-convolution checks. Exact physical flat single-factor trees use 9,461,520 additions, with all 240 normalized outputs matching the independent integer parity replay. The stationary ternary control gives next counts (3,3,3), while the wrong parity mutant gives (1,7,1). This checks finite identities and literal arithmetic, not the general Gaussian entrance or phase classification by simulation.
