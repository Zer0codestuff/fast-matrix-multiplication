# Growing-precision pairwise RNE converges to the wrong ulp below √w

For the original full-binade uniform factors X,Y, write V_m=S_m/m, so its physical recursive law is independent nearest-even averaging of two previous V's. Exact scale invariance is literal: in real arithmetic before each node rounding, divide its sum by its dyadic subtree size, or divide its two child totals by their dyadic size then average; the normalized rounded outputs are the same. In upper local ulps g=2/H, translate the normalized count by N_H=9H/8 (even). The lattice around count 0 is integer parity-even, while below H−N_H=−H/8 it has half-grid spacings and all inputs stay in the positive representable range [1,4]. At count 0 one physically outputs 9/4. The standard exact terminal rounding tends instead to count −1 if H/√w→0: its exact macro relative to N_H tends in probability to −3/4, and nearest terminal rounding gives −1. Here H→∞, so the two counts are exactly adjacent in their common physical binade.

For both uniform stored factor populations, H→∞ but H/√w→0, the ordinary rounded-product balanced RNE output picks 9/4 with probability tending to one, whereas **correct terminal nearest-even rounding picks 9/4−2/H**. Changing only exact addition ties to odd restores the correct neighboring word with probability tending to one on the same input model. The exact-dot errors tend in L² to +3/4 and −1/4 upper ulps, respectively. Proof: a W1-open basin and a strict finite critical-law certificate at λ0=1/8, not extrapolation of fixed-p computed attractors.

## 1. A W1-open basin including infinite-support entrance laws

Define an even Lipschitz-one weight f of the translated output count k, with

    f(0)=0, f(±1)=1/4, f(±2)=3/4, f(±3)=7/4,
    f(k)=|k|−2 for |k|≥4.

Use linear interpolation in between where needed; actual nonintegers occur only at |k|≥H/8, where the formula is already linear. Let Q(k,j) be the actual normalized average-rounding of two physical words. For H≥128 (or the abstract flat integer case) every nonzero valid count has |k|≥1, and direct enumeration for |k|≤7 plus the absolute <=1/2 ulp rounding envelope for larger counts give

    2 f(Q(k,0)) ≤ f(k)−1/4 for k≠0,
    f(Q(k,j)) ≤ (f(k)+f(j))/2+5/2.

For the first inequality at |k|≥9 both k/2 and the rounded output have absolute value ≥4, while |k|=8 gives exactly ±4; the remaining integer cases are checked directly. Noninteger counts are below the binade boundary near −H/8 and therefore have |k|≥15 for the two translated charts when H≥128. For the second use |Q(k,j)|≤(|k|+|j|)/2+1/2, plus 0≤|k|−f(k)≤2. Top binade overflow cannot occur because averages of the actual positive normalized children stay in [1,4] and nearest rounding of a point in that interval remains in it. The absolute upper ulp half-error envelope applies to averages below 4; at the boundary the exact word 4 incurs no error.

For a law P put M=E f(K), t=P(K≠0). Splitting the two independent inputs according to 0/defect gives exactly

    M_next ≤ M−t/4+(11/4)t².

If M<1/44, then t≤4M<1/11 and M decreases strictly whenever t>0. More generally if M≤(1−η)/44 the sum of all future t's is at most 4M/η. This is a fixed-radius W1-open basin around δ_0, independent of precision, with no compact-support hypothesis. For uniform convergence in arbitrarily many subsequent levels use the second moment. Single-defect |Q(k,0)|²≤4|k|²/9 (at k=±3 equality; for larger |k| use the half-step bound), while on two defects |Q(k,j)|²≤9(k²+j²)/8 since (|k|+|j|)/2≥1. Thus

    E Q(K,J)^2 ≤ (8/9+(49/36)t) E K².

The product is at most (8/9)^L exp(C Σt), giving uniform geometric collapse to the even word with any uniform second-moment bound at the basin entry. This avoids improperly concluding uniform convergence from summability alone.

If for λ0=1/8 the critical P_λ0 of the translated integer root has E f(K)<1/44, then physical finite H at m=64H² eventually enters this basin by the critical W1 theorem. Its second moments there are uniformly bounded. When H/√w→0, w/m→∞ and the number of further dyadic averaging levels tends to infinity. The actual normalized recursion (even across rare later binade changes) obeys the same Lyapunov inequalities, so the computed word approaches 9/4 with probability→1; correct terminal rounding tends to 9/4−2/H as noted above. Expected normalized error tends to +3/4, whereas it tends to neither a one-ulp error against the **exact** dot nor an arbitrary fixed-p claim (the one ulp refers to selecting the wrong **representable** result).

## 2. A variance-compensated Gaussian recipe

To certify the strict basin condition much faster, take r_0=1/√2,r_1=1−r_0, A=r_0²+r_1²=2r_1 and B=2r_0r_1=1−A. For s large define Q^c_s: choose β with probabilities r_β, take N(μ,s²+v_β), and round to parity β. Constants v_0,v_1 are the unique fixed point

    v_1=[r_0²(v_0/2−1/6)+r_1²(v_1/2−1/6)]/A,
    v_0=[(1/2){r_0²(v_0/2−1/6)+r_1²(v_1/2−1/6)}
             +B((v_0+v_1)/4+1/12)]/r_0.

This affine map contracts in sup norm by 1/2, and |v_i|≤1/3. Then for s≥4,

    W1(T Q^c_(√2s), Q^c_s) ≤ 16384/s³.                    (1)

Here are controlled constants and the compensation argument. Condition on both chosen parities. The Gaussian parents G_i have variances 2s²+v_(β_i). Given their exact sum, G1 has conditional Gaussian variance at least s²−1/6. Its phase modulo 2 has total variation difference from uniform at most 3 exp(−c s²), with c≥π²/3 from the Gaussian Fourier coefficients. Thus the first leaf rounding error, conditionally, can be coupled to an independent U uniform on [−1,1] with that failure probability. Success is **exact equality** of the bounded error draws; failure moves the final integer count by at most two because the perturbation after the average is ≤1. This couples the real quantity feeding parity-sum rounding to the exact Gaussian mean-of-two plus U/2. For distinct parities it is finally rounded to even parity, by the exact half-integer composition of e2af83a…. For equal parities it is finally rounded to the closest ordinary integer; its PMF at k is the density amplitude of the Gaussian shifted by U/2 and convolved with a uniform bin of width 1 at k. Replacing it by a parity mixture of width-2 bins requires subtracting 1/4 from the Gaussian variance adjustment, since the width-2 uniform bin's variance 1/3 exceeds the width-1 bin's 1/12 by 1/4. Hence distinct-parity branch effective variance adjustment at β0 is (v_b+v_c)/4+1/12; same-parity branch at either output parity is v_b/2−1/6. Mixing them gives exactly the displayed affine conditions, so the mass Taylor coefficients on densities f_s and f_s'' agree **site by site**.

For the weighted remainder let f_s be a Gaussian density of variance s², center μ. A Gaussian with variance parameter shifted by |v|≤1/3 and convolved with any symmetric T supported on [−3/2,3/2] has at site k the expansion f_s(k)+(v+E T²)f_s''(k)/2 plus an error bounded by <(1/2) sup |f^(4)|, with f^(4) taken at variance within 1/3 and argument within 3/2. This is Taylor in the variance (heat derivative f''/2), then in the shift; the constants v²/8, E T⁴/24, |v|E T²/4 sum <.5. Bin amplitudes carry weights summing at most 2 at each site, in both the compensated model and actual branch mixture (measure bin width, not a rescaling of its shift). For the derivative weighted sum, set u=|k−μ|/s. The elementary Gaussian fourth derivative formula, |argument shift|≤2, |variance shift|≤1/3, s≥4 give

    sup |f^(4)(k)| ≤ 16(1+u⁴) exp(−u²/4.2)/s⁵.

For example, the standardized |argument| is at most 1.03u+.52; bound its fourth Hermite polynomial by the fourth power plus six times its square plus 3, and use (x−y)²≥x²/2−y² in the exponential, with the density prefactor controlled by the minimum variance. Thus Σ_k (1+|k−μ|) sup |f^(4)| ≤ 4096/s³: on the scaled lattice of spacing 1/s bound by the integral plus total variation of h(z)=(1+|z|)(1+z⁴)exp(−z²/4.2), using ∫ h<205 and Var(h)<164 (decompose on each side into four unimodal monomials). Since s≥4, 16(205+164/4)<4096. CDF/W1 can be upper bounded by the mass's weighted discrepancy through a hub at the integer nearest μ, and each two-model total remainder coefficient is <2. The Gaussian phase-coupling term at the start is below the remaining slack of the constant for all s≥4. This yields (1). No rounded Gaussian coefficients are presumed exact independent of their operand sums.

The compensated comparator has the same limit as the one in 3af968fa…: W1 of Q^c_s from Q_s is O(1/s) by Gaussian scaling and periodic smoothing, and each high-scale quarter-mode bound from §1 there still applies. In the large anchor, the exact Gaussian contribution conditional on the independent parity choices has variance uniformly comparable to the nominal variance; the **unconditional** centered rounding perturbation remains O(B/m0) by the same level estimate, sufficient for the arc buffer. At first steps a single initial Gaussian conditional on its parity has the same strong dephasing. The resulting bounded W1 coupling product takes the two starts to the same critical limit. For the finite certificate below we can alternatively use the explicit high-scale estimate in §3.

## 3. Certified high-scale continuation and finite remaining proof obligation

All term-by-term count couplings have the exact global factor at most 2 (single-child nearest averaging is 1-Lipschitz on integer counts). Starting from a compensated seed at some width, (1) gives at every later spread s≥256 the bound

    W1(P_s, Q^c_s) ≤ 65536/s³,

by induction since 2/2^(3/2)<.71 and 65536(1−1/√2)>16384. The direct broad Gaussian parity law has quarter mode at most 8 exp(−s²) for s≥256 (the conditional Gaussian mod-four Fourier series). Hence along any two such comparator evolutions at spreads ≥256, both quarter modes are bounded by 8 exp(−s²)+(π/2)65536/s³. The product of stability factors in (1) of 3af968fa… can in this case use exactly 1+|φ_P|+|φ_Q|, from the elementary monotone expected signed difference there. Its entire high-spread product is ≤1.1 (sum the geometric upper envelope from spread 256 upward). Thus for a starting spread s_D and stopping at the last retained spread ≥256 before the finite lower window, the correct limit distribution at that stage differs from the computed D-start distribution by at most

    2·16384/s_D³

in W1, summing adjacent depths through (1). This stage has a fixed number of remaining levels because the desired critical root spread s_0 is fixed.

The finite remaining certificate must (i) form Q^c_(s_D) with rigorous Gaussian CDF enclosures including tails, (ii) use exact count convolution/rounding and bound any probability denominator clipping in W1, (iii) propagate the last radius from the high stage through the exact finite quarter moments. For the last step one may use the sharpening

    d_next ≤ min(2, 1 + |Re φ_test|+|Im φ_test| + 2d) d

with d=W1(test, true). Indeed the exact local error at input sum k is −Im(i^k)/2, whose change upon increasing one input by integer d0 has absolute expected correction at most d0(|Re φ|+|Im φ|)/2, including d0=1,2. The other law's phase differs by modulus ≤(π/2)d. Finally add the radius to the exact E f of the tested distribution (Lipschitz-one). This provides an explicit falsifiable numerical condition; unstable pooling or unproved floating convolution cannot certify it.

## 4. Exact-count certificate and its enclosures

Run certify_pure_pairwise_subcritical_growing_precision_wrong_ulp.py, with the flag --odd for the second model. Both use D=32, s_D≈2531.39575, and count cutoff R=20,256. The initial Gaussian probabilities are computed by the convergent expansion

    Φ(x) = 1/2 + (1/√(2π)) Σ_(n≥0) x (−x²/2)^n / (n!(2n+1)).

For |x|≤9 its alternating tail at n=220 and decreasing is bounded in absolute value by 9(81/2)^220/220!<2·10^−67. The evaluated expansion has 100-digit decimal arithmetic. The sum of absolute unnormalized terms is <9 exp(40.5)<4·10^18; relative roundoff for the 220-step multiply/divide recurrence is <10^−94 with at most 5 rounded operations per term, and accumulated summation error is under 10^−75. Parameter square roots, the contraction's 270 iterations, and Machin arctangent series (120 terms each) leave standardized endpoints within 10^−75 of their true values. This uses the contraction 1/2 for the v iteration, standard correctly rounded Decimal operations, and tan(4 atan(1/5)−atan(1/239))=1 with the angle in (0,π/2). Evaluating Φ at shifted endpoints costs at most their shift because the Gaussian density is bounded by one; it does not amplify the large Taylor coefficient errors. Hence the code's overall 10^−58 enclosure is conservative. Tail mass moved to the hub 0 has W1 cost less than 10^−9 by the Gaussian first absolute moment outside 8 standard deviations (using the cutoff margin around the centers); count flooring adds O(R²/2^80), less than 10^−14. The initial radius 10^−8 covers all these sources.

All subsequent count convolution is exact **nonnegative integer arithmetic**. Pack probability numerators of denominator 2^80 into disjoint 168-bit lanes of a big integer. Their polynomial square has every coefficient at most 2^160 because total numerator mass is 2^80, so readback of the lanes has no carries. Aggregate exact rounded-count bins, then floor back to denominator 2^80, and move the missing mass to count 0. Its W1 error is ≤2^−80 times the sum of absolute count indices in the support envelope. Mode values are computed exactly from the four residue counts. Radii, including the tail from all greater D at the fixed high-stage switch, are computed with ceiling Decimal rounding and propagated using §3. The indicators of incoming plateau parity or numerical exponent descriptors play no role in this probability quantization.

For mean count −3/4: exact test E f=0.0003540392041034582 (rounding that display upward), final certified W1 radius <0.000373235, and critical E f **<0.000727274**. For mean count +1/4 the exact test E f<6·10^−18, radius <0.000761229, giving E f **<0.000761230**. Both are far below 1/44. Tested finite coefficients and radii at every step are in the two JSON outputs. Results rely on the analytic entrance and compensation bounds, not agreement with a finite Monte Carlo run.

## 5. Matched odd addition policy and dense coherent error

For exact addition midpoint preference odd, subtract the **odd** word N_H−1 rather than N_H. Throughout the retained interior-binade construction this conjugates the stationary lattice operation to ties-even (RN_odd(k+x)−k=RN_even(x) for odd integer k); the raw exact translated mean is +1/4+1/(8H). Product rounding is still actual nearest-even in this model. All large-anchor steps for the critical theorem and its upper stable path then use the shifted-even operation in their flat nominal binades. At lower nonfixed binades the small-level reflection remains valid: fixed-grid nearest-odd is odd and commutes with even grid shifts exactly as nearest-even does, and product reflection starts from the original nearest-even leaf. Thus the fixed-size vanishing bias and centered moment estimates still hold; the supercritical interior direct anti-period/quarter mean changes only overall sign in the unshifted odd chart. This justifies applying the same critical entrance proof with the mean shifted, without claiming translation equivariance across changes of binade. The physical Lyapunov proof away from the flat chart used only the absolute half-grid error bound, not an actual conjugation through those changes. The 0-attractor in the shifted chart is exactly original count −1. Correct terminal rounding remains nearest-even in both comparisons.

At the subcritical root the exact count tends to −3/4 in L² in the original even chart by its variance σ_H² H²/(4w)→0. The proved basin gives L² convergence of the two computed count laws to 0 and −1, respectively. This proves their exact-dot scaled errors +3/4 and −1/4. It also gives a dense separation for any number of output rows n_A and columns n_B, with all matrix operands of the same original kind: if E is the physical error matrix and J is the all-one matrix, then

    ||E/Δ − c J||₂ / √(n_A n_B) → 0 in probability,

with c=+3/4 for ordinary ties-even, c=−1/4 for odd addition ties. Indeed the expected squared normalized Frobenius residual is the same vanishing one-entry mean square, regardless of shared operands. Thus the scaled spectral norm constants differ by a factor three in this specified growing-precision subcritical regime. It is not a BLAS/hardware timing result, an FMA theorem, or a new product-count matrix multiplication rank.
