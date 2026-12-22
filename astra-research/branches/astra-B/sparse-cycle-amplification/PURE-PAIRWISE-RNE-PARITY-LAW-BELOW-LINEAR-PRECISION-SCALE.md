# The ordinary pairwise parity law holds to within polylog of the square-root precision crossover

For the pure rounded-product positive homogeneous binary tree of ff4b0fe8…, the same centered non-Gaussian limit, root-ulp variance (√2−1)/2, kurtosis 2.60514… and all fixed moments hold as dyadic w→∞ under

    H² log log w / [w (log w)²] → ∞.

Thus H/w need not grow, and even H≥w^(1/2+δ) for any fixed δ>0 suffices. This is a precision-range strengthening for the **ordinary p-bit products and unseeded ties-even additions**. It is not a sharp threshold at H≈√w, not an output-matrix spectral claim, and not a statement in the fixed-p locking regime 1cd4feac….

The main issue is that coupling all base residues as *uniform* at once cannot work at this lower precision. Instead propagate a scalar Fourier envelope through pairwise rounding, keeping track of exact parity-mode aliases, and use only a fixed-size top-tree comparison. A two-scale warmup suppresses the nonparity alias before propagation, and the final weighted error budget avoids requiring exponentially precise coupling at the top.

## 1. Subtree Fourier bounds from direct lattice domination

Take a small dyadic u within factor two of C_u log w, for a sufficiently large absolute C_u, and dyadic b/u within factor two of C_b log w/log log w, with a large absolute C_b. Thus b scales as log² w/log log w, N=w/b=2^K, and A=H/b. Let K₀ denote one actual size-b stored root counter in the predicted b-grid, assigning any integer on the exponentially unlikely grid anomaly. Put φ₀(θ)=E exp(2πi θ K₀) and d(θ)=dist(θ,(1/2)Z), between 0 and 1/4. With absolute constants,

    |φ₀(θ)| ≤ C[ b^(−1)+1/(A d(θ)) ]       (d>0),
    |φ₀(θ)| ≤ exp[−c min(1,A² d(θ)²)]      (all θ).

For the first bound, use the monotone anchor from ff4b0fe8… §1: freeze all but the normalized second mantissa v of one product, with first factor x∈[1,2). On fixed-profile intervals its block counter increments by exactly 2 under v-shift P=2Δ_b/x≍b/H. The expected number of profile intervals is O(1) even with early mixed binades; the root has its predicted grid uniformly over v except for O(exp(−c b)) over frozen data. For continuous v on each interval, group v by its remainder mod P; for each representative the phase sum over consecutive shifts is a geometric progression bounded by C/d. Integrate over the length P representatives, then sum the intervals in expectation. The change to the original H-point lattice costs O(1/b) TV due monotonicity and the O(H/b) possible stored block outputs, as established for this anchor in ff4b0fe8…. Add the exponentially small exceptional root-binade event.

For the second bound, ordinary discrete-to-continuous TV would be too costly near d=0. Instead, with probability bounded below over frozen data there are at most a fixed number of profile intervals (the expected number is bounded), and the root is in the predicted grid for all v. In the longest profile interval, keep U≍H/b consecutive full P-periods. Within the first period monotonicity and the translation by two counter steps imply at most three consecutive counter values, so some value occupies a subinterval of length ≥P/3. Its translated copies yield a literal arithmetic progression of U even-spaced counter values. Each one has at least c b distinct original mantissa lattice sites, since H P≍b. Thus the conditional discrete counter law contains a constant-weight uniform progression component. The modulus of the normalized progression's character is bounded by 1−c min(1,U² d²): for dist(2θ,Z)≥1/U the geometric sum gives modulus ≤1/2, and when smaller, square the modulus and retain pairs separated by between U/4 and U/2 to get the quadratic cosine gap. Averaging the conditional mixture on a positive fraction of frozen data proves the bound, **without** an additive 1/b term spoiling the smallest Fourier gaps.

In particular A²/N=H²/(wb)→∞ under the theorem. The same modulus-bound proof applies to the actual small u-block root in its predicted u-grid, with b replaced by u. We will apply the full quadratic-gap bound at the larger b scale, but use u to bootstrap its far frequencies.

## 2. Exact alias recursion and propagation

At the upper levels use the ideal recursion K′=RN_even((K₁+K₂)/2) on independent copies, with actual physical equality on the predicted upper-binade event except for O(w e^(−cb)). Positivity and the uniform Hoeffding margin prove that event regardless of the residue law. Let φ_k be the characteristic function at upper depth k. For integer s=K₁+K₂ the direct normalized error by s modulo four is respectively 0,−1/2,0,+1/2. Expanding this period-four factor gives exactly

    φ_(k+1)(θ) = Σ_{j=0}³ c_j(θ) φ_k(θ/2+j/4)^2
    (c₀,c₁,c₂,c₃) = ((1+cos πθ)/2, −sin(πθ)/2,
                      (1−cos πθ)/2, +sin(πθ)/2).

At any θ, two child aliases have d=d(θ)/2, with total absolute coefficient ≤1; the other two have d=1/4−d(θ)/2≥1/8, also with total absolute coefficient ≤1. To see the coefficient claim, fold θ to [−1/2,1/2]; the near pair is j=0,2 when |θ|≤1/4 and j=1,3 otherwise. Define a_k(t)=sup_{d(θ)≥t}|φ_k(θ)| on 0≤t≤1/4 and η_k=a_k(1/8). Then
 
    a_(k+1)(t) ≤ a_k(t/2)^2 + η_k².

This is the delicate distinction between propagating dispersion and mixing all modulo digits from the outset. Iterating and noting both true suprema and the powered base bound are ≤1 gives

    a_k(t) ≤ a₀(t/2^k)^(2^k) + r_k,
    r_k=Σ_{j<k} 2^(k−1−j) η_j².

There is also a simple early inequality a_(k+1)(t)≤2 a_k(t/2)^2, and hence a_k(t)≤[2a₀(t/2^k)]^(2^k)/2.

**Warmup for early high-frequency modes.** Apply the upper-grid recurrence starting from the actual size-u block counters, to ideal size-b. Coupling to the actual b-block differs only when some size≥u node is off its expected binade, with TV ≤C b exp(−c u)≤w^(−100) by C_u (including root integer-counter substitution on an anomaly). At a frequency whose d≥c₀/log² w for any fixed positive c₀, the base modulus bound at size u and the simple early inequality give ideal φ_b amplitude at most

    [ C(u^(−1)+ b/(H d)) ]^(b/u) / 2 ≤ w^(−100)

for all sufficiently large w by C_b. Indeed the smallest descendant distance is d/(b/u), b/(H d) is polynomially small in w, and (b/u) log u is a sufficiently large constant times log w. Therefore the actual size-b law has a ≤C w^(−100) envelope uniformly on that band. This warmup is an analysis of fully rounded ordinary subtrees, not a fictional exact b-block seed.

Now let k₀=ceil(2 log₂ log w). For j<k₀ and all far frequencies at depth j the same simple early inequality only requires size-b frequencies with d≥1/(8·2^j)≥c₀/log² w. Hence η_j≤w^(−90) for large w (constants slack) and r_(k₀)≤2^k₀ w^(−180). At later k, the powered near-base term at t=1/8 is ≤h_k:=exp[−c min(2^k,A²/2^k)], so η_k≤r_k+h_k and
 
    r_(k+1) ≤ 2r_k+2r_k²+2h_k².

**Use a final-width weighted budget.** Define R_k=2^(K−k)r_k. Its recursion above k₀ is R_(k+1)≤R_k+2^(k−K)R_k²+2^(K−k)h_k². The injected linear total B=R_(k₀)+Σ_{k≥k₀} 2^(K−k)h_k² tends to zero: the contribution from exp(−c 2^k) decays already at k₀ with exponent log² w, and the contribution from exp(−c A²/2^k), after setting j=K−k, is bounded by

    Σ_{j≥0} 2^j exp(−c′(A²/N)2^j) = o(1).

In this second sum crucially the late exponent is allowed to be merely ω(1), not ω(log w), since errors injected close to the top have little amplification. By bootstrap R_k≤2B (sum of the quadratic terms if this holds is ≤8B²). Therefore r_K=o(1), and Σ_{k≤K} η_k²=o(1): early terms are negligible, while late Σ r_k²≤C B² and Σ h_k²≤B. This closes the Fourier propagation without requiring size-b high bits to be jointly uniform across all blocks.

## 3. No upper mean drift, and the same top-tree limit

The direct rounding mean at a level of the ideal recursion is −½ Im(φ_k(1/4)^2), from the two odd residues of the child sum. Its absolute value is ≤η_k²/2. A full level has total weight one in root ulps, so the upper normalized bias sums to o(1). For the ordinary actual levels up to b, the fixed-m cancellation and the bound of ff4b0fe8… §3 apply with b/H→0 (only the sizes m≤b enter this bound); their total mean is o(1). Their centered contributions vanish by the independent-at-one-level summation argument, as N→∞.

Let x_k=φ_k(1/2) be the real signed even-minus-odd mass. The exact parity lookup gives

    x_(k+1) = (1−x_k²)/2 + Re(φ_k(1/4)^2).

Since η_k is uniformly small from k₀ to K, this enters a fixed neighborhood of [0,1/2] and is contractively driven toward √2−1 along the arbitrarily long upper section (K−k₀→∞). Fix a finite h of the highest levels. For k=K−h and every nonparity frequency θ=j/2^(h+2), d=d(θ)>0 is bounded below for this fixed h. Then a_k(d)→0 by §2: the powered base term is exponentially small in min(2^k, A² d²/2^k), and r_k→0. Thus the finitely many counters at the start of those h levels couple in TV modulo 2^(h+2) to counters with uniform high digits conditional on the stationary parity; subtrees are independent. Their top direct errors have exactly the finite stationary transition model of 2362c35f… in the limit. The remaining centered levels have L^a norm O(√a·2^(−h/2)) by independence within each level and the geometric sum of normalized node weights, uniformly even without cross-level independence. Let h→∞ after w→∞. Together with the mean estimate and uniform fixed moments this proves the stated scalar limit and moments. The physical grid-anomaly event has exponentially small probability in b and direct cumulative error is at most O(log w) in root ulps, so it alters no conclusion.

## 4. Replay and limitations

Run python3 verify_pure_pairwise_rne_parity_law_below_linear_precision_scale.py. It checks the four exact alias coefficients, diagnostic array bounds at finite lattice parameters including H<w, and observed true parity and scalar bias from exact stored-product law propagation. The analytic tail estimates above are not inferred from simulated moments. A full characterization near H≈sqrt(w), removal of the logarithmic gap, or a dense spectral transfer in this precision range remains open here.
