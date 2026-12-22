# The ordinary pairwise parity law holds throughout H/√w → ∞

For homogeneous positive independent uniform stored mantissas and actual **individually rounded products followed by the ordinary balanced nearest-even tree**, assume dyadic w→∞ and H/√w→∞, where H=2^(p−1). The centered pure-tree law is the same non-Gaussian limit as in 2362c35f…: mean tends to zero, variance tends to (√2−1)/2 in root ulps squared, kurtosis tends to 2.60514…, and all fixed moments converge. This removes the entire logarithmic slack from e9c7402a… and reaches the supercritical side of the natural √w scale. It is a scalar theorem, not a pure-tree dense spectrum result at this precision, and does not characterize H on the crossover or below it.

The change is to use one **already rounded, substantial child subtree** as an anchor. Its centered accumulated error is negligible in the root grid even without decorrelating levels, while its *exact underlying sum* dephases the larger grid. The root's deterministic response to the anchor is a monotone, shift-equivariant staircase. This yields separately the required high digits and a summable bias estimate; no all-seed high-dimensional residue coupling.

## 1. Supercritical large-anchor discrepancy on a fixed root period

For dyadic m≤w, let Z_m be the exact subtotal of the original stored-operand products and S_m the ordinary computed subtotal. Define Δ_m=2m/H, the predicted grid (μ_H=E(XY/H²)→9/4). Let K_m=S_m/Δ_m on that stored binade; assign any integer on the binade anomaly, e.g. project to a nearest grid count. Positivity and standard nearest forward error give |S_m−Z_m|≤C m(1+log m)/H, and pre-round substages similarly. For all sufficiently large w, exact subtotals have a uniform relative mean-margin; Hoeffding bounds any particular size-m binade anomaly by O(exp(−c m)), both for stored values and pre-round arguments. Here H≫log w follows from the hypothesis.

Fix an even modulus S=2^s (constant in the estimates below). Choose a dyadic anchor size B≤m/2 on one descendant path with
 
    a = min(√m, H/√m),        B ≍ m/a.

This choice is possible for a sufficiently large; bounded a may be handled by enlarging constants. Thus B≥c√m and B min(1,H²/m²)≥c a. Freeze all products outside that path's complete B-leaf anchor. Along the path above the anchor, all other children's stored subtotals are then constants. Denote by F(y) the root value obtained from anchor value y if all rounding grids above it are forced to their predicted values. This is a fixed one-variable nearest-even staircase. On the actual experiment the forced path agrees with the physical one except when one of the true pre-round grids on that path is wrong; the overall probability is O(exp(−c B)) by the union bound over *dyadically increasing sizes*, not conditioned on the other products. Its literal global extension is useful:

    F(y+q Δ_m)=F(y)+q Δ_m for every even integer q.

Indeed Δ_m is an integer multiple of every path grid, and the even shift commutes with every fixed-grid nearest-even operation. F is monotone. On a period of length S Δ_m a monotone root integer counter of this type increases by S, so for each root residue modulo S its preimage is at most two intervals on the circle, allowing branch endpoint singletons. A uniform input phase on this circle gives an output law invariant under +2; thus it is uniform in high digits conditional on its parity, with parity distribution allowed to depend on the frozen siblings.

The actual anchor phase has discrepancy O_S(a^(−1/3)) against uniform circular arcs in that root period, uniformly over deterministic shifts. First consider the exact anchor Z_B. Its nonzero Fourier modes 1≤|t|≤floor(a) have modulus ≤exp(−c_S a) by the one-product characteristic gap in bfc993f1… §2 and independent lanes: the raw frequency is t/(S Δ_m H²), so the gap exponent is at least c_S B min(1,H²/m²)≥c_S a. These modes are safely below raw aliasing frequency 1/2. Smooth circle-arc indicators above/below by width a^(−1/3) Lipschitz ramps and apply a degree-floor(a) Fejér approximation, with uniform approximation cost O(a^(−2/3) log a) and O(log a) Fourier ℓ¹ norm. This gives the claimed arc discrepancy for Z_B, including wraparound and point masses controlled with the same ramps.

Now compare S_B to Z_B plus the deterministic mean E(S_B−Z_B). Independently of its unknown mean, the **centered** physical error satisfies

    ||S_B−Z_B−E(S_B−Z_B)||₂ ≤ C B/H.

Indeed within any fixed node size j≤B, direct errors (including the product-rounding level) are independent over disjoint nodes and bounded by C j/H. Sum their centered L² norms, a geometric sequence in √(j B)/H. There is no cross-level independence claim. After division by S Δ_m, the centered perturbation has L² norm O_S(1/a); Markov at width a^(−1/3) and enlargement/shrinkage of an arbitrary circular arc cost O_S(a^(−1/3)) or less. Uniform arc discrepancy is invariant under the deterministic mean shift. This proves it for the **actual rounded anchor** without controlling its potentially significant unscaled mean.

Conditional on frozen siblings the anchor phase is independent of them, so use the discrepancy on the at-most-two arc preimages and average the result. Add the exponentially rare bad path and root-grid anomaly. We obtain the uniform one-subtree comparison

    TV(K_m mod S, a reference uniform in high digits conditional on parity)
         ≤ C_S a^(−1/3) + C exp(−c B).

The conditional references may have different parities for different frozen siblings; their mixture retains high-digit uniformity conditional on parity. One can retain the actual parity marginal at twice the TV bound (choose that marginal and the same uniform high digits). In particular the quarter mode φ_m(1/4)=E exp(2πi K_m/4) is O(m^(−1/6) + (√m/H)^(1/3)), with a harmless exponential term, because the reference gives zero. The statement is only a comparison for a **fixed** small root modulus.

## 2. The normalized bias summed over all node sizes vanishes

At a parent of size m≥2 whose pre-round grid and both children grids are regular, the child counts in Δ_(m/2) are independent, and the parent's incoming p-grid counter value is half their sum. Its direct normalized rounding error is 0,−1/2,0,+1/2 by sum modulo four. Thus its mean is −½ Im[φ_(m/2)(1/4)^2], up to the O(e^(−c m)) binade exception (assigning projected child counters only changes those rare cases). All direct physical errors at such a size are bounded in predicted node ulps by an absolute constant, even off bin. The absolute mean bound is therefore

    C [ m^(−1/3) + (√m/H)^(2/3) + exp(−c√m) ].

A full level contributes one such mean in root-ulp units. For m dyadic and m>M these bounds sum to O(M^(−1/3)+(√w/H)^(2/3)+e^(−c′√M)); the middle sum is geometric toward the top, not a factor log w. At each fixed size m, including the originally rounded products at size one, the normalized mean tends to zero by the finite-size reflection and fixed-mode equidistribution in ff4b0fe8… §3. Split at fixed M and take limits. This proves mean zero in the full limiting error, without a high-digit coupling of all lower nodes.

## 3. Parity and top levels

Let x_m=E (−1)^K_m. The exact modulo-four update at the same regular parent gives

    x_m = (1−x_(m/2)²)/2 + Re[φ_(m/2)(1/4)^2] + O(e^(−c m)).

Take the top half of the dyadic levels (e.g. m≥√w); both m→∞ and H/√m≥H/√w→∞ there, so all error terms tend uniformly to zero. The unperturbed map first enters [0,1/2] and is contractive in a fixed slightly larger neighborhood, giving the stationary even-minus-odd bias √2−1 after arbitrarily many such levels.

For any fixed h retain the top h levels and S=2^(h+2) starting counter residues; the smaller size m=w/2^h is supercritical, so §1 gives o(1) TV to high digits uniform conditional on the stationary lower parity. The 2^h subtrees are independent. This exactly reproduces the top-h transition experiment of 2362c35f…, and uses the physical regular grid event for these finitely many top nodes. The centered contributions below the highest h levels have L^r norms O(√r 2^(−h/2)) by bounded independent-at-one-level summation and a geometric sum, regardless of cross-level covariance; the mean was handled in §2. Send h→∞ after w→∞. The same level bound gives uniform moment integrability, so variance and kurtosis transfer. The fixed-p wrong-ulp result 1cd4feac… shows why the regime distinction is essential, not a harmless technicality.

## 4. Replay and limitations

Run python3 verify_pure_pairwise_rne_supercrossover_parity_law.py. It checks literal interval-image and 2-grid shift examples with irregular positive sibling values under the frozen-grid extension, and records actual scalar diagnostics over growing width with H much smaller than w. The discrepancy and moment bounds are analytic; the replay is not a simulation of the H/√w→∞ theorem. Nothing here resolves the critical profile with H/√w→λ∈(0,∞).
