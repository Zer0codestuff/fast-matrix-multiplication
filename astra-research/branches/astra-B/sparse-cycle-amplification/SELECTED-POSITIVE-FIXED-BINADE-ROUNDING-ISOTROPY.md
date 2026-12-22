# Exponential decorrelation of actual fixed-binade final rounding, before the width crossover

Local B refinement to 47019d6b… (overlapping output covariance) and 655ee27a… (single-output crossover). In a homogeneous positive stored matrix product, when the mean is well inside one binade and width is suitably below H², **actual deterministic final RNE** has nearly diagonal covariance even for any-size selected output sets. No claim for inner arithmetic on a chosen FMM tape, an actual stochastic rounding mechanism, or global independent phases at arbitrarily dimension.

## 1. Setting and conclusion

H=2^(p−1), w active lanes all positive and of a common binary product scale; normalized outputs Z_e=W_e/H² with integer W_e=Σ_l X_il Y_lj, independently uniform stored integer mantissas in [H,2H) at each distinct input cell. Thus the mean (m=w μ_H/H²) is the same at every selected output. Let j=floor(log₂ m) and assume the distance of m to both binade boundaries is ≥γw with fixed γ>0. Put Δ=2^j/H and D=H2^j=Θ(Hw). The actual terminal normalized error is (R_e=(RN_p(Z_e)-Z_e)/Δ).

For every edge and every distinct pair, uniformly over topology,
```
   | E R_e | ≤ Cη,
   Var(R_e) = (D²+2)/(12D²) + O(η),
   |Cov(R_e,R_f)| ≤ Cη               (and =0 if disjoint),
   η = (1+ln(2D))² exp(−c min(w,H²/w)) + C exp(−c_γ w).
```
Constants absolute except the stated margin dependence. The first term is useful before the crossover; at w of order H² it does **not** go to zero, consistent with the proved positive shared-edge limiting covariance there. For any fixed d edges, the corresponding fixed-grid residues have total variation distance ≤(2D)^d·exp(−c_d min(w,H²/w)) from independent uniforms on their residue groups. The covariance estimate is much more useful than trying to extend that total-variation bound to a growing d.

For arbitrary real coefficients t_e, let Λ=max over edges of the number of other selected edges sharing an endpoint (at most Δ_L+Δ_R−2, using graph degrees). Then
```
  |Var(Σ t_e R_e)−(D²+2)/(12D²) Σ t_e²|
       ≤ C η (1+Λ) Σ t_e².
```
Thus even for many selected entries, all weighted deterministic-final-roundoff variances are asymptotically isotropic when η(1+Λ)→0. This needs no full-dimensional Haar or total variation; a sum may have a separate mean term bounded from the individual means. The absolute terminal covariance is Δ² times this normalized covariance because the mean binade and margins are common.

## 2. Exact surrogate residual table and Fourier coefficients

Use the surrogate grid that rounds every integer numerator W to a nearest multiple of D, ties-even on the integer multiple, whether output lies in the mean bin or not. Its normalized residual
`q_D(W)=(D·RN_even(W/D)−W)/D`
is exactly periodic mod **2D**; the period is not D at the ties. D is an even power of two in this setting. On the cyclic group of 2D positions its mean is zero by symmetry; each magnitude r/D for 1≤r<D/2 occurs four times, zero occurs twice, and 1/2 occurs twice. Summing r² gives second moment ((D²+2)/(12D²)). Both q_D and q_D² have bounded total variation on the cyclic ordering, including the jumps at the tie positions. Discrete summation by parts therefore gives each nonzero Fourier coefficient bound (C/min(k,2D-k)), and Fourier ℓ¹ norm O(1+ln(2D)). No generic additive rounding noise is assumed.

For d fixed chosen edges, let Φ(θ) be their single-lane joint characteristic function in integer numerator units. The same conditioned geometric-sum gap proof as 47019d6b… gives |Φ(θ)|≤ρ_d<1 when at least one frequency has distance from the integers≥κ_d/H². In the complementary central region covariance nondegeneracy and the quadratic bound on (1-cos) imply (|Φ(θ)|≤exp[-c_d H^4|θ|²]). In detail apply (1-|Φ|²=E[1-cos(2π θ·(U-U'))]) to independent lane vectors, then the lower eigenvalue of covariance from the v²I term. The same normalized sign assumptions are not needed for this estimate, only the stated input distribution and common scale.

Every nontrivial frequency of the residues mod 2D has one coordinate at distance ≥1/(2D). Taking w independent lanes gives
```
     |Φ(θ)|^w ≤ exp[−c_d min(w,wH⁴/D²)]
               ≤ exp[−c'_d min(w,H²/w)].
```
The second uses D=Θ(Hw). Compare exact expectations of q_D, q_D², and q_D(W_e)q_D(W_f) with expectations under uniform independent residues by finite Fourier inversion. Their nonconstant parts are bounded by the displayed characteristic estimate times O(ln D) or its square. This proves exponentially small deviations in the surrogate moments. General fixed-d residue TV follows by summing all nontrivial coefficients in the finite Fourier inversion and then summing pointwise errors (factor ≤(2D)^d). No continuous quantization approximations are needed.

## 3. Actual vs surrogate and graph-weighted covariance

Inside the common predicted binade the surrogate has exactly the same spacing and tie parity as true p-bit RNE, including the representable next power of two. Hoeffding on the contributions in [1,4) and the interior margin gives probability ≤C exp(−c_γ w) of a selected dot leaving the mean binade. The absolute residual difference normalized to Δ is bounded uniformly because every realized Z lies in [w,4w), so all relevant true ulps differ from the mean one by at most a constant factor. The same bound with a union over two edges gives the correction for mixed second moments. Disjoint edges depend on disjoint input variables and are independent exactly. With d=1,2 the previous constants are independent of total graph size. Apply (2|t_e t_f|≤t_e²+t_f²) over sharing unordered pairs to get the graph-weighted variance bound. This proof includes deterministic even ties explicitly and does not rely on receiver rounding having a period-D sawtooth at those points.

## 4. A genuinely wide heterogeneous extension: one lattice subgroup protects phase against arbitrary independent tails

The actual rounding distribution need not be homogeneous. Consider one dot with fixed predicted binade ulp Δ, and select before sampling a nonempty group of n independent products sharing exact binade scale (lambda), so its contribution is (h U) with (h=lambda/H²) and (U) the integer sum of n products of independent uniform stored mantissas in [H,2H) (fixed lane signs allowed). Condition on all other lanes, leaving an **arbitrary offset T**, possibly of huge dyadic denominator. Suppose (M=2Δ/h) is a positive integer (for binary scales this is automatic once h≤2Δ). Let (P_mathrm{off}) be the actual probability of leaving the predicted binade and assume the true normalized terminal error remains uniformly bounded on the off-bin event, or explicitly charge its first/second moments there.

The surrogate error ρ_Δ(hU+T) in ulps is a function of U mod M with uniformly bounded cyclic total variation even for a fractional tail phase T: one full period walks through **two** output ulps. On uniform U mod M the first moment is O(1/M), and the second is (1/12+O(1/M)), uniformly T, by quadrature of the periodic centered sawtooth and its square (at most a constant number of discontinuity/tie cells; total variation bounded). All nonconstant Fourier modes damp by
```
         exp[−c min(n, n H⁴/M²)].
```
Indeed the chosen integer lattice sum has frequency spacing 1/M, and the same central-vs-minor characteristic bound applies to each signed product. Summing the O(log(2+M)) absolute Fourier norm yields
```
 |mean| + |second moment−1/12|
       ≤ C/M + C log(2+M) exp[−c min(n,nH⁴/M²)] + O(P_off).
```
An output with near-zero or excessive values outside the predicted binade should use the explicitly weighted off-bin moments rather than this O(P_off) shorthand if the normalized errors are unbounded. The upper is uniform over all conditioned offsets. Here nH⁴/M² is within constant factors of the subgroup's exact unrounded variance divided by Δ², so it is naturally a width-vs-ulp parameter, not the global exponent span.

For a pair of edges, select the **same fixed group of n lane indices** with one constant binade product scale on that group for each edge (the two scales may differ), and use M₁,M₂ from their predicted ulps. The joint integer products over those indices have the same shared-operand frequency gap and central covariance bound as before. Outside the zero frequency, the smallest nonzero frequency is ≥1/max(M₁,M₂). Condition jointly on the other lanes, possibly introducing correlated and highly heterogeneous offsets. The independent residue ideal has two means of magnitudes O(1/M₁), O(1/M₂), so both conditional mixed moment and resulting unconditional covariance are bounded by
```
 C/(M₁ M₂)
 + C log(2+M₁) log(2+M₂) exp[−c min(n,nH⁴/max(M₁,M₂)²)]
 + (off-bin corrections).
```
This uses the sum of absolute Fourier coefficients of each one-dimensional table, not a local limit for the full heterogeneous input. It applies for signed tails whenever the off-bin correction and predicted scale assumptions hold. No data-dependent subset is chosen; otherwise conditioning could destroy the required fresh mantissa independence.

Example where the distinction matters: append a single extremely tiny positive product of the preceding dyadic-tail note. It can eliminate all exact midpoint atoms in the actual positive dot (fractional numerator shift), while leaving the second-moment/phase conclusions of a well-mixed homogeneous subgroup essentially unchanged. Exact ties, near ties, and terminal mean-square error should therefore not be treated as interchangeable phenomena.

## 5. Replay and mean-square variant

Run `python3 verify_selected_fixed_binade_rounding_isotropy.py`. It checks 32,764 exact entries of ties-even residual tables (including a genuine difference at shift D for a halfway entry) and exact convolution moments for fixed-grid vs real p-bit rounding in seven cases. E.g. p=5,w=24 gives fixed-grid second 0.083333969116325 vs its uniform lattice prediction 0.083333969116211; actual 0.083337249941458 reflects small but nonzero off-bin mass. By contrast p=4,w=88 lies at crossover and has meaningful nonuniformity even with negligible off-bin mass. The exponential bounds and two-edge covariance result are analytic; the finite values are not performance estimates.

If desired the weighted second moment about zero, rather than its variance, incurs one extra error bound (O(Eeta²)sum_e t_e²) by the earlier mean bound and Cauchy–Schwarz. This separates small individual means from their potentially coherent contribution to a long weighted sum.
