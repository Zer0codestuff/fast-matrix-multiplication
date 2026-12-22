# Actual final RNE error of homogeneous stored dots: uniform, periodic, and wrapped-Gaussian regimes

Local B consequence of the uniform lattice law e4a58549…. All lane mantissas are independent uniform integers in the p-bit binade, dot accumulated **exactly**, then rounded once to p bits with ties-even, ideal exponent range. This describes the deterministic rounding error of a random stored dot, not artificial independent stochastic rounding, rounding on each internal wire, or hardware timing. The generic high-resolution quantization principle is classical (see [Gray–Neuhoff, *Quantization*](https://www.3dcompression.com/-gray/q.pdf)); the point here is a justified simultaneous p,w limit from the exact growing binary lattice law, the output binade effects and the width crossover.

## 1. Balanced signs: exact RNE converges to uniform normalized error independent of the Gaussian macro

Use e4a58549… notation H=2^(p−1), W=Σ ε_l X_lY_l with balanced signs, Z=W/H², and `s=σ_H √w/H²` its exact standard deviation. For Z≠0 put
```
      j(Z)=floor(log₂|Z|),   Δ(Z)=2^j/H,
      T=Z/s,   R=(RN_p(Z)−Z)/Δ(Z);
```
put R=0 at Z=0. In the simultaneous limit p,w→∞ (no rate restriction), `(T,R)` converges jointly to `(G,V)`, G standard normal and V independent uniform on [−1/2,1/2]. The error in absolute units is not independent of |Z| because its ulp Δ(Z) changes between binades.

Proof. The lattice of T has spacing q=1/(σ_H√w). On a fixed compact standardized region |T|≤A, the uniform local theorem lets us replace the laws of lattice points by q φ(T) (φ standard Gaussian density) with total error O(A/√w), or O(A/w) with the balanced improvement. Outside that region both standardized tails are bounded by an absolute Gaussian envelope, using the bounded-variable Hoeffding estimate for the actual dot. It suffices to test bounded Lipschitz functions of (T,R), and can additionally remove |T|≤a>0 at an eventual mass cost O(a). The remaining compact region intersects O(log(A/a)+1) signed binade bands, uniformly in the binary phase of s.

On one such band with binade index j, in numerator units the RNE grid has integer spacing D_j=H·2^j; D_j is integral and tends uniformly to infinity on this compact region since 2^j≈s|T|. In standardized units the cell width is D_j q=2^j/(H s) ≤ A/H. Split into complete nearest-center cells, discarding at most two partial cells per band or cutoff. The discarded mass is O_A(1/H+q) per boundary. Inside each complete cell, standardized macro and Gaussian density vary by O_A(1/H); the D_j consecutive integer numerator points have residuals uniformly on their equally spaced subgrid of [−1/2,1/2], except for the RNE tie convention affecting at most one endpoint. The latter costs O(1/D_j) and does not change the Riemann limit. Thus summing cell averages gives the product of the Gaussian macro law and independent uniform residual. Negative bins use the same local spacing with sign-reversed residual; the uniform distribution is symmetric. Let a↓0,A↑∞ after the compact argument. This proof uses the **actual** lattice and its deterministic ties, not a phase-independence assumption.

## 2. First-order RMS including the dyadic binade modulation

For balanced signs the absolute error mean is exactly zero by symmetry and RNE oddness. The actual second moment, normalized to the dot variance, has
```
 H² E[(RN_p(Z)−Z)²]/s² = (1/12) F(s) + o(1),
 F(s) = E[(2^floor(log₂(s|G|))/s)²],      F(2s)=F(s).
```
This follows by the same uniform-in-bin-phase argument applied to `(2^j/s)²R²`, on complete cells within each bin. It is not justified by multiplying two independent absolute quantities. On the tails the actual integrand is bounded by T²/4, since 2^j≤|Z| and |R|≤1/2; standardized bounded-variable Gaussian tails give uniform integrability. Near zero that same bound controls the cutoff. The Gaussian expression is uniformly similarly integrable, so the o(1) holds even if the binary phase of s varies with p,w.

Explicitly with s=2^θ its absolutely convergent Fourier series is
```
 F(2^θ)=Σ_{k∈Z} [ (3/4)/(2 ln 2+2π i k) ]
          · [ 2^(1+π i k/ln 2) Γ(3/2+π i k/ln 2)/√π ] e^(2π i k θ).
```
Use (F(s)=E[G²·2^{-2\{\log₂(s|G|)\}}]), the Fourier coefficients of (2^{-2\{u\}}), and the elementary normal absolute moments. Justify interchange by first taking Cesàro sums of the bounded piecewise continuous periodic function, bounded convergence away from its jump (Gaussian |G| is continuous), and absolute convergence of the resulting coefficients from exponential Gamma decay. The period-average coefficient is 3/(8 ln 2). It is genuinely nonconstant because the first Gamma coefficient is nonzero. Moreover `|Γ(3/2+i t)|/√π=√((1/4+t²)/cosh(π t))`, so the sum of all nonzero harmonic magnitudes is <0.0031 (bound t_k=π|k|/ln2 between 4.5|k| and 4.6|k|, cosh x≥e^x/2 and sum the resulting geometric tail). This weak dyadic phase modulation replaces a universal absolute “uniform noise with one fixed ulp” variance.

## 3. Positive dots: the transition at w of order H²

For all positive signs put `m=μ_H w/H²`, s as above, and (T=(Z-m)/s). The standardized exact stored positive dot tends to a standard Gaussian by the same local limit. Suppose m lies in binade j, define `Δ=2^j/H`, and assume m's distance to **both** binade boundaries is s times a quantity tending to infinity. Thus with probability tending to one the dot remains inside the single bin associated with m; this condition is explicit because the mean can otherwise approach a binade boundary. As (m=Θ(w)) and (s=Θ(√w)), (a=s/Δ=Θ(H/√w)).

- If `a→∞` (equivalently `w=o(H²)`), the same cell-grid argument gives joint independent normal macro and uniform (R=(RN_p(Z)-Z)/Δ) phase. On the high-probability bin the actual Δ is also the fixed Δ. To obtain second moment (E[(RN_p(Z)-Z)²]/Δ²→1/12), the off-bin term is uniformly negligible since deterministically Z and m both lie in [w,4w], so their ulps have a bounded ratio even on the off-bin exception.
- If `a→a₀∈(0,∞)` along a subsequence and `u={m/Δ}→u₀` modulo 1, the **actual** limit is instead
```
       (T,R) → (G, Q(u₀+a₀G)−(u₀+a₀G)),
```
where Q rounds to the nearest integer, at half-integers arbitrarily (the continuous limit hits those with probability zero). An integer part of m/Δ can affect p-bit even parity at a tie, but not off tie, so cannot change the limit. The limit residual remains a deterministic function of the normal macro and is not independent. In particular its marginal is a signed reflection of a wrapped normal on one unit cell, with kth circular Fourier moment e^(−2π i k u₀) e^(−2π² k² a₀²); the first moment on the circle is nonzero for finite a₀. Thus width of order H² has an actual nonuniform precision crossover, not a heuristic discrete approximation to uniform phase. The result follows from the CLT and the continuous mapping theorem away from its countable discontinuities.
- If `a→0` and u tends to a value not exactly half-integral, the final normalized residual converges in probability to a deterministic phase (Q(u₀)-u₀). At the exact half-phase boundary the sign of the vanishing centered fluctuations can matter; no single value asserted there without a rate for u−1/2.

No claim for crossing binade mean on the crossover or for internal FMA/no-FMA rounding. The earlier finite lattice tie rates and the new final-quantization distributions are separate from approximate factor-two APSP equivalences and from matrix multiplication rank.

## 4. Boundary transition, attainable phases, and explicit limiting moments

The high-resolution positive phase limit requires no interior-binade hypothesis if the residual is normalized by its **local** ulp Δ(Z). On compact centered standardized ranges, all relevant cell widths are O(√w/H) in standard deviations, regardless of crossings. Split at the actual binade boundary and apply the same complete-cell argument on both sides (discard the at most constant number of partial cells). The interior hypothesis in §3 only lets one use a fixed Δ for the whole limit and identify the physical RMS without the local-bin adjustment.

At the crossover a boundary is also tractable. Suppose a binade boundary B is such that `(m−B)/s→z₀` finite and `a₊=s/(B/H)→a₀∈(0,∞)`. No other boundary is within O(s) of B because B/s≈H. Then for standardized T the local-ulps normalized joint residual is
```
 (T,R_local) → (G, Q(a(G+z₀))−a(G+z₀)),
       a=2a₀ if G+z₀<0, and a=a₀ if G+z₀>0.
```
Both adjacent grids are rooted at the same representable value B, and the spacing below is half the spacing above. For a point below B, the nearest value above B cannot beat B itself, so the lower grid's nearest rule (including B) gives exactly the rule on that half-line; likewise above. Continuous mapping away from the single boundary and the countably many half-step locations proves the claim. If using the upper Δ=B/H on **both** sides, halve the displayed residual below the boundary. If the two scales shrink in standardized units, the high-resolution argument applies instead; if a₊→0 with z₀ finite, both residuals tend to zero in probability because B is a common cell center.

The interior crossover phases are attainable, not merely subsequential notation: fix λ>0 with (9/4)λ not a power of two and take w≈λH². Then j=2 log₂H+floor(log₂((9/4)λ)) for all sufficiently large H away from the boundary, and a tends to a strictly positive constant. Varying w by O(H) leaves λ and a unchanged asymptotically but advances m/Δ by increments Θ(1/H); a sufficiently large constant times H consecutive w span any desired fractional phase u₀ up to o(1). Restricting to even w changes only this constant. Here no cancellation is needed to show that actual deterministic final rounding at w≈H² is not uniform.

In the interior wrapped-Gaussian limit write ρ(x)=Q(x)−x. Its moments have absolutely convergent series for every a>0 (a=u-independent scale):
```
 E[ρ(u+aG)]   = Σ_{k≥1} (−1)^k/(π k) · sin(2π k u) exp(−2π² k² a²),
 E[ρ(u+aG)^2] = 1/12 + Σ_{k≥1} (−1)^k/(π² k²) · cos(2π k u) exp(−2π² k² a²).
```
These follow from the centered sawtooth and its squared Fourier series on [−1/2,1/2], convolved with the Gaussian. Thus actual final RNE can have nonzero limiting **bias in ulps** on an unbalanced positive dot at crossover, with no change in stochastic model (rounding stays deterministic). The balanced signed dot has exactly zero bias by symmetry. Weak convergence also gives convergence of these moments since the local residual stays bounded; for fixed Δ the off-bin ratio is uniformly bounded as before.

## 5. Reproduction

Run `python3 verify_homogeneous_actual_rne_phase_transition.py`. Integer polynomial powers produce the exact law of W, and normalized errors are collected by integer guard and ties-even logic before comparing with Gaussian diagnostic formulas. As one finite illustration, p=4,w=88 positive with negligible probability of leaving its mean bin has exact mean error −0.02366651 ulps and wrapped-Gaussian comparison −0.02284527, not zero; second moment 0.08916566 vs 0.08975941. Balanced p=6,w=12 has standardized exact second 0.04533943 and Gaussian diagnostic 0.04528352. These finite fixtures are not inference of asymptotic constants or hardware tests.
