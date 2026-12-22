# A deterministic end correction removes actual accumulation bias without extra paired products

Local B extension of a4001315… for the same natural-order, positive homogeneous IID stored mantissas and actual RNE FMA or separately-rounded-product update. All stochasticity is from the specified inputs, not operation randomness. The correction below is applied **after** the original arithmetic, using only the observed accumulator binade run lengths; it never changes the summation order or intermediate binades and uses no extra data-data products. It removes the systematic drift, not the Gaussian variance of the centered roundoff. No guarantee for adversarial input arrays or other exponent distributions is inferred.

## 1. Complete local drift expansion to every fixed order

Use the notation of a4001315…: a safe interior update on grid d dividing 1 has continuous exact mean `b(d)=d∫r(z/d) f(z)dz`, with periodic centered RNE sawtooth r and product density f(z)=ln z on [1,2], ln(4/z) on [2,4]. Its actual stored-lattice conditional mean differs by no more than O(1/H), uniformly both paths, as proved by the Riemann and lattice comparison. Let R_j be the successive mean-zero periodic primitives of r. Since r is odd, R_even is odd and R_even(0)=0. All breakpoints 1,2,4 align at phase zero. For any fixed K≥1,
```
      b(d)=Σ_{m=1}^K a_m d^(2m+2) + O_K(d^(2K+4)),
      a_m = (1−2^(−2m))² (1−2^(−2m−1)) B_(2m+2)
                  /[(2m)(2m+1)(2m+2)] ,
```
where B_j are Bernoulli numbers with B₄=−1/30, B₆=1/42 (B₁ convention irrelevant). In particular a₁=−7/10240, a₂>0, and the coefficients alternate.

To verify: integrate piecewise by parts, including the jumps of each regular derivative; for k derivative of f the jump term in the integral of r is ((-1)^{k+1} d^{k+1} R_{k+1}(0)sum_b[f^{(k)}]_b). The k=0 term vanishes by continuity, all odd k vanish by parity, and for k=2m≥2 the jump sum is (-(2m-1)! (1-2^{-2m})²), from breaks at 1,2,4. The Fourier sine series of the sawtooth and its 2m+1 primitives give `R_(2m+1)(0)=(1−2^(−2m−1)) B_(2m+2)/(2m+2)!`. Multiplying by d gives a_m. For the remainder integrate at least through k=2K+2 (which bounds the first omitted jump as O_K(d^(2K+4)) after multiplication), using the boundedness of each periodic primitive and bounded variation of the piecewise analytic remainder derivative. No infinite convergent Bernoulli series claimed (only finite asymptotic orders).

## 2. Bias hierarchy and changed precision threshold after K terms

For each original run, record the before-add grid d_l. Denote the pathwise K-term correction (C_K=sum_lsum_{m=1}^K a_m d_l^{2m+2}). In terms of the theorem's martingale increments M_l, under H/w→∞ actual error after subtracting C_K is
```
  (S_w−T_w)−C_K
     = Σ_l M_l + a_(K+1) Σ_l d_l^r
                 + O_K(w/H + w^(r+2)/H^(r+1)),     r=2K+4 .
```
The O(w/H) absorbs stored-lattice vs continuous conditional mean, parity effects and the risky bin transitions, exactly as in the main theorem. The remaining analytic error uses the next even-order term and Σ d_l^(r+2)≤O(w^(r+3)/H^(r+2)); the looser displayed (w^{r+2}/H^{r+1}) follows since w/H→0. The Gaussian martingale variance still (V_wasymp w³/H²). Thus the first unremoved drift changes the transition threshold to
```
            H ~ w^(1+1/(2(r−1))) = w^(1+1/(4K+6)).
```
Above it the corrected result is centered Gaussian; at it, the centered fluctuation plus a deterministic signed next-phase drift; below it but H≫w, next drift dominates (and its sign is ((-1)^{K+1})). For example removing just the negative d⁴ term leaves positive drift at the **11/10** precision-power transition, rather than 7/6. The deterministic phase coefficient uses
```
  Σ_l d_l^r ∼ (μ_H^r w^(r+1) / H^r)
           · [x − (1−1/(2^(r+1)−1))]/x^(r+1),
  x=μ_Hw/2^floor(log₂(μ_H w)).
```
This follows from the same weighted binade schedule comparison, since r is fixed. Replacement error is little-o of the next drift (bounded and concentration), and at or above the threshold its absolute effect is negligible on the Gaussian scale. Taking K=0 agrees with a4001315….

## 3. Nearly whole-range drift removal in sublinear setup

One can **remove the full continuous drift**, not just finitely many terms, with a tiny precomputed table shared over all homogeneous dots, even if H/w grows arbitrarily slowly. Let (	au=w^{1/2}/(H log(2w))) be the allowed per-stage absolute correction error, so wτ=o(√V_w). Use a known absolute bound |b(d)|≤C₀ d⁴ for d≤1 (uniform consequence of the first proven term). For dyadic d<d_*=(τ/C₀)^(1/4), set table value 0; each omitted bias is ≤τ. For larger d, compute b(d) to absolute error ≤τ by integrating the exact piecewise log density over its O(1/d) quantization cells. A uniformly correct construction splits at 1,2,4 and the dyadic midpoints, and uses the primitives
```
     ∫ ln z dz = z ln z−z,
     ∫ z ln z dz = (z²/2)ln z−z²/4,
```
and their (ln 4-ln z) counterparts. All operation arguments are in [1,4]. Approximating each log with sufficient O(log w)-bit absolute accuracy gives a rigorous total error bound by summing interval/cell errors; e.g. evaluate (2Σ_{j≥0}((z−1)/(z+1))^{2j+1}/(2j+1)) with |ratio|≤3/5, and use one explicit geometric tail guard plus enough precision for the polynomial number of terms. No numerical cancellation is trusted without the quantified absolute error tolerance. If H≫w^(7/6), the whole bias is already o(√V_w) and no setup is needed; operationally skip if (H≥w^{7/6}log(2w)). Otherwise p=O(log w), and the number of cells summed over the dyadic tables is O(1/d_*)=(	ilde O(w^{1/6})), since their counts form a geometric series and (H≤w^{7/6}log(2w)). Setup is thus sublinear in one dot and shared across all dots at the same parameters.

During the dot count time spent in each pre-add accumulator binade (monotone state implies O(log w) runs). Leave all computations unaltered, then subtract the sum of count × precomputed b(d). The table approximation induces (O(w	au)=o(\sqrt{V_w})) error; risky histories are still (O(w/H)) in correction discrepancy as in the original theorem. Using exact wide-enough dyadic coefficient arithmetic for this O(log w)-term correction, or any controlled approximation ≤O(w/H), and finally rounding the adjusted output once to p bits incurs only O(w/H)=o(√V_w). Correction magnitude is O(w⁵/H⁴)=o(w), so no exceptional scale is introduced. There are no additional paired data products, only per-step binade observation and O(log w) run-count arithmetic after the original dot. A guaranteed exact word implementation of the correction is a different model from an unrestricted p-bit-only arithmetic circuit; we do not claim the latter for precomputation. With this independent per-dot correction the original centered Gaussian/variance result is restored throughout H≫w.

The Bernoulli expansion itself is a piecewise Euler–Maclaurin calculation; the claim is not novelty for that quadrature tool or for generic compensated summation. The scope is a model-specific **statistical drift** correction derived from actual ties-even and a controlled discrete lattice approximation, not an absolute deterministic accuracy guarantee for arbitrary data.
