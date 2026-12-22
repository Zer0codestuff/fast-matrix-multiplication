# Natural left-to-right RNE dot: Gaussian fluctuation, dyadic variance, and a negative bias transition

Local B numerical theorem, distinct from **terminal-only** quarter-circle 74328428…. Here every step really uses the same p-bit round-to-nearest-even arithmetic. Inputs are independent stored uniformly distributed positive mantissas in a common binade (after binary normalization). There is no independent rounding error assumption, no stochastic rounding, no higher-precision accumulator, and no fabricated baseline. The same asymptotic holds for actual FMA updates and separately rounded multiplication followed by an RNE addition. It does not concern a fast algebraic factorization or arbitrary product orders/scales.

## 1. Statement

Let H=2^(p−1), w→∞, H/w→∞. At a fixed selected dot take independent X_l,Y_l uniform integers in [H,2H), exact incoming products P_l=X_lY_l/H² ∈[1,4). Put μ_H=E P_l and T_l=Σ_{k≤l}P_k. Starting S₀=0, compute either
```
   FMA:       S_l = RN_p(S_{l−1}+P_l),
   separated: S_l = RN_p(S_{l−1}+RN_p(P_l)).
```
These are ideal normalized binary with arbitrary finite exponents and ties-even. Define actual error E_w=S_w−T_w. Let
```
   j_* = floor(log₂(μ_H w)),     x= μ_H w/2^j_* ∈[1,2),
   d_l^0=2^floor(log₂(μ_H l))/H,
   V_w=(1/12) Σ(d_l^0)²
      = [ μ_H² w³/(12 H²) ][ (x−6/7)/x³ ] (1+o(1)),
   B_w=−(7/10240) Σ(d_l^0)^4
      = −[ 7 μ_H⁴ w⁵/(10240 H⁴) ][ (x−30/31)/x⁵ ] (1+o(1)).
```
Both phase factors are bounded away from zero and periodic through x∈[1,2) (endpoints match).

- If (H≫ w^{7/6}), (E_w/\sqrt{V_w}\) converges to standard normal and (E[E_w²]∼V_w).
- If (H\asymp w^{7/6}), ((E_w-B_w)/\sqrt{V_w}\) converges to standard normal and (E[E_w²]=V_w+B_w²+o(V_w)). The mean is (B_w+o(\sqrt{V_w})); this generally yields nonzero negative normal drift on scale \sqrt{V_w}, depending on binary phase and the precision-width ratio.
- If (w≪H≪w^{7/6}), then (E_w/B_w→1) in probability and in L²; the deterministic final roundoff is bias-dominated even though the input mantissas are all independent. This is a true positive-data bias effect, not a stochastic assumption or a tie-only construction.
- Throughout (H/w→∞), a **pathwise computable** centering using the pre-add accumulator binade (defined in §4) recovers a unit Gaussian fluctuation on scale \sqrt{V_w}. It does not require the exact unrounded dot.

For any fixed finite choice of selected edges on iid matrix mantissas, normalized **centered error** limits are independent Gaussians even for edges sharing a row/column. The exact dot macros retain the correlated Gaussian covariance from 421335c9…, but are asymptotically independent of these centered errors. This joint claim is finite-dimensional, not joint independence of all outputs.

## 2. A one-step deterministic RNE law on a binade

Let the pre-add rounded accumulator S lie in a binade of ulp d=2^j/H and far enough from the upper boundary that adding any P∈[1,4] stays within that grid including its representable endpoint. S is an integer multiple of d. On this grid add-round error in d units is the sawtooth r(P/d)=Q(P/d)−P/d with nearest integer Q, except ties may use the opposite parity according to S. In continuous integrals the ties have zero mass. On a lattice they do not have zero mass, but choosing either endpoint at each jump keeps the same O(1/d) total-variation bound over P∈[1,4] for r and r². The parity switch is thus accounted for, not assumed negligible without a bound.

Compare the exact discrete input averages of (r(XY/(H²d))), of its square, and also of (XY/H²) times r, to the continuous averages with independent U,V uniform on [1,2]. Conditional on Y or V, the function of X/H or U traverses O(1/d) teeth over a bounded interval, so Riemann replacement on H uniform lattice positions has error O(1/(Hd)). Replace each input successively for the joint law. A single conditional replacement gives the same error when the other input mantissa is fixed. Conditional only on one mantissa, the continuous product is uniform on an interval of length in [1,2], whose full cells average zero and 1/12 respectively; its incomplete cells cost O(d). Thus, uniformly in the fixed other mantissa, the conditional normalized mean and product-weighted mean are O(1/(Hd)+d), and normalized second moment is (1/12+O(1/(Hd)+d)). For the weighted mean include one Lipschitz factor P, which changes by O(d) over a complete cell.

In the separated path, (|RN_p(P)-P|≤C/H), so normalized displacement is O(1/(Hd)). Away from midpoint neighborhoods of width C/H the same rounding cell is used; across a midpoint the residual changes by at most O(1) ulps. With one mantissa fixed, each of O(1/d) midpoint neighborhoods hits O(1) of the H lattice values of the other mantissa because product step is Θ(1/H). This costs O(1/(Hd)), including ties. Accounting also for the direct product error, all mean and second-moment comparisons above remain valid. No FMA is being simulated in the separated path.

Define the continuous additive bias for a grid size d by
```
       b(d) = d ∫ r(z/d) f(z) dz,
       f(z)=ln z on [1,2], ln(4/z) on [2,4], 0 otherwise.
```
The preceding replacement gives
`E[δ_l|history]=b(d)+O(1/H)` on good histories, where δ_l is the actual **total** one-step error (S_l-S_{l−1}-P_l) in either path. This formula is unconditional over the two independent new mantissas; f is the exact density of the continuous product used only for the Riemann comparison.

### Exact negative coefficient

On a dyadic grid with d≤1, the three density breakpoints 1,2,4 all have phase zero. Take successive mean-zero periodic primitives R₁,R₂,R₃ of the centered unit sawtooth r (r(x)=−x for −1/2<x<1/2). Parity gives R₂ odd, so R₂(0)=0. Using its sine series (r(x)=Σ_{k≥1}(-1)^k\sin(2πkx)/(π k)) away from jumps, the smooth third primitive has
```
        R₃(0)= Σ_{k≥1} (-1)^k/(8π⁴ k⁴)=−7/5760.
```
Integrate twice by parts across the piecewise smooth density extended by zero. The first-derivative jump atoms are killed because d divides each breakpoint and R₂(0)=0. Integrate the remaining regular second-derivative term one more time. The jumps of the regular f″ at 1,2,4 are respectively −1, 1/2, −1/16, summing to (J=−9/16). The derivative f‴ away from the breakpoints has bounded total variation; its integral against mean-zero R₃(z/d) is O(d) using another bounded periodic primitive. Thus
```
       ∫ r(z/d) f(z) dz = −d³ R₃(0) J + O(d⁴),
       b(d) = −7 d⁴/10240 + O(d⁵).
```
The leading sign is negative. The p-bit lattice/parity and separately rounded product affect the local mean by at most O(1/H), not by an uncontrolled continuum error. This term sums to o(√V_w) below.

## 3. Natural binade transitions, quadratic variation and joint fluctuations

Deterministically (S_l=O(l)) by the usual relative-rounding bound and H≫w; one may bound it by (4l(1+O(1/H))^l≤8l). Every increment is at least 1−O(w/H)>1/2, even with separate rounding, and (|S_l-T_l|≤C l²/H) by summing the local upper error (C(l+1)/H). Thus the pre-add binade d_l is Θ(l/H) for l≥2 (take any O(1/H) convention at l=1). A history is “risky” when the current accumulator is within 5 of its next power-of-two boundary, or at the very beginning; otherwise every possible next product lies within the valid fixed binade grid. The process is increasing by ≥1/2, so visits at most a constant number of risky histories per binade. Weighted sums over risky histories satisfy (sum l^q=O_q(w^q)) for q>0 by the geometric binade lengths and S_l≥l/2. Hence their total contribution to the conditional mean bound is O(w/H) and to variance is O(w²/H²). No assumption is made that crossing errors have mean zero.

Hoeffding on the true independent bounded products gives with probability 1−o(1) the simultaneous bound (T_l−μ_H l=O(\sqrt{l\log w})). Combining (S_l−T_l=O(l²/H)), an actual/nominal binade mismatch at time l requires μ_H l to be within (C(\sqrt{l\log w}+l²/H+1)) of some power of two. For l below a sufficiently large multiple of log w just count all; for other l the relevant power and l are comparable under H≫w. Sum the window sizes geometrically over binades, obtaining O(√(w log w)+w²/H+log w)=o(w) mismatches. Therefore sums of d_l² and d_l⁴ have the same first-order nominal values. The exact sums of the bin widths by counting each integer interval incur O(w²) and O(w⁴) numerator end effects, respectively. Their leading geometric sums are (2^{3j_*}(1/7+x−1)/μ_H) and (2^{5j_*}(1/31+x−1)/μ_H), giving the two phase factors in §1. Ratios are bounded deterministically (all d_l=O(l/H)), so the same relative discrepancies hold in L².

Let (A_l=E[δ_l|\mathcal F_{l−1}]) and (M_l=δ_l-A_l). The centered martingale increments obey |M_l|≤C l/H and hence maximum normalized size O(1/√w). Their conditional variances on good histories are (d_l²(1/12+O(1/l+l/H))) by §2. Sum the errors, add the O(w²/H²) risky contribution and binade comparison, to get predictable quadratic variation (sum E[M_l²|\mathcal F_{l−1}]/V_w→1) in probability, also in mean by deterministic boundedness. The martingale CLT (e.g. [Brown 1971](https://doi.org/10.1214/aoms/1177693494)) gives the stated Gaussian fluctuation and its second moment. Bounded maximum increment verifies the Lindeberg condition directly.

For finitely many distinct edges, if they share an operand, condition at that lane on the common input mantissa. The other new input factors are then independent; conditional normalized means are uniformly O(1/l+l/H), including separated product rounding as above. Thus good-history cross conditional covariance, in absolute output units, is O(d_l(e)d_l(f) (1/l+l/H)²); nonoverlapping edges are independent given history. The sum divided by V_w vanishes, and risky histories in either chosen coordinate contribute little by the same weighted count. To join the exact dot macro, cross-covariance with a centered current product is O(d_l(1/l+l/H)) on good histories: for a shared operand use the uniform fixed-other mean and bounded product, for the same edge use the product-weighted one-dimensional Riemann estimate in §2. The sum divided by (sqrt{w V_w}) vanishes. The exact-product covariance block is the usual Gaussian matrix for shared operands, and Cramér–Wold with the same martingale Lindeberg check gives its asymptotic independence from independent centered rounding coordinates. This is a fixed-dimensional conclusion.

## 4. Correct drift centering and transition

Define (widehat B_w=sum_l b(d_l)) from the **pre-add accumulator binades** of the computed path (omit l=1 or assign its O(1/H) contribution arbitrarily). It is a pathwise scalar depending only on those binades. On good histories the conditional mean differs from b(d_l) by O(1/H); on the O(log w) risky histories the summed absolute errors of this substitution are O(w/H) by the weighted count. Thus
```
       E_w = Σ M_l + 𝑩̂_w + O(w/H)
```
pathwise, and the final O(w/H) is little-o of √V_w regardless of H≫w. This gives the centered CLT throughout that range. The pathwise b(d) is an exactly defined continuum integral of a known density, not an oracle for the unrounded dot; it can also be approximated as a function of binades.

For the uncentered law,
```
       𝑩̂_w = −(7/10240)Σ d_l⁴ + O(w⁶/H⁵).
```
If H≳w^(7/6), the latter error is o(√V_w); the binade-replacement discrepancy is also o(√V_w), since Σ(d_l^0)^4=O(√V_w) and the ratios converge in L². This gives both central and drifted cases and the stated second moments (orthogonality of the martingale increments, mean zero, bounded L² remainders). If w≪H≪w^(7/6), the martingale standard deviation is o(|B_w|), the expansion's relative error O(w/H) vanishes, and the d_l⁴ sum ratio tends to one in L². The actual error is therefore relatively equal to its negative deterministic drift. The exponent 7/6 follows from comparing w⁵/H⁴ with w^(3/2)/H; it is not guessed from a per-step independent-noise model.

Classical numerical background: [Kaneko–Liu, *On Local Roundoff Errors in Floating-Point Arithmetic*](https://research.ibm.com/publications/on-local-roundoff-errors-in-floating-point-arithmetic) studies local error statistics, and [Higham–Mary 2019](https://doi.org/10.1137/18M1226312) gives probabilistic analyses with assumptions on rounding errors; [Connolly–Higham–Mary](https://doi.org/10.1137/20M1334796) proves mean properties for **stochastic** rounding. None is used to assume zero-mean actual RNE. We did not find a primary previous result for this signed drift coefficient and p,w transition on the specified stored-law, exact natural-order dot. No assertion for signed summation with large cancellations, variable exponent bins, underflow, vector hardware, or algebraic FMM factorization.

## 5. Reproduction

Run `OPENBLAS_NUM_THREADS=1 python3 verify_actual_left_to_right_dot_rne.py`. The continuous drift check uses 68-digit integration on its exact dyadic rounding cells; b(d)/d⁴ at d=2^−10 is −0.00068359358889, tending to analytic −7/10240. Four finite lattice controls compare exact stored FMA-style and separate-product local means and normalized second moments across 4,473,856 input pairs (both accumulator-grid parity phases); they may differ greatly from the especially small continuum drift at finite p, as the proof permits. 2,064,384 actual-integer simulated update positions in each path check the finite variance diagnostics; e.g. p18,w2048 FMA variance 0.9882× nominal and separated 0.9897×. The simulations are **not** evidence measuring the tiny drift or validating the bias-dominated regime at those modest widths. Its asymptotic coefficient and transition follow from the analytic lattice approximation, explicit primitives and martingale proof. No elapsed hardware times reported.
