# A fractional dyadic tail moves every possible exact tie to one binade

Local B consequence of the sharp homogeneous, conditional and width-two tie results. A genuinely nonzero below-grid contribution can eliminate essentially all **exact** ties while leaving values arbitrarily close to their original midpoints. This is a theorem for exact stored dots and a final normalized p-bit RNE operation, not a practical proposal to perturb an answer or a bound on near-midpoint certification work.

## 1. Exact deterministic criterion

Let H=2^(p−1). Suppose the high part of a dot is W/H² for integer W, and the remaining contribution is τ/H² (τ dyadic). If τ is nonintegral with reduced denominator 2^g (g≥1), write τ=n+f with n∈Z and f∈(0,1). Then v₂(W+τ)=−g for **every** integer W. For Z=(W+τ)/H², an exact p-bit midpoint within signed binade j has numerator W+τ of valuation p−2+j. Therefore every possible exact tie after this perturbation is in the **one** binade j=−p+2−g. Equivalently a tie occurs exactly if
```
         2^(p−g) ≤ |W+τ| < 2^(p−g+1).
```
Sufficiency follows because the required valuation is then automatic, so W+τ is an odd multiple of the corresponding half-step. No tie at zero is included.

If g≤p, the two absolute-value intervals each have integral length 2^(p−g); since f≠0, each interval contains exactly that many choices of W. Thus the exact number of admissible values is 2^(p−g+1) independently of f. If g>p, the interval length is below one and the candidate lies among W=−n or W=−n−1. More explicitly, writing L=2^(p−g), these candidates require respectively f∈[L,2L) or 1−f∈[L,2L); for reduced g>p they cannot both qualify (the only possible common endpoint would require f=1/2). No other integer is eligible. Endpoints of the intervals themselves are handled by the p-bit binade rather than tie parity. If τ is integral, there is no such relocation; midpoint membership is the usual test on integer W+τ.

## 2. Add a single independent low-scale lane to a balanced homogeneous dot

Take W as in e4a58549… with balanced ± signs and w independent homogeneous products, and τ=2^−G UV with independent uniform U,V∈[H,2H)∩Z, independent of W. Let G≥3p. Then τ>0, τ<1/4, and its reduced denominator parameter g=G−v₂(UV)≥p+2. In §1 the possible negative candidate would require 1−τ<2L≤1/2, impossible; the only possible tie is at W=0. At W=0 the output is (2^{-G}UV/H²), which is a midpoint iff the unshifted single positive product UV/H² is a midpoint, since binary scaling preserves the normalized p-bit midpoint grid. Therefore there is an **exact factorization for every such G**:
```
 P(final dot exact tie)
       = P(W=0) · P(single positive product exact tie).
```
The balanced local limit and da66ee17… together give, as p,w→∞,
```
       ~ (ln 2) p 2^−p /(σ_H √(2π w)).
```
The original homogeneous balanced tie rate was ∼ (2H(p+\tfrac12\log₂w)/(σ_H√(2πw))). The extra tiny independent lane suppresses its exact midpoint atom by asymptotic factor ((\ln2) p/[4H²(p+\tfrac12\log₂ w)]). This need not mean certified floating arithmetic becomes easier: at any previous exact tie, the new value is within τ/H² < 4·2^−G of that original midpoint, and its correct RNE answer can change from a tie-down to the neighboring upper value.

For any independent fractional τ with |τ|=O(H²), the same balanced local limit makes this a fully conditional sharp law. If reduced g≤p, uniformly in the offset, the admissible W values are O(H²) away from zero, so
```
 P(tie | τ) = 2^(p−g+1)/(σ_H√(2π w)) · [1+O(1/w)].
```
Use the balanced O(1/(H²w^(3/2))) local error and exp(−O(1/w)) density variation. If g>p, multiply the same leading Gaussian density by the deterministic candidate count (zero or one). This is only an exact-tie law; probability in an interval of width larger than the displacement does not follow by the same valuation argument.

## 3. Positive homogeneous dot at arbitrary gap: exact binary divisibility factor

For W the sum of w homogeneous positive products, append the same independent low-scale lane. Every p-bit midpoint in the possible output region has **integral** numerator W+τ (the output scaled by H²), since all outputs are ≥1 and H even. Thus a tie is impossible unless 2^G|UV. In particular for G≥2p−1 the probability is exactly zero regardless of w. For 0≤G≤2p−2 the divisibility probability is exactly
```
 P(2^G | UV) = (1+G/2)2^−G,        G≤p−1,
             = (p−G/2)2^−G,        p−1≤G≤2p−2.
```
Each valuation has geometric tail 2^−r up to r=p−1, with the endpoint mass 2^−(p−1); summing over the first valuation gives the formula (both meet at p−1). Conditioned on divisibility, τ is an integer O(H²), independent of W. The positive local limit and spacing proof yield conditional tie rate Θ(1/(H w)) uniformly over such offsets for w sufficiently large with w≤c₀H². If √w/H→0 and the unperturbed mean lies a growing number of standard deviations from the nearest binade boundary, the leading term is 1/(H2^j) on that mean binade, uniformly for τ (it shifts mean by at most O(1/√w) standardized units). Consequently the unconditional rate is the indicated explicit divisibility factor times that intensity. Neither statement counts false rounded ties arising in an approximate intermediate computation. No ranking or stability claim for alternative algorithmic summation schedules is implied.

## 4. Replay

Run `python3 verify_homogeneous_dyadic_tail_tie_relocation.py`: 695,223 exact scalar tests over 495 fractional offsets, 87,360 product valuations and 90 exact divisibility checks, plus exact distribution factorization for four balanced small dots with an extra tiny random lane. Raw before and after counts have different denominators (the latter includes two additional mantissas); the proof compares probabilities, not those raw counts.
