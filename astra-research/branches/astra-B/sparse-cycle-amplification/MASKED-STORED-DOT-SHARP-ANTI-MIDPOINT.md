# Sharp stored-dot anti-midpoint bound via dyadic progression and a positive Fejér majorant

Local refinement of §3 in MASKED-SELECTED-CORRECTLY-ROUNDED-EXPECTED-LINEAR-WORK.md b3ff46b7…. Same diagonal dot on independently p-bit stored uniform [-1,1] inputs, ideal exponent range. Uses exact dyadic progression on one selected coordinate pair and keeps **input-binade probability weights**. Improves the coarse exponential rate to essentially square root of unit roundoff. No change to certification, fallback, or arithmetic model.

## 1. Statement

Let t=Σ_{j=1}^w X_j Y_j on stored inputs, M=2^p, u=1/M, and a=A√u with 1≤A polynomial in Q. Let ε=u a. Exclude only the trivial a≥1/8 regime where an upper bound by 1 suffices. Probability that exact t lies within 2ε of a p-bit rounding-cell boundary (or |t|≤2ε) is
```
  O(poly(p+log(2+w)) [ a + u/a + w u ])
```
once p≥C log(2+w) and a≥√u; in current application A=Q^C and this is Q^O(1) poly(p)·2^−p/2. All constants numerical before the polynomial parameter A. No assumption of continuous floating mantissas or absence of finite-p ties.

## 2. Dyadic clipped geometric sum

Fix a target bin absolute interval |t|∈[s/2,s) where s=2^(e+1). For integer t_freq≥1, look at exp(2πi t_freq M t/s). Condition on stored X_j,Y_j for j>1. Retain the first coordinates |X_1|,|Y_1|≥u (or use any cutoff giving probability O(u)); known input binade junction atoms contribute O(pu), and dropped magnitudes O(u). Within each retained signed input binade, x=h_x n/M and y=h_y m/M, where h_x,h_y≤1 fixed dyadic powers and n,m traverse signed intervals of length ≤M. Interior atom weights are h_x/(2M),h_y/(2M). Holding m fixed, the target bin clips the x progression to at most two contiguous intervals, so its geometric magnitude is O(min(M,||α||^−1)) where α=t_freq h_x h_y m/(s M), taking M at integer α.

Writing v=v₂(t_freq), the reduced progression modulus is
```
                 D = M s/(h_x h_y·2^v)
```
provided D≥1. Here only t_freq up to T≈s/(C a) will be used, which implies D≥ const·M a≫1 since h_x h_y≤1. The odd reduced numerator permutes the residues modulo D, and each occurs ≤1+M/D times within the given y interval. The whole double sum in this pair of binades, after probability weights, is bounded by
```
 O(h_x h_y [ 1/D + log(2D)/M + D log(2D)/M² ]) .
```
Indeed Σ_{k=0}^{D−1} min(M,D/min(k,D−k))=O(M+D log(2D)), and multiply by the visit multiplicity. This is valid for exact dyadic input storage after removing exceptional nodes and does not rely on arbitrary frequency offsets. Crucially this target is a dot, so the coefficient of X_1 in t is exactly Y_1, with no affine offset after holding the rest. The geometric bound would also tolerate an offset by at most a constant factor but is not needed here.

Sum signed binades. The first term h_x h_y/D equals (h_x h_y)² 2^v/(M s), and Σh_x²Σh_y²=O(1). The middle term sums to O(log(2D_max)/M), since the input weights h_x,h_y sum geometrically. The last equals s log(2D)/(M 2^v) in each pair, and at most O(p²) pairs survive; D_max≤2^O(p+log(2+w)). Thus for this bin and t_freq, the absolute clipped Fourier moment (on the retained coordinate event) is bounded by
```
 O( 2^v/(M s) + poly(p+log w)/M + poly(p+log w) s/(M 2^v) ).
```
Other stored coordinates are integrated out after the uniform estimate.

## 3. Positive Fejér window and binade sum

Absolute |t|<O(a) is disposable by the same uniform-interval small-ball bound as in the main note: continuous dot by conditioning one Y, then perturb it by ≤2wu for storage. Sum all binade-edge neighborhoods of width 2ε similarly (only O(p+log w) edges with s≥a survive). It remains to consider midpoints for bins s≥C a. There the fractional phase θ=M t/s must be within δ=2a/s of 1/2 modulo 1. Pick integer T=floor(s/(C a))≥2 with δ≤1/(2T); use
```
 B_T(θ) = (π²/(4T)) · (1/T) ·
          [sin(π T (θ−1/2)) / sin(π (θ−1/2))]² .
```
This nonnegative Fejér translate is ≥1 on the required window, including its endpoint tie cases (sin x≥2x/π on [0,π/2]). All Fourier coefficients have absolute value O(1/T), including the zeroth. Summing t_freq≤T in §2 costs only O(log(2T)) in the 2^v term because Σ_{m≤T}2^v₂(m)≤T(1+log₂ T). The 1 and 2^−v terms have O(1) cost. Thus the nonzero Fourier contribution for this bin is
```
        O( log(2T)/(M s) + poly(p+log w)(1+s)/M ).
```
The zeroth is O(a/s)·P(stored t in bin). For s≤1 this probability is O((s+wu)(1+log(1/(s+wu)))) by the continuous-uniform one-coordinate small-ball; if wu is comparable to or exceeds a, its extra contribution to the bin sum is still O(poly(p+log w) wu) because s≥Ca. Sum over target binades:
- zeroth costs O(poly(p+log w)·(a+wu)); for s≥1 use P≤1 and the 1/s geometric sum;
- 1/(Ms) costs O(poly(p+log w)u/a) geometrically;
- terms (1+s)/M cost O(poly(p+log w)wu), using s≤2w;
- removed coordinate atoms, tiny dot and binade boundaries were charged once, not once per Fourier mode.

This proves the stated estimate. Fejér is used as a positive majorant rather than a smoothing approximation; its triangular coefficients and dyadic 2-adic valuation sum are what allow the square-root exponent. At p≥C log Q with C large relative to A's exponent the same expected fallback and certified result follow with a quantitatively sharper error trigger. No fixed-hardware precision, runtime or global dense-rank conclusion.
