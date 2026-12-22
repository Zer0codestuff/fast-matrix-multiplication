# Leading constants for exact p-bit ties of a uniformly stored product and fixed dyadic shift

Local precision refinement of 829d1165… §4. Let p→∞, H=2^(p−1), and X,Y independently uniform on [H,2H)∩Z. Let T_p(C) be the probability that exact `XY/H²−C` is a p-bit halfway value (either sign, not including zero), with C a fixed dyadic independent of p. Write
```
  f(t) = ln t for 1<t≤2;   ln(4/t) for 2≤t<4;   0 outside [1,4].
```
This is the continuous density of the product of two independent uniform [1,2] reals, and f is globally Lipschitz. Then
```
   T_p(C) = f(C) p² 2^−p + O_C(p 2^−p)          (fixed dyadic shift),
   T_p(0) = (ln 2) p 2^−p + O(2^−p)             (unshifted refinement).
```
In particular C=2 has the sharp leading `(ln 2)p²2^−p`, versus `(ln 2)p2^−p` for the one-lane unshifted product. This C=2 shift is implementable with two fixed negative lanes, as noted in 829d1165…. Among fixed shifts the leading coefficient is maximized at C=2 because f peaks there, **not** a maximization over p-dependent offsets, correlated inputs, or multi-lane random offsets. For a fixed non-dyadic C exact ties are impossible (binary product is dyadic, and every binary midpoint is dyadic). No continuous-noise substitution is used for exact tying: all retained events are characterized by valuations first.

## 1. Uniform conditional grid comparison

Given v₂(X)=r≤p−2, the normalized X/H is uniformly sampled on the dyadic midpoint grid of spacing Δ_r=2^(r+1)/H in [1,2). Its unconditional valuation mass is 2^(−r−1); r=p−1 is the one endpoint X=H. Given ordinary valuations r,s, for any real interval I, the probability of XY/H²∈I differs from the continuous product's probability by O(Δ_r+Δ_s), uniformly in I. For a sublevel interval, with x fixed, allowed y form an interval and the uniform y-grid count differs from its length by ≤Δ_s. The allowed length as function of x is clipped t/x−1, monotone with total variation≤1; its Riemann sum on the x-grid differs from its integral by ≤Δ_r. Subtract intervals for a general I, and sum two such differences for a positive/negative union. Endpoint equalities are covered by the same discrepancy (at most one partially crossed interval in y); there is no appeal to smooth rounding at ties.

## 2. Shifted asymptotic

For large p, fixed dyadic `C H²` is integer, and if C≠0 its valuation is `2p−2+v₂(C)`, far larger than p+O_C(1). A nonzero Z=XY/H²−C in signed binade index j is a midpoint iff
```
       v₂(XY−C H²) = p−2+j.
```
For every possible j (bounded above by O_C(1)) the right side is below v₂(C H²), so the condition is exactly `v₂ X + v₂ Y = k:=p−2+j`; if C=0 this equality is immediate without the shift comparison. No bin with k<0 can contribute because its numerator is integer. For j≤−1 and j≥−p+2, all admissible r,s are ordinary and r+s=k≤p−3. Each pair mass equals 2^(−k−2)=2^(−p−j). Conditional on this pair of valuations, the relevant interval union is ([C−2^{j+1},C−2^j]) and ([C+2^j,C+2^{j+1}]) up to endpoint choices. Its continuous probability is `2 f(C) 2^j + O(2^(2j))` by Lipschitz continuity, even near clipped endpoints of support. The exact conditional grid error is O((2^r+2^s)/H). After summing all r+s=k, multiplied by their mass, this grid error is O(1/H) per bin because Σ_{r+s=k}(2^r+2^s)=O(2^k). The continuous density error contributes O((k+1)2^j 2^−p) per bin and hence O(p2^−p) in total. The main contribution is
```
       2 f(C) 2^−p Σ_{j=−p+2}^{−1}(p−1+j)
       = f(C)(p−2)(p−1)2^−p.
```
The finite number of j≥0 contributes only O_C(p2^−p): each eligible valuation class mass O_C(2^−p) including at most two endpoint classes, and at most O(p) classes per bin. This proves the claimed first-order constant. Exact zero, when possible, is excluded by the bin conditions.

## 3. Unshifted refinement

If C=0, only j=0,1 are possible. For j=0 there are p−1 ordinary pairs r+s=p−2, each mass 2^−p. The continuous interval [1,2) has probability 2ln 2−1. For j=1 there are p−2 ordinary pairs r+s=p−1, each mass 2^(−p−1); [2,4) has probability 2−2ln 2. The two endpoint valuation classes each contribute at most O(2^−p); summed grid discrepancy is O(2^−p) as above. Therefore
```
       T_p(0)
        =(p−1)2^−p(2ln 2−1)+(p−2)2^(−p−1)(2−2ln 2)+O(2^−p)
        =(ln 2)p2^−p+O(2^−p).
```
This is a fixed-conditional scalar intensity result. The separate fully random width-two and homogeneous wide-dot laws (cfc62dad…, e4a58549…) do not condition the other product(s) to be a fixed offset, and have different scaling. No measured hardware rounding/error performance is inferred from exact ties alone.

## 4. Replay

Run `python3 verify_conditional_shifted_product_tie_constants.py`: exact valuation-interval counting for C=0,3/2,2,5/2,7/2 up to p17, representing 2³² equiprobable pairs per p17 shift. Small cases also agree with exhaustive binary midpoint testing. The convergence in the displayed leading coefficients is an analytic statement, not an extrapolation from p17.
