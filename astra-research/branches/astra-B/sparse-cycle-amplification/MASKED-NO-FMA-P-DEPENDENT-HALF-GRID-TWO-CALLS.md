# All-p stable two-call affine algorithm without FMA, with precision-dependent shifts

Local B constructive complement to the matched fixed-coefficient no-FMA vs FMA comparison. **No fused operations at all are needed once a few explicitly p-dependent dyadic constants are allowed.** The previous affine no-FMA lower assumes fixed coefficients as p varies and does not apply here. This variant needs no ownership restriction on private products, only bounded integer pregate maps and an exact fast width-2w certificate.

## 1. Statement

Use the audited one-shot affine family of RR-SUBFIELD-BATCHED-POLYWIDTH.md, q=2^m, Q=q^950, E=Q³ and 2w≤Q^(1/285000). On p-bit real stored data in [−1,1], the following uses only ordinary p-bit additions, subtractions and multiplications, each correctly rounded to nearest/even (no data FMA or wider format):
```
  2E+O(E Q^(−1/288800)) paired data products,  O(E) total scalar operations;
  |computed_e−exact_e(stored)| ≤ u |exact_e(stored)| + Q^C u^(3/2)
     for p ≥ C' log₂ Q (under the polynomial path certificate).
```
u=2^−p. The uniform-on-Q p threshold uses the separate pinned compiler norm argument in MASKED-FMA-ALL-P-LOGARITHMIC-PRECISION-ONSET.md; without it the same error bound with a fixed-circuit constant holds for each member as p→∞. On iid bounded uniform stored inputs the relative RMS coefficient approaches ≤1 as p→∞ per circuit, or can be held ≤1+ε uniformly by increasing the log Q threshold constant. Constants may imply large word widths; no specific hardware precision or bit-work claim. The data-dependent topology is unchanged (there is none); the positive escape uses explicit p-known powers-of-two constants, including in an error-free fixed-scalar linear scaling routine.

## 2. Half-precision-aligned coarse split

Let K be the maximum absolute row sum of **every** input pregate of the original width-w tape (not just one private per output); K=Q^O(1) from the signed tape and fixed linear maps. Choose b fixed per size with K<2^(b−2). Set g=2^(b−floor(p/2)) and e=p−1+b−floor(p/2), so a binade-e p-grid has spacing g. Let R=3·2^(e−1) in that binade. For bounded p-bit stored x, set
```
  x_H = RN_p(R+x)−R,    x_L=x−x_H .
```
Both subtractions are exact by the standard Sterbenz argument; ensure e≥2 and p≫b so the coarse step divides endpoint 1. Thus x_H∈gZ∩[−1,1], |x_L|≤g/2=Q^O(1)√u, and x=x_H+x_L exactly. Any input pregate of the coarse exact tape, applied to this x_H, is an integer times g with magnitude ≤K, therefore has at most floor(p/2) significant bits. Any product of two such pregates, regardless of their binades or signs, is exactly representable at p. This includes bank, shared and private data products; no product needs an exactness assumption for general p-bit mantissas.

## 3. Accurate coarse circuit using only unfused p-bit operations

Represent all coarse input and output linear wires as two p numbers (h,l) approximating the nominal value to O(Q^C u²), with l=O(Q^C u). TwoSum plus tail summation suffices for addition/subtraction. For scaling by a fixed scalar c, use an ordinary no-FMA error-free TwoProduct on h*c, then add RN(c l) to its residual at p. Standard Dekker/Veltkamp splitting with 2^ceil(p/2)+1 computes TwoProduct using a fixed number of separate p operations (see [Ogita–Rump–Oishi, *Accurate Sum and Dot Product*](https://doi.org/10.1137/030601818)). The split components of c are fixed for the chosen p, so these scalings add zero paired-data products: every multiplication in this transform has a fixed scalar operand. Fixed coefficients of polynomial bit height are exactly representable once p≥C log Q. No error-free TwoProduct is used on two variable factors.

Recover each coarse pregate from its two-number representation using the shifted TwoSum/grid routine, now with the larger spacing g and shift R of §2:
```
 (z,r)=TwoSum(R,h); j=z−R exactly;
 v=RN_p(r+l); c=RN_p(R+v)−R exactly; return RN_p(j+c).
```
The residual r can have size O(g), not O(u), since R grows like u^−1/2; nevertheless v=A−j+O(Q^C u² + u g). This is within g/2 by a growing margin at sufficient p, so extraction returns the gridpoint A−j exactly, including when A=0 or A is comparable to g. |h| is polynomial for bounded input, while R lies safely inside its binade by p≫b. For all-p finite layouts the two-sum expansion maintains these bounds by the same polynomial absolute-path certificate; only this grid extraction uses high-exponent constants with exponent O(p+log Q).

Run one coarse width-w tape with these exact p-bit factors. Since their paired products are exact at p by §2, the entire error lies in the two-component output linear decoder and is O(Q^C u²) on bounded inputs by compensated propagation. Obtain at each output (H_e,L_e), with H_e+L_e=T_e(X_H,Y_H)+O(Q^C u²), from the original output-linear restricted correction and private subtraction, or any equivalent fixed linear map circuit. This time there is no leading high×high product or pre-output rounding error to retain; it is in the two-number expansion.

## 4. Correct all omitted terms in one small-amplitude call

The exact omitted terms are
```
       Θ = T_w(X_L,Y_H) + T_w(X,Y_L) ,
```
where X,Y are **stored** values and X=X_H+X_L exactly. The second term uses the full X, so low×low is included, not lost at the now larger size O(u). Let ℓ=floor(p/4) and execute one width-2w ordinary p-bit exact-mask circuit on
```
       A = [ 2^ℓ X_L | 2^(−ℓ) X ],
       B = [ 2^(−ℓ) Y_H ; 2^ℓ Y_L ] .
```
Both operand sides have sup norm O(Q^C u^(1/4)), because scaled small inputs were O(Q^C√u). The shifts are exact. Paired data products in this call are all ordinary rounded p and the balanced whole call has absolute error O(Q^C u^(3/2)), by homogeneity and the pinned polynomial absolute path certificate. Unbalanced evaluation would not have this guarantee from the small target alone.

Finish s_e=RN_p(L_e+Θ_hat,e) then y_e=RN_p(H_e+s_e). The first update's operands are O(Q^C√u), so its rounding error is O(Q^C u^(3/2)); the exact expansion plus cross already equals the desired output up to that scale. The final rounding is the single leading u |T_e|+O(Q^C u^(3/2)). Add arithmetic counts: exactly one leading-one width-w tape plus one leading-one width-2w tape, with original high-level fixed linear maps costing only constant more operations each and compensated scaling counted as scalars. No count is hidden in the low×low contribution, because it is already in the second lane half. Base p known to the circuit controls the three size-dependent period/split/scale constants, so this is not a counterexample to the fixed-coefficients lower.
