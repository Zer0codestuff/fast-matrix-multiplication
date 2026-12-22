# Matched fixed-coefficient FMA upper in two calls

B positive refinement. The audited all-p proof MASKED-FMA-ALL-P-STABLE-TWO-CALLS.md used exactly balancing powers 2^floor(p/2) for *vanishing* cross roundoff at first order, but that is not required for bounded first-order RMS. Replace them by a **fixed** coefficient chosen once for each circuit. This removes its p-dependent-coefficient caveat without adding the third call of MASKED-FMA-BOUNDED-MATCH-AND-THREE-CALLS.md.

## 1. Statement

Same literal audited affine family, q=2^m, Q=q^950, E=Q³ and 2w≤Q^(1/285000), bounded independent uniform stored inputs and exact target on those inputs. For any fixed ζ>0 one can choose a **p-independent fixed dyadic affine topology** allowing same-format binary data FMAs, with
- 2E+O(E Q^(−1/288800)) paired data products, including fused ones;
- O(E) ordinary p-bit arithmetic, **all arithmetic at p**;
- actual relative RMS coefficient ≤2+ζ times u in the precision-first limit, u=2^−p.

Under the separate polynomial path source certificate a4efaba2…, one can make the same conclusion uniformly for all p≥C_ζ log₂ Q (after allocating half of ζ to the harmless u² term). This latter positive onset claim remains independent of the lower's precision-first limit. No specific hardware precision or speed guarantee.

The audited no-data-FMA lower MASKED-ACTUAL-RNE-AFFINE-ZERO-GATES-ENTROPY.md ec0878ef… allows exactly these affine/nominal-zero gadgets, fixed shape-dependent constants, and fixed affine rounded encoder/decoder wires. Comparison thus uses the same fixed-coefficient affine family and input distribution; two architectures differ by permitting fused **data products** with affine addends from preceding product words. Fixed-scalar operations were permitted on both sides. No further p-dependent stepping is needed on the positive side.

## 2. Arbitrarily small cross first-order coefficient at fixed C

Retain unchanged the audited same-format TwoSum/TwoProductFMA coarse computation and fixed R input splitting of e6bdb943…, with standard p private operands, fixed coarse guard b, exact factors A_e,B_e and correction expansion H_h,H_l. On bounded stored inputs |X_H|,|Y_H|≤1 and |X_L|,|Y_L|≤B u for fixed shape-dependent B=2^b.

Choose fixed C=2^L≥1 *before* selecting p. Send to the one extra width-2w exact-mask circuit the ordinary p-bit arrays
```
      A_cross = [ C X_L | C^(−1) X_H ],
      B_cross = [ C^(−1) Y_H ; C Y_L ] .
```
All power-of-two shifts are exactly representable and p-independent. This still computes exactly Θ=T_w(X_L,Y_H)+T_w(X_H,Y_L) in exact arithmetic. Individual operands are bounded by C^−1+C B u. The ordinary rounded cross circuit is *nominally homogeneous bilinear* with integer constant scalars, hence has a finite dimension-dependent K such that for each output its actual absolute error obeys
```
    |Θ_hat−Θ| ≤ K u (C^−1+C B u)^2
              ≤ (K/C²) u + O_(shape,C)(u²).
```
The fixed-circuit estimate is just the error bound for unit-bounded operands rescaled through homogeneous linear and bilinear stages; there are no constant additive offsets in the cross circuit. It does not need any independence of rounding errors. In particular **do not** call the entire cross roundoff O(u²) for fixed C. Its first-order u coefficient is nonzero but can be made arbitrarily small. For the pin-source polynomial norm certificate K≤Q^O(1), so C=2^O(log Q + log(1/ζ)) suffices, and the O(u²) constant stays polynomial for fixed ζ.

Since true Θ=O_size(u), the computed Θ_hat is still O_size(u), so adding H_l and other tail corrections causes only O_size(u²) rounding. The private FMA and final output rounding contribute the same two leading u|T_e| terms; omitted low×low is O_size(u²). Consequently
```
   |computed_e−T_e(stored)| ≤2u |T_e(stored)|+(K/C²)u+O_(shape,C)(u²).
```
Choose fixed C so K/C²≤ζ/6 (overkill for w≥1). After normalizing by stored target RMS tending to √(Ew)/3, this gives ≤2+ζ/2 in the precision-first limit, leaving half ζ for onset. Treat constants as fixed for each size for the entire limit. All-core operation counts are exactly those already audited for e6bdb943…, except the earlier shifts by powers of p replaced by exact fixed shifts. The all-p compensation circuit uses TwoSum/TwoProductFMA with no p-dependent splitter constants.

## 3. Interpretation limit

This is on the physical thin affine mask, not dense FMM, and says nothing about practical finite-p accuracy of the best pure no-FMA circuit. The independent alternative no-FMA half-grid construction 7df35676… reaches comparable paired count by changing coefficients with p, illustrating why that lower-bound restriction is material. These are complementary positive escapes, not contradictions. P-dependent tuning cannot be inferred merely because the lower theorem tests p→∞; here C is fixed at each size as expressly required.
