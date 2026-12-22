# All-p-bit stable affine masked circuit: two leading-one calls

Final positive delta to MASKED-FMA-STABLE-TWO-LEADING-ONE-CALLS.md e93bef55…: **every arithmetic operation and every paired product is now p-bit**. No wider arithmetic is needed in the construction. All size-dependent guards in its proof concern finite precision onset, not a second arithmetic format.

## 1. Statement

Take the literal one-shot audited affine family of RR-SUBFIELD-BATCHED-POLYWIDTH.md, q=2^m, Q=q^950, E=Q³ and 2w≤Q^(1/285000). For any fixed circuit-size member and sufficiently large p, on real p-bit stored inputs in [−1,1], there is a standard same-format p-bit arithmetic pipeline with
```
   2E+O(E Q^(−1/288800)) paired real data products,
   O(E) all scalar operations,
   |computed_e−exact_e(stored)| ≤2u |exact_e(stored)|+O_size(u²).
```
u=2^(−p); operations are round-to-nearest/even with unlimited exponents. For independent rounded uniform [−1,1] inputs this implies asymptotic relative RMS coefficient at most 2 times u. Deterministic additive floor O_size(u²) remains near zero outputs; no componentwise pure relative guarantee or hardware precision threshold. Arithmetic count counts a standard same-format FMA as one paired product plus its addition, and exact exponent shifts as unit arithmetic; no bit/runtime claim. The correction shifts use integer parameters computed from p and are not p-independent coefficient maps. More importantly the algorithm actually uses fused data products, so it is outside all no-isolated-product lower bounds.

## 2. First-order exact paired expansions in the coarse tape

Keep the exact p-bit grid split of the previous note: x=x_H+x_L with x_H round-to-nearest on G=2^(b+1−p)ℤ, |x_L|≤2^b u. b≥2 is fixed with dimension. Both shift-derived subtractions are exact by Sterbenz. Evaluate coarse X_H,Y_H in the pregate and corrections subcircuits using pairs (h,l) with both components **p-bit**, h=O_size(1), l=O_size(u), and h+l approximating the nominal wire to O_size(u²). This is only a representation by two numbers. All operations below are ordinary p precision, roundings denoted RN, without any implicit exact addition except the explanatory sum h+l.

- Sum or subtraction: TwoSum the two heads (negating the subtrahend explicitly), writing the exact head sum as h+e. Set l=RN(e+RN(l_1±l_2)). The TwoSum residual e and both tail inputs are O(u), so l may differ from the desired tail only by O(u²).
- Fixed dyadic scaling c: h=RN(c h_1), e=FMA_p(c,h_1,−h), and l=RN(e+RN(c l_1)). The p-bit FMA computes the exact error-free product residual e; for sufficiently large p fixed c is representable. It is not a paired data product because c is fixed.
- Only for each nonprivate paired product: h=RN(h_1 h_2); e=FMA_p(h_1,h_2,−h), exact; l=RN(e+RN(RN(h_1 l_2)+RN(l_1 h_2))). The missing l_1 l_2 is O(u²), and all retained tail operations have O(u²) error. This pays **four p-bit paired products** (two cross products, one head product, one error-free head FMA), not one. There are only o(E) such gates in the coarse tape.

Standard [Ogita–Rump–Oishi, *Accurate Sum and Dot Product*](https://doi.org/10.1137/030601818) is primary prior for the error-free TwoSum and TwoProductFMA, plus expansion routines. In our fixed finite circuit crude induction using these operations is enough: base coordinates (x_H,0), a finite coefficient path norm for the linear parts, and finite bounded input heads for products. No assumption of exact all-intermediate coarse evaluation. The p-bit phases of all arithmetic may be correlated. The existing linear restricted bank and shared decoders have fixed integer linear maps and may therefore be compiled using these operations with constant operation factor. Final correction H_e is output as a pair (H_h,H_l), no separate wider data type or double rounding.

## 3. Recover private factors exactly at p

The two nominal private pregates A_e,B_e are integer linear forms of the coarse inputs; they lie on the known G-grid and norm bounds K given by their original ℓ1 coefficient sums. Take b large enough that K<2^(b−2). Then each exact pregate is representable at p, because its grid denominator and coefficient magnitudes fit p bits, but direct RN of its expansion can fail to recover it (notably near zero). Use shifted residual extraction instead.

For pair (h,l) nominally equal to A, with h+l=A+O(u²), put R=3·2^(b−1) and use only p operations:
1. TwoSum(R,h) returns z,r with z+r=R+h. R+h and z lie in the interior of binade b for large p. The anchor j=z−R is exactly representable and the subtraction exact (Sterbenz), and j∈Gℤ.
2. v=RN(r+l)=A−j+O(u²), since r,l=O(u). The true A−j is a G-grid value of magnitude O(u) at fixed size.
3. Compute c=RN(R+v)−R. For sufficiently large p its unknown O(u²) displacement is strictly below G/2, so c=A−j exactly, with no possible tie. Return RN(j+c)=A exactly.

This allows arbitrarily inaccurate ordinary p head values at the O(u) scale, and works even when A=0 or A is O(u). It uses the grid spacing of the *coarsened data*, not the much smaller ulp of A. Same extraction for B; all three operands of the subsequent FMA_p(−A,B,H_h) are genuinely p numbers.

## 4. Finish and cost

Coarse exact output is H_e−A_e B_e. The exact pre-round quantity for the private FMA is this coarse output −H_l+O(u²). Its leading absolute rounding error is bounded by u|T_e(stored)|+O(u²), since coarse vs full exact output differ by O(u) and H_l=O(u). Independently use one ordinary p-bit width-2w exact-mask circuit on balanced inputs
```
 [2^ℓ X_L | 2^(−ℓ) X_H],  [2^(−ℓ) Y_H ; 2^ℓ Y_L],    ℓ=floor(p/2).
```
Exact cross output is T_w(X_L,Y_H)+T_w(X_H,Y_L). All input entries of the cross call are O_size(√u), so fixed linear/paired/decoder ordinary rounding error is O_size(u²) for the entire call by homogeneity and bounded depth for fixed circuit size. Updating H_l+cross at p causes O(u²) absolute error. Add that update to the private FMA at p, causing the second leading u|T_e|+O(u²) error. The omitted low×low target is O(u²). This proves the claimed uniform-on-bounded-input box error in precision-first order. If H_l depends negatively on the exact output, the same bound follows by triangle, no statistical assumptions. Gaussian tails are not part of this bounded-input statement.

Each coarse private pair costs one true p-bit FMA data product E. All coarse nonprivate pairs total at most four times the audited O(E Q^(−1/288800)) count; fixed-coefficient FMAs and TwoSum add constant cost per linear wire. One cross call gives E+O(E Q^(−1/288800)) plain p products and O(E) ordinary p operations. All storage splits, grid extraction and final updates O(E), and the underlying input count 2Q²w is O(E). No higher-precision paired products, no hidden cross inside fixed coefficient maps, and no use of p×w matrix precision accumulation in primitive counts. The balanced cross proof relies on exact exponent shifts and does not claim uniform bit complexity or a physically constant-time FMA for arbitrary growing p.

Replay: verify_masked_fma_stable_two_calls.py (exact Fraction emulator of same-format RNE/TwoSum/FMA). Each fixture's live mask is a width-two diagonal matching with a two-rounding mutant and scale-balance mutant. It is not an output-count certificate for the large affine algorithm, whose arithmetic/rank substrate was separately audited. Standard fused final cancellation has prior [Jeannerod–Louvet–Muller](https://hal.science/ensl-00649347); the new composition targets only the o(E) nonprivate circuit for compensating product cost, retrieves p-bit private factors from a coarse grid, and sends the two first-order terms through one amplitude-balanced width-2w call.
