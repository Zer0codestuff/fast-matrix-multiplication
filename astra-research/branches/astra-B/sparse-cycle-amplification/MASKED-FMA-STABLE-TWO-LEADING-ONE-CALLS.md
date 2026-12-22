# Constructive escape: near 2E paired products with actual stable standard FMAs

Local B construction, separate from the exact-rank result and from the no-data-FMA precision-first lower. Uses **genuine same-precision p-bit FMAs** on the leading private gates, not wider inputs hidden inside a nominally lower-precision operation. Bit work and finite-precision onset are not claimed.

## 1. The result and the exact substrate

On the audited one-shot affine incidence family of RR-SUBFIELD-BATCHED-POLYWIDTH.md, q=2^m, Q=q^950, E=Q³, use width w with 2w≤Q^(1/285000). For every fixed member and any ζ>0, the following algorithm on p-bit real stored inputs of magnitude at most 1 has
- 2E+O(E Q^(−1/288800)) paired data products, including E p-bit FMAs;
- only O(E Q^(−1/288800)) higher-precision paired products; the rest are ordinary p precision, including both multiplicands and the addend of each FMA;
- O(E) arithmetic operations, including O(E) higher-precision linear operations, with arithmetic counted per operation (no bit complexity);
- asymptotic relative RMS coefficient at base unit roundoff u=2^(−p) at most 2+ζ for independent stored rounded uniform [−1,1] inputs, benchmarking the exact product on the stored data.

For each fixed circuit, a finite extra precision ∆ works on all sufficiently large p. It can depend on size and ζ; this theorem does not bound ∆ uniformly for the pinned thin compiler, assume any actual hardware support, or give performance claims. Exact powers-of-two scaling in the correction uses the known p and unlimited exponents. Thus this algorithm explicitly uses primitives or p-dependent scaling outside the earlier lower-bound model. The same proof applies to any exact leading-one family at widths w and 2w, with one uniquely owned signed private product per output, integer fixed linear circuits, input-size O(E) and output-linear work; cite the original already audited affine substrate here, not a broader unverified family.

Use one private product per output with output sign −1 and all other products consolidated in a correction H_e; the audited exact circuit computes T_e=H_e−A_e B_e. Nonprivate higher-precision values can be fully batched before any private gate, using the existing restricted decoder and original input maps. At width 2w we only need the full already-verified exact circuit; its numerical use below is ordinary rounded evaluation, not fused.

## 2. Exact p-bit coarse pregates

For each stored input x with |x|≤1, choose a fixed integer b≥2 and R=3·2^(b−1); b depends on the circuit, not p. Set
```
 x_H = RN_p(R+x) − R ,     x_L = x − x_H .
```
Both displayed subtractions are exact at p. The first is a Sterbenz subtraction of nearby positive p-bit operands in the binade [2^b,2^(b+1)); it rounds x to aligned spacing G=2^(b+1-p), with the corresponding ties. For the second, either x_H=0, or x and x_H have the same sign and magnitudes within a factor two by nearest G-rounding. Thus x=x_H+x_L exactly, |x_L|≤2^b u, and x_H multiples of G with |x_H|≤1+2^b u (for p>b+1 the endpoint ±1 lies on grid, so actually |x_H|≤1).

For the high×high main tape, choose b larger than log₂ of the maximum ℓ1 coefficient sum of any dedicated private input form, plus fixed slack. Every A_e(X_H), B_e(Y_H) is then a multiple of G with magnitude bounded by that row sum, hence has at most p significant bits and can be stored at p exactly. This does **not** assert the whole thin precompiler is exact at p. Its fixed linear maps are specialised integer circuits; every intermediate on the coarse inputs is an integer linear form bounded in magnitude per fixed circuit and lies on the same G-grid. Thus for sufficiently large fixed ∆, at p+∆ every such prepass wire is exact and the private factors can be cast to p without change. With original signed rows support ≤q²w one may take b=O(log Q); the internal compiler overhead ∆ is a separate quantity. This argument would need modification for fixed non-dyadic coefficients.

## 3. Coarse FMA and one balanced cross call

Evaluate the main nonprivate correction Ĥ_e on coarse inputs at p+∆. By the ordinary finite-circuit roundoff bound there is a size-dependent finite C such that |Ĥ_e−H_e|≤C 2^(−∆)u on bounded inputs across outputs, for large p. Split Ĥ_e as H_e^h=RN_p(Ĥ_e) and H_e^ℓ=RN_p(Ĥ_e−H_e^h); the high-minus-head subtraction can be done at higher precision (exact by Sterbenz here) and the missing tail is O(u²) for fixed dimension. H_e^h and H_e^ℓ both p-bit; H_e^ℓ=O(u). Now perform the **standard same-format** operation
```
       W_e = FMA_p(−A_e, B_e, H_e^h) .
```
Its exact pre-round quantity is T_e(X_H,Y_H)−H_e^ℓ+(Ĥ_e−H_e)+O(u²), not the large private product. This is the cancellation advantage. Neither FMA multiplicand is a high-format value internally passed to the instruction.

For Θ_e=T_e(X_L,Y_H)+T_e(X_H,Y_L), set ℓ=floor(p/2) and run **one** width-2w exact-mask circuit, rounded ordinarily at p on
```
      A_cross = [2^ℓ X_L | 2^(−ℓ) X_H],
      B_cross = [2^(−ℓ) Y_H ; 2^ℓ Y_L] .
```
Shifts are exact, and this cross operator is exactly Θ (lane halves in same order). All entries have magnitude O(√u) with size-dependent constant from b. Every fixed linear pre-map and post-map respects scaling, every paired product is of size O(u), and ordinary p-bit computational error for this **whole** bilinear cross call is O(u²) per output. This step is essential: the unbalanced concatenation has coarse entries of order 1 in both legs and does not provide O(u²) accuracy merely because the cross target is O(u). Two separate cross evaluations would work but cost another E products.

Compute p-bit update RN_p(H_e^ℓ+Θ_hat,e) then RN_p(W_e+update). The discarded T_e(X_L,Y_L) is O(u²). The first FMA's rounding error has leading bound u|T_e(X,Y)| (replacing T_H by T changes this by O(u²)); so does the final rounding. The first rounded update is of order u and has only O(u²) error. Uniformly on the bounded input domain, for fixed size and ∆,
```
  |computed_e − T_e(stored)| ≤ 2u |T_e(stored)| + C 2^(−∆)u + O_size,∆(u²).
```
For independent rounded uniform [−1,1] inputs the exact Frobenius energy tends to Ew/9. Pick ∆ so √E C 2^(−∆)≤ζ √(Ew)/3 and use Minkowski in the joint data/output L² norm. This yields the stated relative (2+ζ)u bound. Nothing relies on independence of rounding errors. It also gives an absolute forward bound uniformly on the bounded domain, not per-entry expression conditional relative guarantees for arbitrarily small outputs.

## 4. Count, exact replay and prior

Private main products are E same-format p-bit FMAs, each one paid paired product. Main shared bank alone uses O(E Q^(−1/288800)) higher-precision paired products. The width-2w cross call uses E+O(E Q^(−1/288800)) p-bit products. No product of two independent data values is hidden in the fixed compiler (the audited linear calls have one fixed coefficient operand), and input split/shift is O(Q²w)≤O(E). Main high linear maps, base cross maps and final combining are all O(E), using the identical physical operator and counts. Finite replay will check the cancellation-stage identity, power-of-two coarse split, and actual p-bit mutant without FMA; this is not a hardware benchmark.

[Kahan-style determinant accuracy analyzed by Jeannerod, Louvet, Muller](https://hal.science/hal-00649328) is relevant prior for one-round final cancellation; [Dekker-style product/sum splitting is standard](https://doi.org/10.1007/BF01397083). We do not claim new IEEE primitives. The construction combines an already proven leading-one sparse tape, genuinely same-format FMA reordering, exact coarse integer pregates, and one balanced width-double call recovering both first-order terms. Lower bounds assuming isolated product rounding cannot be invoked for this algorithm.
