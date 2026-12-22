# Worst-case selected floating products would break the APSP conjecture

Local B note; conditional **uniform word-time** statement, not rank, a claimed lower on floating multiplication instructions, or a hardware performance claim. The matching mask is exactly the original one-shot affine selected product, including the pinned sizes in the correctly rounded expected-work construction. An unrestricted exponent range is not needed: signed O(log Q)-bit exponents suffice.

## 1. Statement

Let Q=2^(2s), label field K=F_Q, and retain exactly the edges
`((a,b),(x,y)) : y=ax+b`
of the affine incidence mask. The left/right sides each have Q² physical indices; E=Q³ output edges. Let w=Θ(Q^α), fixed 0<α≤1. For any fixed δ>0, suppose a uniform algorithm on an O(log Q)-bit word RAM computes, for all nonnegative stored inputs of magnitudes at most 1 (already exact binary powers of two or zero), all masked width-w dots in worst-case O(Q^(3+α−δ) polylog Q) time, including setup and all arithmetic. Suppose its output is either correctly rounded at p=Θ(log Q), or merely satisfies componentwise `S/2≤z≤2S`, with z=0 when the exact value is S=0. Allow general polynomially bounded exponent magnitudes supplied in succinct signed form. Then directed integer APSP with polynomial weights and no negative cycles has a truly subcubic algorithm, in time
```
  O(n^(3 − (2/3) min(δ,α)) polylog n).
```
This holds already if the masked routine exists only at Q=2^(950m), m→∞, and can be fixed to any available positive width exponent below the earlier cap. Accordingly, under the usual integer APSP conjecture, an output-linear masked algorithm on **all** these inputs cannot exist in this total-cost model. The same implication holds for all-output bounded-error algorithms against randomized APSP (repeat independently and take per-decoded-entry majorities to make block failures negligible); time must be worst-case or expected uniformly on every adversarial input, not only expected against an input distribution. Output approximation language here is relative to each exact selected dot, not a Frobenius or absolute error bound.

## 2. Affine covering is a bijection on outputs

Choose additive-coordinate projections π₁,π₂ such that (π₁,π₂):K→F₂^s×F₂^s is a bijection. A physical row (a,b) uses the **same input data vector** as logical row (a,π₁b); a physical column (x,y) uses logical column (x,π₂y). The logical square side is n₀=Q√Q. For a proposed logical pair (a,u),(x,v), solve
```
    π₁ b=u,  π₂ b=v−π₂(ax),  y=ax+b.
```
This is the unique edge giving that pair: every actual edge is accounted for, so no addition, postprocessing combination, or fill of a nonexistent output is needed. The logical dense width-w dot is exactly that one selected dot because both projected input vectors were copied. Edge count equals n₀² and both input dictionaries have Q² rows × w lanes to materialize. This is vertex identification after copying inputs, **not** an in-mask physical complete rectangle, and does not contradict a C4-free/dense-call framework which forbids mergers of physical coordinates.

Implementation: polynomial-basis coordinates permit the projections by extraction of two s-bit fields, multiplication in K in polylog Q word time, or enumerate edges in the natural (a,x,b) order and use the forward projection. If needed, a degree-2s irreducible binary polynomial for a label-field representation can be obtained before any call by testing at most Q candidates, each via the elementary Frobenius/gcd irreducibility test in polylog Q time; include all this in the O(Q³ polylog Q) aggregate clone/index cost. For a supplied oracle representation use its actual label coordinates; no change of mask. Dimensions n₀ at Q=2^(950m) increase by a fixed factor 2^1425, so padding n to the next n₀ still gives n₀=O(n) (huge constant, not efficient for finite illustrations). Dummy logical indices/lanes have +∞ costs.

## 3. Exact discrete readout even for factor-two outputs

For min-plus block inputs A and B in [−M,M]∩Z (or +∞), choose g=ceil(log₂ w)+4. Encode
```
    Xᵢℓ = 2^(−g(Aᵢℓ+M+1)+2),      Yℓⱼ = 2^(−g(Bℓⱼ+M)).
```
Infinite terms are encoded by zero; other inputs are exact powers of two at any p and at most 1. Exponent magnitude is O((M+1)log(2w)); polynomial M uses O(log Q) exponent bits, despite the exponentially small values. If m_ij=minℓ(Aᵢℓ+Bℓⱼ) is finite and h=−m_ij−2M−1 then the scalar sum S obeys
```
     2^(gh+2) ≤ S ≤ w·2^(gh+2).
```
It follows that every admissible approximation has
```
     2^(gh+1) ≤ z ≤ w·2^(gh+3) < 2^(g(h+1)).
```
Thus with e=⌊log₂z⌋ read from the normalized exponent, h=⌊e/g⌋, with true floor even for negative e, and the original min-plus entry is −h−2M−1. If all terms are infinite, S=z=0, read +∞. Correct rounding with ideal normalized finite exponents is included: the two consecutive flanking powers of two are representable even at p=1, and monotonicity places its result within factor two, including ties. No overflow or underflow is used; scalar representations and their outputs fit logarithmically many bits in the claimed model. No appeal to exact summation or a bit-expanded integer of magnitude 2^poly(n).

The familiar exponent-encoding step is not new: Alon, Galil and Margalit, [*On the Exponent of the All Pairs Shortest Path Problem*, §2 Lemma 1](https://web.math.princeton.edu/~nalon/PDFS/agm1.pdf), encode bounded integer weights in a base above the width and use an **exact integer** product, accounting for long integer sizes. Our use is the top normalized exponent of a **succinct ordinary floating answer**, robust even to factor-two relative error, combined with the explicit dense-through-affine quotient. The short-outer FMM arithmetic result over rings and Uznański’s [word/precision setup](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex) do not supply such output accuracy with a polynomial-magnitude exponent spread. Literature check did not establish priority for this scoped combination; no global novelty claim is made for elementary reductions.

## 4. Time and scope guard

Split a dense n₀×n₀ min-plus product into at most ceil(n₀/w) disjoint inner blocks, pad the last with infinity, and take entrywise minima. Each mask call plus all exact word indexing and duplication costs O((Q^(3+α−δ)+Q³) polylog Q); unambiguous output readout is included. This gives
```
    O(n₀³ Q^(−min(δ,α)) polylog n₀)
      = O(n₀^(3−(2/3)min(δ,α)) polylog n₀).
```
Zero-initialized diagonals and O(log n) min-plus squarings compute APSP for graphs without negative cycles; no optimized reduction beyond this standard power argument is needed. Intermediate weights sum at most 2n original weights and remain polynomial. The reference APSP equivalence is V. Vassilevska Williams and R. Williams, [*Subcubic Equivalences Between Path, Matrix, and Triangle Problems*](https://dspace.mit.edu/entities/publication/5278d12c-b1d2-48f8-b033-8f357c19fe52). For per-input expected running time with deterministic correctness (Las Vegas), take expectations by linearity; for two-sided randomized algorithms at uniform expected time, truncate at a sufficiently large constant factor so joint success on each call stays above one-half, then amplify before polynomially many calls. Any subcubic consequence quoted assumes the corresponding randomized APSP hypothesis.

Crucial distinction: the data are bounded in **magnitude**, but effective exponent *spread* is polynomial. The expected work theorem b3ff46b7 / smoothed-work 80e61a94 uses a very different input-law anti-concentration condition and does not imply a uniform bound on these adversarial powers. An integer coefficient tape over an absolute common dyadic grid here can demand polynomially many bits per input; truncation to an output-specific common scale would already have to find the exponents that encode the min-plus outputs. A fixed IEEE exponent interval, or a subclass where a shared aligned integer grid fits a constant number of words, is outside this conditional obstruction. The conclusion also does not constrain an unbounded algebraic RAM counting an arbitrary exact real operation as unit-time if a succinct word simulation is unavailable. These caveats are necessary.

## 5. Reproduction

Run `python3 verify_masked_float_exponent_apsp.py` from this folder. It compares exact Fraction-based selected products on two binary field sizes with independent logical min-plus answers, tests every rounded binade/exponent readout at several small precisions and both interval endpoints, explicit `+∞`, all-equal dominant contributors/negative weights, and tests broken projection, too-small robust margin, and sign-wrong division. This is replay only; the reduction and asymptotic statements are proved above.
