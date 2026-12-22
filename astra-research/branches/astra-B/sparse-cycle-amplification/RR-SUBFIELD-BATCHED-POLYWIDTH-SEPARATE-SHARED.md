# Tighter exact output-linear batch: keep the shared decoder separate

**Refinement of the audited subfield theorem, not a new mask.**
Let \(q=2^m\) and \(Q=q^{256}\). All sufficiently large m, width
\(1\le w\le q^{1/300}=Q^{1/76800}\),
literal one-shot affine mask over \(Q\), every associative unital data
ring. The bound is
\[
  Q^3+O(Q^{3-1/268800}) \text{ paired ordered products},
  \qquad O(Q^3) \text{ all scalar operations}.
\]
Fixed integer scalings are unit-cost. Compared with the first
[output-linear certificate](RR-SUBFIELD-BATCHED-POLYWIDTH.md),
this raises the polynomial width exponent by a factor 285000/76800
while slightly improving the surplus exponent. Both are different
from the all-degree polylogarithmic-total-work result. The strict
linear conclusion here is only over a divisibility subfamily; no
uniform bit-cost or hardware claim.

Use C935's same \(I=(Q/q)^3\) identical affine chart tiles.
Locally use the same binary RR roles \(n=.74m/24.1+O(1)\),
but choose the largest even \(d\le .00865m\) and \(k=2^d\).
The old code bound and conditional-expectation generator apply to
every \(d<n\), not only the old rate .437; the small generator
rate here is \(.00865/(.74/24.1)=.2817\ldots\).
Then per tile:
- private gates: exactly \(q^3\);
- shared gates: \(q^3(w-1)/\sqrt{k}=
  O(q^{3-.0009916666\ldots})\), since \(d/(2m)-1/300\)
  tends to \(.0009916666\ldots\);
- literal bank gates: \(O(q^{3-\eta_B})\) where
  \[
  \eta_B=\log_2(32/17)(.74/24.1)
     -[\log_2(32/17)+\log_2(9/8)](.00865)-2/300
      =.0119898488\ldots .
  \]
Both savings exceed \(1/1050\), implying the stated paired surplus.
The local leading tape and ordered literal products are unchanged.

Batch the fixed input maps with width \(q^2 w\) across all I tile
columns exactly as before. **Do not** put the shared values into
the tile-level fixed decoder. Only the literal bank values use
this decoder; its inner exponent \(3-\eta_B\) lies strictly below
the \(3-3/256\) threshold with gap .0002710988... . The private
value is still one subtraction per physical output.

For the shared values use the same argument as the
[all-degree compiler](RR-ASYMMETRIC-STEERING-ALL-DEGREE-COMPILER.md)
§3: every matching has exactly the same \(k\times(w-1)\sqrt{k}\)
fixed zero-one matrix applying its centered affine-evaluation
labels to its own outputs. Stack the \(Q^3/k\) matching
columns across every tile. In base q the outer exponents tend
to \(a=.00865\), \(b=768-.00865\), so the cutoff is
\(a-a^2/768\). It exceeds \(a/2+1/300\) by .0009915692... .
Consequently its cost is \(O(Q^3)\); all shared gates are paid
once and only once, and this routing introduces no new paired
products. Thin compilers specialize one side to fixed central
coefficients as usual, including at the pregates and both decoders.

The same refinement transfers verbatim to
[general bilinear incidence geometries](RR-BILINEAR-INCIDENCE-GEOMETRIES-OUTPUT-LINEAR.md),
now with fixed total label dimension H≥768 instead of 2850,
paired surplus \(E\,O(q^{-1/1050})\), and width \(q^{1/300}\).
Indeed replace \(3\cdot256\) by H in the outer widths; each strict
thin gap survives for larger fixed H. In particular generalized
twisted-field translation planes of order \(Q=q^{256}\) with
Frobenius q and q² give the same physical exponent as the
affine theorem above. No publication.


Finite replay: run `python3 replay_rr_subfield_separate_shared.py`.
The original GF(16)/GF(4) width-three fixture physically removes all shared
columns from each bank decoder, routes the shared products through
1,024 separate matching columns, and agrees for all 4,096 ordered
outputs on data matrices over F7. It checks the new stage
partition, not the asymptotic thin runtime at finite sizes.
