# Exact 7×7 matrix multiplication in 248 integer bilinear products

The constructor emits **248 products of an integer linear form in
A by an integer linear form in B**, followed by integer
recombination. This is two fewer than the current 250-product
split-integer benchmark in the Perminov catalogue. It is not a
claim about rational rank (246 is published), ternary-only rank,
commutative mixed-input product counts, speed, or optimality.

## Replay

From this directory:

    python3 -B construct248.py 7x7x7_m248_Z_standalone.fmm

Only Python's standard library and integer248-data.json are
needed. The constructor uses exact arithmetic. It checks all
4,096 Brent equations of the transformed 4×4 block before and
after deletion, and all 117,649 equations of the final 7×7
formula. The independent project C++ verifier likewise reports
248 terms, denominator one, zero violations, and three
noncommuting-block trials. The maximum absolute coefficient of
this particular witness is two. No artifact was uploaded.

## Construction

The public Orly/aviv-stack rational 246 formula has 154
integral anchors followed by an integral residual with a
rational 44+44+4 presentation. The separately verified identity
in the parent directory expresses that same residual as
two integer-linear images of the ordinary 4×4 multiplication
tensor with one missing B entry, plus a shared four-dimensional
seam. More explicitly, write N for ordinary 4×4 multiplication
with B[3,3] set to zero (zero-based). Then:

    MM7 = integral_anchor154 + Phi0(N) + Phi1(N) + gamma * I_seam.

Phi0 and Phi1 are three-mode integer embeddings, not an
assumption about physical coordinate cropping. Their A and C
images agree on a four-dimensional seam, with opposite signs in
the A image and identical signs in the C image. The B maps have
15 columns each. Gamma is the physical B coordinate (3,3).
The payload extraction script makes the equality explicit and
checks it coefficient by coefficient against the native source.

Start with two interleaved factors of ordinary Strassen 2×2,
giving 49 terms for a 4×4 multiplication. In zero-based
nested product order, terms 8, 11, 29 and 32 share one common
physical right line in their A factors and one common physical
left line in their C factors. The two line representatives are
(1,1,1,1) and (1,-1,-1,1). Their remaining A and C physical
directions form an integral biorthogonal four-frame. Three
integer unimodular physical gauges in the payload send those
two common lines to index 3 and those four biorthogonal
projectors to the same four seam projectors in both embeddings.
This is a change of basis of ordinary MM4; there is no
division on the input or output coefficients.

Now set the core B[3,3] to zero. The 45 other terms have zero
coefficient there already. The distinguished four terms,
after this projection, each still have an A/C dyad which is
a signed integer multiple of one of the four seam projectors.
Their encoders can be incorporated into four shared products,
together with gamma, between the two cores. This spends
154 + 45 + 45 + 4 = **248** products. In particular it does
**not** assert that N by itself has a 45-product integer
formula. The 45-product computation is correct *modulo* the four
existing seam dyads; those components are added back once in
the shared decoder.

The construction uses only integer linear encoders/decoders,
and products have the order A-form then B-form. It therefore
works over arbitrary associative rings with the usual central
integer scalars, including matrix blocks. It does not merely
pass commutative numerical tests.

## Historical comparison and attribution

Current primary benchmark entries (checked December 19, 2026):
- Perminov's status table lists 7×7 at Q=246 and Z=250; the
  repository's native integer 250 and rational 246 files were
  both verified coefficient by coefficient.
- The Solven catalogue's explicit split integer entries for
  both Perminov and Stapleton are 250. Its 249 entries have
  fields F3/Q/R/C and do not claim Z. Its numerically lower
  Waksman 235 listing is commutative-only: the implementation
  forms products with both A and B in each of the two factors
  and uses a half in the decoder. Those are not split bilinear
  products.
- The current Aviv-Stack source tree gives the native 246
  rational formula, not an integer 246 or 248.
- The direct Lille size page materializes its older rational
  249 recursive formula; the wider summary records 246 as a
  rational upper bound. Neither makes a smaller integer claim.

Snapshot URLs and checksums are recoverable from the extraction
sources and benchmark-audit.json. This supports a new exact
split-integer upper bound relative to the audited public
benchmark, rather than a theorem that no earlier unpublished
or unindexed algorithm existed.

The 154 integer anchors and the seam/interface geometry are
extracted from Orly's public 246-product rational scheme,
as distributed at Perminov commit
b764e5cabd3f215af00368b3f06a16319b82cae9. The 49-product
integer core is the square of classical Strassen.
The new step is the simultaneous integer alignment and
reuse of the four seam products, with verified exact integer
embeddings. Nothing was pushed or published.
