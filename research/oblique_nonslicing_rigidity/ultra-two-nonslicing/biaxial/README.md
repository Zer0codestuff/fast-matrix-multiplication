# Simultaneously coded outer axes in ordinary matrix multiplication

This work uses exact linear sketches of **both** outer index spaces and a
linear decoder on the output. It does not change the contracted-index
mathematics. All reported product counts are unconditional rational upper
bounds, not unpublished-global-record or running-time claims.

| Target up to permutation | Products | Reclosed local comparator | Saving | Verification |
|---|---:|---:|---:|---|
| 26×39×72 | **33,700** | 34,546 | 846 | Explicit factors; 5,330,168,064 coefficient equations, 0 violations, 3 noncommuting-block tests |
| 26×38×92 | **42,125** | 43,188 | 1,063 | Independent exact sketch-rank certificate composed with a verified leaf |
| 28×42×77 | **41,094** | 41,505 | 411 | Explicit factors; 8,199,664,704 coefficient equations, 0 violations, 3 noncommuting-block tests |

All use known exact local leaves. The 33,700 and 42,125 bounds use
`schemes/26x26x27_m8425_Q.txt.gz`; the 41,094 bound uses
`schemes/28x28x29_m10277_Q.txt.gz`. The first and third have small integer
encoders/decoders (only 0, ±1 for the printed regimes). Their leaves need
rational arithmetic. The comparator (`prior_code_fixedpoint.json`) first
combines the earlier cap-96 tables, even including plausible archived local
headers, then alternates all previously tested single-axis uniform-width
coding with split, crop and Kronecker closure until no additional entry
improves. This deliberately strong *cost comparator* is not a guarantee of
individual validity/provenance of every comparison entry and does not
exclude unknown constructions. It does include the previous 160 and
30,831 coded examples. A preliminary 33,700 candidate for 26×47×59
fails this stronger comparison (33,671); its valid sketch is retained only
as a control, not an improvement claim.

## General upper bound with a division-free decoder

Let L≥3, a≥1, r≥a, and 2r≤La≤(L−1)r. Put p=L−1 and m=La−r. Over any
associative ring, the construction gives the rank inequality wherever the
component algorithms exist:

    R(m,s,pb) ≤ L · R(a,s,(p−1)b).

Start with L groups of a left-index slots, one group per call. Split the
La slots into r buckets by their indices mod r; each bucket has between
two and L−1 slots and hits each call at most once. In each bucket keep
all but one slot as independent physical rows of A; supply the omitted
slot as the negative sum of the others. This realizes m physical rows.
Write B as p column slabs of equal width b. Call i<p uses all its B slabs
except slab i; call p uses the p−1 differences Bj−B(p−1) for j<p−1.
Together each call is just one ordinary (a,s,(p−1)b) multiplication.

To decode, fix a bucket and one coordinate within the b-wide column slabs.
For each slot in the bucket its hypothetical full output vector is in
K^p, and the sum of those vectors across the bucket is zero. Its call
reveals the vector up to a scalar multiple of n_i, where the p ordinary
n_i are the coordinate vectors and the final n_p is the all-one vector.
Any proper subset of these p+1 directions is independent: if it contains
the all-one vector, use a missing coordinate to determine that component
first, then subtract it to determine the other components. This procedure
uses only 0, ±1, so it actually works over additive groups, including the
additive group of any block ring. Determine the missing scalars by imposing
zero sum across the bucket, then recover every physical output entry.

The 33,700 construction sets L=4, a=27, r=36, b=13, s=26. Every bucket
has exactly three slots, so local decoders are 6×6 unimodular matrices.
The 41,094 construction starts from a 41,108-product raw composition that sets L=4, a=29, r=39, b=14, s=28. Some buckets
have two slots; the same direct decoder works. One resulting measured 14-entry output block is redundant. Swap the designated leaf output row into that slot (and permute the same A rows); 14 individual products whose output factors are then zero disappear. The full 41,094 factors are local-only because the gzip exceeds five million bytes; the emitter, hash and exact receipts suffice to reproduce them. This formula is optimal
in number of calls for its saturated parameter instances within the exact
same leaf inventory, by output-space dimension alone (not a general
matrix-multiplication lower bound).

## Why it really needs two coded axes

In the one-axis direct row-selection model with these exact same L calls,
every row must receive at least ceil(pb/((p−1)b))=2 calls. That requires
La≥2m. In the 72×39 oriented case, 108<144. In the transposed one-axis
control with direct columns, each column must receive at least ceil(m/a)=3
calls, requiring L(p−1)b≥3pb. Here 104<117. Both controls fail. This does
not exclude other prices, leaf shapes, or mixed/recursive exact algorithms.
The modularly certified 38×92 oriented target also fails both corresponding
checks: 130<152 and 135<184. Unlike the division-free family, its arbitrary
binary sketches are selected by full modular rank and may require nontrivial
rational decoder coefficients.

## General-output obstruction on the 313 benchmark

The results in the parent directory in fact allow **any linear output
decoder per call**, not merely sandwich maps on the output. Each call still
uses separate rectangular sandwiches to encode A and B. To see the
extension, let U_i and W_i be the row and column coefficient spaces, and let
Y_i be the composed map on the contracted coordinate (rank no greater than
the billed dimension). In the reshuffled operator the call is of the form
K_i⊗Y_i, where K_i may mix outside indices arbitrarily but its image is
contained in U_i⊗W_i. It follows that its reshuffled image is still contained
in the product envelope U_i⊗im(Y_i)⊗W_i. The span bounds and exact DPs in
`../oblique.py` and `../verify_319.py` bound precisely the span of these
product envelopes, not a particular output factorization. Thus the rational
7×7×9 minimum remains 320 for proper independently billed calls with fully
linear output decoding; the exact attained 313-budget reshuffled rank is
still 431 of 441 and the same closed-minor bound holds in the border. This
includes the general two-axis coding model above. It does not address
arbitrary input maps, individual-term sharing, or the unknown rank of
any table entry.

### Offline reproduction

From `ultra-two-nonslicing/`:

```
python3 -B biaxial/emit_biaxial.py ../../../schemes/26x26x27_m8425_Q.txt.gz /tmp/72x26x39_m33700_Q.txt.gz 27 26 13 4 36
sed 's/in.size(64)/in.size(96)/g' ../../../verify.cpp > /tmp/verify96.cpp
c++ -O3 -std=c++17 -Wall -Wextra -Werror /tmp/verify96.cpp -lz -o /tmp/fmm-check96
/tmp/fmm-check96 /tmp/72x26x39_m33700_Q.txt.gz
python3 -B biaxial/emit_biaxial.py ../../../schemes/28x28x29_m10277_Q.txt.gz /tmp/77x28x42_Q_gauge.txt.gz 29 28 14 4 39 2 19 28
/tmp/fmm-check96 /tmp/77x28x42_Q_gauge.txt.gz
python3 -B biaxial/verify_mod2.py
```

The original verifier caps each dimension at 64; the sole change to the
copied verifier is this cap. The modular certificate checks all sketch rows
over F₂, hence gives an odd nonsingular minor and full rational rank. The
seed itself is not asserted to work in characteristic two. Its composition
certificate is not a full expanded factor audit.

### Unequal row loads

The proof uses only that no bucket contains two slots from the same call,
not that calls have equal row dimensions. With positive slot counts a_i,
put T=Σ a_i and m=T−r. Under r≥max a_i and 2r≤T≤(L−1)r, the identical
cyclic bucket rule gives

    R(m,s,(L−1)b) ≤ Σ_i R(a_i,s,(L−2)b).

`unequal.cpp` exhausts the verified finite leaf menu for dimensions≤96,
L≤12 and the stated slot inequalities. It finds **ten** strict-price
improvements against the reclosed single-axis menu, including five whose
cheapest template uses genuinely unequal widths. E.g. 28×42×76 uses row
loads 27,29,29,29 and costs 40,565 vs 40,876. These are exact certified
compositions: `verify_unequal.py` independently checks source hashes and
15,518 scalar decoder equations.
This composition list overlaps earlier equal-width results; don't add its count to earlier lists indiscriminately.
