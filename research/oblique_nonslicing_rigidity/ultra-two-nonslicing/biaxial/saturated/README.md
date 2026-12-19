# Complete classification of saturated uniform product-space sketches

The model is ordinary matrix multiplication with an unchanged contracted
index. Use L subcalls with a-dimensional row sketches and c-dimensional
column sketches. Their measurements decode an m-by-p product if and only if

    Σ_i U_i ⊗ W_i = U ⊗ W,

where dim U_i=a and dim W_i=c. This follows by viewing each output entry as
an independent linear coordinate: each call measures every product of
one of its row forms with one of its column forms. There are L·a·c scalar
output coordinates. This note classifies the **saturated** case L·a·c=m·p
with no measurement slack. The result is not unrestricted matrix rank.

## Classification

Start with positive integers (m,p;a,c;L), L·a·c=m·p. A leaf must fit its
ambient dimensions (a≤m, c≤p). If a=m or c=p, ordinary slabs give a solution
over every field. Otherwise repeat:

* If 2m>L a, replace (m,p;a,c) by **(L a−m,p;a,p−c)**.
* If 2p>L c, replace the tuple by **(m,L c−p;m−a,c)**.
* If neither holds, stop at a **balanced** tuple.

An overlarge leaf at any step proves impossibility over every field.
A slab at any step proves existence over every field. A balanced terminal
proves existence over every infinite field. For a finite field it is
sufficient that the field has more than max(a,c) elements **at the balanced
terminal**. This criterion does not exhaust small finite fields at balanced
terminals; the explicit integer examples below work over every field.
The sum m+p decreases through every reflection, so the procedure terminates.

For three calls the only normalized pairs (m/a,p/c) are (1,3), (3/2,2),
and their transposes. For four calls, transpose so x=m/a≥2: exactly
x=2 or **x=2+2/j**, j=1,2,…. The three- and four-call statements hold over
all fields. Indeed the only balanced four-call tuple has normalized
pair (2,2), and direct quadrants work. To verify the infinite series,
set d=x−2. When 0<d<1, a pair of legal reflections sends d to d/(1−d).
Thus 2/d decreases by two, and the only successful terminal values of
2/d are 1 and 2 (corresponding to x=4 and x=3 respectively).
The three-call rule follows by one reflection to a slab or immediate
reflection obstruction. `classify.py` replays the formulas for every
saturated parameter tuple with ambient dimensions at most 30.

### Why reflection is an equivalence

Use distinct abstract copies E_i of the row-leaf space and let S=⊕ E_i.
The row encoders give a surjection S→U with kernel K. Write N_i=W_i^⊥
in W*. An annihilator of Σ U_i⊗W_i is exactly a linear map U→W* that
sends U_i into N_i. Such a map pulls back to an element of
⊕(E_i*⊗N_i) that restricts to zero on K. Hence the row/column sketches
span precisely when

    ⊕(E_i*⊗N_i) → K*⊗W*

(the sum of restrictions to K) is injective. Its two sides have equal
dimensions because of saturation. If it is invertible, each E_i* has
full rank a in K* (N_i is nonzero). Therefore those images and the
N_i solve the reflected problem. Applying the same argument to the
reflected problem reverses the transformation (the reflected column
leaves are proper since c>0). The analogous column step is by symmetry.
This proof never divides by a field-dependent scalar.

### Balanced terminal: elementary generic existence

Here m/a and p/c both belong to [2,L/2], so q=a/m and r=c/p lie in
[2/L,1/2], Lqr=1, and Lq(1−q), Lr(1−r)≥1. Work temporarily over an
algebraic closure. Generic U_i satisfy the dimension inequality

    Σ dim(U_i∩S) ≤ Lq dim S     for every subspace S of U.

For fixed S of dimension h, requiring intersection dimension j_i has
codimension j_i(m−a−h+j_i) in the Grassmannian of a-planes; this follows
by choosing the intersection and then the graph modulo S. The sum is
convex in the j_i. At their mean qh its Jensen lower bound is
Lq(1−q)h(m−h)≥h(m−h), and the quadratic strictly increases above qh
in the allowed range. Thus for any violating intersection dimensions
the codimension strictly exceeds the h(m−h) choices of S. A finite
union of such incidence loci has smaller dimension than the full
parameter space. The analogous bound holds for generic W_i.

Suppose a nonzero annihilator Z:U→W* has rank d. Let j_i=dim Z(U_i).
The row dimension inequality applied to ker Z gives mean j≥qd. Let k_i
be the dimension of the restriction of W_i to im Z. The column dimension
inequality gives mean k≥rd, while orthogonality Z(U_i)⊥W_i gives
j_i+k_i≤d. Therefore qd≤mean j≤(1−r)d. For fixed Z and fixed
j_i, the per-call incidence codimension is

    C(j_i)=(a−j_i)(d−j_i)+c j_i.

The first part imposes dim Z(U_i)=j_i; the second makes W_i orthogonal
to the resulting j_i-plane. Jensen bounds the combined codimension
below by L C(j), j the mean. Direct expansion using Lqr=1 gives

    L C(j) − d(m+p−d)
      = L[(a−j)((1−r)d−j) + r(p−d)(j−qd)] ≥ 0.

All factors on the right are nonnegative. Nonzero rank-d maps up to
scalar have dimension d(m+p−d)−1. Thus even after varying Z the incidence
has strictly smaller dimension than the product of Grassmannians.
Taking the finite union over ranks and dimension profiles proves that
some arrangements span; equivalently the square sketch determinant is
a nonzero polynomial. Over an infinite field a nonzero polynomial
cannot vanish at every point. Over a finite field the same holds when
the degree in each individual variable is below field size, by repeated
univariate interpolation. Each row-sketch entry occurs in at most c
measurement rows and each column-sketch entry in at most a, giving the
claimed sufficient finite-field bound. The geometry and polynomial
argument use no characteristic-zero assumption.

## New checked matrix products

| Format up to permutation | Rational products | Reclosed prior comparison | Gain |
|---|---:|---:|---:|
| 26×39×90 | **42,125** | 43,215 | 1,090 |
| 26×40×65 | **31,788** | 32,176 | 388 |

* **26×39×90** uses five calls to the existing (27,26,26) rank-8,425
  factors. Remove common index inflations 9 and 13 to get a 10×3 sketch
  with 3×2 leaves. Two reflections reach the 5×2 case with 2×1 leaves.
  The simple terminal is a five-cycle of coordinate edges paired with
  the distinct consecutive lines e0,e1,e0,e1,e0+e1. Reflected encoders
  and decoder have entries only 0, ±1. The contracted 26 side is untouched.
* **26×40×65** uses four calls to (26,26,25) rank 7,947. Remove common
  inflations 13 and 5 to get a 5×8 core with 2×5 leaves. Three reflections
  reach coordinate slabs. Again all encoders and decoders are 0, ±1.

These are exact constructive upper bounds over the leaf's field (rational
for these seeds). They are not claims of global rank records, wall-clock
speedups or historical priority. The comparison is the same local cap-96
closure under crops, splits, tensor products and prior one-axis coded
methods. `price_scout.txt` lists all strict saturated-price cases encountered
using the verified local leaf menu, with orientations shown separately.

### Replay

Run in the parent directory `ultra-two-nonslicing`. As elsewhere the ordinary
verifier's dimension cap is raised in a *copy*, not the owner's source.

```
python3 -B biaxial/saturated/classify.py
python3 -B biaxial/saturated/verify_core.py
python3 -B biaxial/saturated/construct.py 90 39 27 26 5 >/tmp/core90.json
python3 -B biaxial/saturated/emit.py /tmp/core90.json ../../../schemes/26x26x27_m8425_Q.txt.gz /tmp/90x26x39_m42125_Q.txt.gz 26
python3 -B biaxial/saturated/emit.py biaxial/saturated/core_65x40.json ../../../schemes/25x26x26_m7947_Q.txt.gz /tmp/65x26x40_m31788_Q.txt.gz 26
c++ -O3 -std=c++17 -Wall -Wextra -Werror biaxial/verify96.cpp -lz -o /tmp/fmm-check96
/tmp/fmm-check96 /tmp/90x26x39_m42125_Q.txt.gz /tmp/65x26x40_m31788_Q.txt.gz
```

Both core inverse checks use integer arithmetic. The expanded 42,125-product tensor passed all 8,328,387,600 exact
coefficient equations, and the 31,788-product tensor passed all
4,569,760,000. Each also passed three noncommuting-block tests. Both
have separate verification receipts and uncompressed hashes. Anything
above the repository's 5,000,000-byte limit is retained locally, not staged.
