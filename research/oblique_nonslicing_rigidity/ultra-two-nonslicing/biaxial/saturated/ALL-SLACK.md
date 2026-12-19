# Complete uniform sketch coverage and packing, with or without slack

For ordinary matrix multiplication with an unchanged contracted index, L
prescribed equal leaves with outer dimensions (a,c) can decode the m-by-p
output precisely when their product subspaces span U⊗W. Call this the
**cover** question. The dual **pack** question asks if the sum of those
L subspaces can be direct, meaning all L·a·c sketch measurements are
independent. Work over an infinite field. The decision below is exact and
uses only integer comparisons and decreasing reflections. No asymptotic,
optimal unrestricted rank, or numerical conditioning result is claimed.

## Decision rules

1. In cover mode, a full row space (a≥m) reduces the question to Lc≥p;
   similarly c≥p reduces it to La≥m. Otherwise L·a·c<m·p is impossible.
   In pack mode, an oversized leaf or L·a·c>m·p is impossible. If one
   axis accommodates L disjoint leaves (La≤m or Lc≤p), packing works.
2. If 2m>La, change parameters to (La−m,p;a,p−c) and **switch mode**.
   If 2p>Lc, change to (m,Lc−p;m−a,c) and switch mode. Either step
   reduces m+p. A reflected cover can use a smaller leaf padded by zeros.
3. Otherwise, if both ambient dimensions are at least twice the
   corresponding leaf dimensions, the volume checks in step 1 are
   sufficient for both modes. In the remaining cover case, say m<2a,
   assign each physical column to two calls (Lc≥2p), with each call
   seeing at most c distinct columns. Any pair of generic a-dimensional
   row spaces spans U. The symmetric case uses direct rows instead.
   No residual pack case with m<2a or p<2c is possible: L·a·c≤m·p and
   2m≤La, 2p≤Lc imply both ambient-to-leaf ratios are at least two.

In the two-cover terminal, a concrete assignment writes the p physical
columns twice cyclically and hands out consecutive chunks of length at
most c. No chunk sees a column twice. Choose L distinct lines in K²,
replace each by its tensor product with K^(m−a), and add the common
(2a−m)-dimensional subspace; any two row spaces span U.

## Reflection switches the mode

Use S=⊕ E_i with dim E_i=a; write the row sketch maps together as
X:S→U. If the pooled sketches do not span U, a packing witness may be
lifted to have full pooled row span: choose a complement to the old
image, and assign extra rows via a linear map on ker X onto that
complement. Projection to the old image preserves independence. This
is available whenever La≥m; the other cases terminate in step 1.
A cover already has full pooled row span. Put K=ker X. If N_i=W_i^⊥,
then the kernel of the restriction

    Q : ⊕(E_i*⊗N_i) → K*⊗W*

has dimension m·p−rank(span of the original product spaces), because
its elements descend exactly to annihilators of that span. Consequently

* original cover ⇔ Q is injective ⇔ reflected product spaces pack;
* original pack ⇔ Q is onto ⇔ reflected product spaces cover.

For the forward realization, the image of E_i* in K* can be used as the
new row space. Injection forces each image to have full dimension a.
Surjection permits smaller images, which can be enlarged to dimension a
when a≤dim K, or billed as a padded whole-row leaf otherwise. Conversely,
start with a reflected witness and maps from E_i* onto each reflected
row space. In reflected pack mode, if the pooled row span is small, the
same linear lifting on the kernel fills K* without disturbing independence.
Taking the quotient S/K reverses the construction. In original cover mode
any deficient dimensions of individual row maps may be enlarged or padded;
in original pack mode Q being surjective already forces nominal product
rank L·a·c. This argument and the volume/slab tests work over every field.
Only the generic terminal or lack of enough slopes in the two-cover
terminal requires separate finite-field care.

## The balanced generic rank is min(m·p,L·a·c)

Assume m≥2a and p≥2c. Let q=a/m and r=c/p. A generic family of row
spaces is semistable in the following elementary sense, provided
Lq(1−q)≥1: for every S⊆U,
Σ dim(U_i∩S)≤Lq dim S. Use the same Schubert codimension and strict
Jensen inequality given in [the saturated proof](README.md). The column
counterpart has the analogous condition Lr(1−r)≥1.

**Cover.** If Lqr≥1, both semistability hypotheses hold. For a fixed
nonzero rank-d annihilator, put j equal to the average rank of its
restriction to the row spaces. As in the saturated proof qd≤j≤(1−r)d.
The sum of incidence codimensions is at least L C(j), with
C(j)=(a−j)(d−j)+c j. In the general case the algebra is

    L C(j) − d(m+p−d)
      = L[(a−j)((1−r)d−j) + r(p−d)(j−qd)]
        + (Lqr−1)d(m+p−d) ≥ 0.

Since rank-d annihilators up to scalar have one less dimension, the bad
incidence cannot be dense. This proves generic cover.

**Pack.** It suffices to prove packing at L=floor(1/(qr)); fewer calls
are obtained by taking a subset. This L is at least four. If L=4, four
disjoint coordinate quadrants are enough. Otherwise L≥5 and q,r each
belong to (2/(L+1),1/2]. Concavity gives
Lq(1−q), Lr(1−r)≥min(2L(L−1)/(L+1)²,L/4)≥1. Thus the same generic
semistability applies. Write the row and column encoders as concatenated
matrices X,Y with each call contributing a separate block. A dependency
is a nonzero block-diagonal matrix T (block shape a×c) with XTYᵀ=0.
Let d_i be the ranks of its blocks and d their sum; up to a global scalar
these T have dimension

    Σ d_i(a+c−d_i)−1 ≤ d(a+c)−d²/L−1.

For fixed T, put e=rank(TYᵀ), f=rank(XT). The nonzero subspaces formed by
Y_i applied to the row space of T_i are contained in an e-plane, and
similarly the X_i applied to its column space are contained in an f-plane.
Thus by the two semistability bounds d≤Lr e and d≤Lq f, while XTYᵀ=0
forces e+f≤d. Put x=e/d. We have 1/(Lr)≤x≤1−1/(Lq), so x≥q and
x≤1−r. Imposing e on Y has codimension (p−e)(d−e), since T has rank d;
imposing X kill the resulting e-plane adds me. The codimension minus
the affine T-dimension bound is

    d[p(1−r−x)+m(x−q)] + d²[x²−x+1/L].

Here p≥dx because e≤p, and m≥d/(Lq) because d≤La. Substitute these
bounds into the two nonnegative linear coefficients to obtain
at least d² x[1/(Lq)−r]≥0. As before projectivizing T saves one dimension,
so a generic dependency cannot exist. This proves packing. All incidence
calculations are over an algebraic closure and descend as the required
rank minor is defined over the field; infinitude guarantees a point.

The hypothesis of symmetry is just equal prescribed scalar dimensions of
leaf sketches; the actual subspaces are not constrained by a cyclic group
or by coordinate support. Rectangular rank wins are computed using existing
verified leaves, so this is not a new scalar-rank lower bound.

### Replay and new covered formats

`general.py` implements the decision. It cross-checks the saturated closed
form for every saturated tuple in its grid, and the volume-only theorem on
both balanced sides. `general_gains.json` scores surviving exact recipes
from the already verified leaf menu against the same prior cap-96 closure.
It contains 117 distinct shape bounds, including previous witnesses; they
are theorem-backed compositions, not 117 expanded coefficient checks or
117 global records. The strongest raw composition shown is (26,45,62), at **33,700** versus
**34,871**, using four copies of the (26,26,27) rank-8,425 seed. Its reflection
descent ends in whole-column coverage on a size-11-by-1 core. The 31×5
inflated core has 156 measurements for 155 output entries. The exact
integer decoder discards one measurement (an 18-entry block after
inflation). A row/column permutation aligns seed output factors with this
block, eliminating 33 terms. The final explicit bound is **33,667**,
saving 1,204 against the same pinned strongly closed comparator. Its
5,262,051,600 exact coefficient equations and three noncommuting-block
tests all pass. The 6.25 MB gzip is local-only; the integer core, seed
permutations, emitter, and hash allow independent reconstruction.

From `ultra-two-nonslicing/`:

```
python3 -B biaxial/saturated/construct_slack.py >/tmp/core62.json
python3 -B biaxial/saturated/emit.py /tmp/core62.json ../../../schemes/26x26x27_m8425_Q.txt.gz /tmp/62x26x45_m33667_Q.txt.gz 26 biaxial/saturated/gauge_62.json
c++ -O3 -std=c++17 -Wall -Wextra -Werror biaxial/verify96.cpp -lz -o /tmp/fmm-check96
/tmp/fmm-check96 /tmp/62x26x45_m33667_Q.txt.gz
```

The decision's negative results hold over every field by extension to
its algebraic closure. At a positive balanced terminal over a finite
field, field size greater than max(a,c) is sufficient: a nonzero desired
rank minor has individual degrees at most c in every row-sketch entry
and at most a in every column-sketch entry. Grid interpolation then
finds a nonzero specialization in the field. At a two-cover terminal,
a sufficient condition is |K|+1≥L for the distinct projective lines.
These sufficient bounds need not be necessary over small finite fields.
The three explicitly constructed cores in this directory admit integer
left inverses, and require no field-size condition on the *sketches*.
