# C908 · Affine-incidence masks are not a dense rectangular black-box corollary

The dense baseline is Przemysław Uznański, [*Thin Matrix Multiplication in O(N²)
Time*](https://github.com/izulin/thinmatmul), dated 16 December 2026.
Verified in the author's [source](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex):
Abstract, Universal Circuit theorem, and the appendix "Biadditive products
and Word RAM algorithms". The theorem is exact and already includes one
integer circuit for arbitrary biadditive products, hence noncommutative
rings. No novelty concerning dense width, including over arbitrary data rings, is attributed to C892–C905,
even when those notes give genuinely different formulas. The cited
theorem computes **all** entries of an M-by-P rectangle. Discarding outputs
from the direct Q²-by-Q² call does not turn its Q⁴ bilinear product price
into Q³. Below is a stronger obstruction to this inference. It is not a
claim that the source's algorithm cannot be altered to handle masks.

## A combinatorial lower bound for dense-call composition

Fix any field K of data coefficients. Let G=(I,J,E) be a bipartite graph
without K_{2,2}. One variable vector x_i in K^w per i and y_j in K^w per j
is independent; the requested output at edge ij is x_i^T y_j.
Define a *physical-rectangle black-box call* by I_c subset I, J_c subset J
and a width h_c>0. For every i in I_c and j in J_c, independently take
linear maps K^w -> K^{h_c} of their own physical input vector. The dense
call materializes the **entire** |I_c|-by-|J_c| usual matrix product;
charge at least its exact bilinear rank, or at least the maximum of its
three flattening ranks. Maps may be singular, vary by row/column and by
call, and need not be coordinate selections. Arbitrary linear mixing of
all produced outputs is allowed, as are overlapping rectangles, computation
of off-mask entries, and any partition of the w lanes. Price is the sum
of the charged products of the dense calls. Counting shared internal
gates of different calls only once is **not** this black-box model;
nor are joint transformations that mix distinct physical rows or columns
before the call. A call specialized to collapsed inputs and priced below
the full dense flattening rank is likewise outside the model.

**Theorem.** Every such exact computation costs at least
$$
 \max\left(|E|,\frac{w}{1+\sqrt w}|E|\right).
$$
Thus **a family of growing widths cannot have leading |E| in this model**.

Write M>=N for the rectangle side sizes (swap names, not product order).
The number e of requested edges inside this rectangle satisfies
$$
 \sum_{i=1}^{M} d_i(d_i-1)\le N(N-1),
 \qquad e(e/M-1)\le N(N-1),
 \qquad e\le M+N\sqrt M .
$$
The first inequality counts an unordered pair of vertices of the small
side at most once, by absence of K_{2,2}. The second is Cauchy–Schwarz;
the positive quadratic root is at most the right side of the third.
The full dense tensor has input flattening M h and output flattening
MN, because each coordinate slice has a nonzero monomial unique to it.
Thus r >= M max(N,h) for this call and
$$
 \frac{eh}{r}\le
 \frac{h}{\max(N,h)}+
 \frac{hN}{\sqrt{M}\max(N,h)}
 \le 1+\sqrt h.
$$
We may replace h by h' = min(h,w) in this inequality: the lower bound
r >= M max(N,h') still holds and the projected rank contributed per
edge is at most h'. For any target edge ij, project the purported
output identity onto the terms using exactly x_i and y_j. A call not
containing both contributes zero. In a call containing both, only the
physical entry ij can contribute to that projected identity (even with
arbitrary mixing after the call). That entry's w-by-w coefficient
matrix factors through K^{h'}, so rank subadditivity implies that the
sum of h' over calls containing ij is at least w. Summing over edges
gives
$$
 w|E|\le\sum_c e_c h'_c
 \le (1+\sqrt w)\sum_c r_c.
$$
The independent |E| lower bound is the output flattening of the masked
map: a monomial at one output has a different physical pair than all
monomials at other outputs. No graph regularity or restriction on the
size of any two rectangles was used.

For the affine mask y=ax+b over the independent label field F_Q, two
distinct physical lines meet at at most one point. Thus there are
Q³ requested edges, and this compiler class needs >= Q³ w/(1+√w)
products, polynomially above Q³ for polynomial width. If every rectangle
must lie entirely in the mask it is a star, and the same projection
argument strengthens the lower bound exactly to Q³ w. These statements
are schematic obstructions only, not intrinsic lower bounds for the
masked tensor beyond its Q³ flattening, and not a novelty determination
against every possible prior result. In particular analytic
selection/pruning inside a dense construction, cross-output bank reuse,
and arbitrary linear row/column embeddings are not ruled out.

## Reproduction

Run `PYTHONDONTWRITEBYTECODE=1 python3 fmm_C908_rectangle_barrier_replay.py`.
This tests every nonempty physical rectangle of the affine masks over
F2 and F3 and randomized larger F5/F7 rectangles, in particular checking
the squared integer inequality (e h-r)² <= r² h whenever e h>r. It also
checks there is no 4-cycle and that exact star rectangles have the
stronger e h <= r. The proof is field-independent; the script only tests
finite label-geometry instances.
