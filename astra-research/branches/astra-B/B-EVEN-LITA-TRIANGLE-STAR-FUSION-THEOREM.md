# Even LITA: an 8+3 pair identity and cubic masked-star rebate

Let P=Y0+Y2, Q=Y1+Y3, D=Y0+Y1, S=Y2+Y3 in the signed
stock even chart. In this note A,C are the two fixed trace factors,
and the middle B factor is free. On a directed three-cycle of
ordinary labels impose only P_A=0 and P_C=Q_C=0 along its arcs.
The even stencil has six mixed triangle tags (three rotations and
two colours) plus two cubic tags. The sum of their A⊗C dyads,
using + for mixed and − for cubic, is exactly

    −Σ_(i→j in the cycle) Q_A(i,j) ⊗ D_C(i,j).

For a direct proof, write on successive arcs e the A colors
(a_e,b_e,−a_e,d_e) and C colors (x_e,y_e,−x_e,−y_e). The two
mixed terms for a cyclic rotation pair

    (−a_e−a_(e+1)+b_(e+2)) ⊗ (y_e−x_(e+1)−x_(e+2)),
    (b_(e+1)−a_(e+2)−d_e) ⊗ (x_e−y_(e+1)−y_(e+2)).

Summing and subtracting the two cubic pairs
(Σa)⊗(Σx) and (Σd)⊗(Σy) cancels the off-arc terms and leaves
`−Σ_e(b_e+d_e)⊗(x_e+y_e)`. Nothing depends on the number of
ordinary labels. The same computation holds for the reverse
orientation. Each RHS pair is already present in native ordinary
edge **prototype 0, rotation 1**: its A factor is Q_A and its C
factor is `−Y2−Y3 = D_C`, with unit weight. Thus each orientation
supplies one exact **8+3** pair relation. Reuse its three edge
recipients while removing one distinct coprime triangle pivot.
All face pivots are in different oriented triangle packets, and
no relation uses another packet's triangle pivot; the shared edge
factor updates therefore sum without order sensitivity.

For orientation relations involving no edge terms, the coefficient
map is ordinary directed triangular circulation. For s≥5 its rank
is (s−1)^2: symmetric edge-space rank is C(s,2) (fix a vertex in the
triangle incidence equations), antisymmetric cycle rank is
C(s−1,2). Hence the pure triangle kernel dimension is
`2 C(s,3)−(s−1)^2`. At s=6 this is 15. The remaining 25 exact
pair dependencies are those involving edge recipients. Independent
finite Gram over F65521 plus exact rational lifting recovered all
40 on the 16³ wide-mask example (1,847→1,807); no guess about
small-field nullspaces is needed for either the identity or the
physical witness.

## Uniform guaranteed compatible mask price

Choose S⊆{1,…,d−1}, |S|=s≥3, reference 0. Put
`r_i=e_i+e_(d+i)`, `u_i=e_i−e_0`, `v_i=e_0−e_(d+i)`.
On leg A, a star rectangle `span(r_S) × span(u_S)` makes P_A=0
on selected arcs. On leg C use `span(r_S) × span(u_S,v_S)`;
this makes both P_C=Q_C=0 (inner differences are linear
combinations of the stated columns). On the shared axis the
row-vs-col pair evaluations of u_i and v_i are +δ and −δ. Add
the earlier u_i to v_i before extending the coordinate basis,
so the s pivot columns are assigned exactly to the same s slots
as A rows, and the other s columns enter the kernel. This is a
compatible pair of literal physical holes A s×s and C s×2s,
with the A row slots contained in C's common-axis column slots.
B remains unmasked until after the exact pair rewrite.

Before the pair rewrite the ordinary drop count is:

- A upper slots: 2s²;
- C upper slots: 2s²; C lower slots: s(s−1); C cross-star slots:
  s(s−1).

These are disjoint from all face pivots and edge recipients.
The upper slots suppressed by the original (0,1) Γ calibration
cannot occur here, since every selected star label avoids 0.
All original face factors can be seen as nonzero on the new
inputs: varying the raw antisymmetric row direction
`e_i−e_(d+i)` at any off-diagonal selected entry keeps every
prescribed star mask and gives a nonzero coefficient on the
respective arc. The ordinary edge recipient factor Q_A remains
visible because A's chosen columns contain no lower directions;
D_C remains visible on the same row-antisymmetric perturbation,
and B is whole. One can thus remove one factor per oriented
triple without paying for a new edge slot. The exact upper bound is

    R_even(2d) − (6s²−2s) − 2 C(s,3).

Extra physical mask cells can be imposed after the rewrite.
`E35_even_triangle_star_pair_install.py` installs each sparse
relation after checking **all its projected pair coefficients**
and publishes nothing. For d8,s6 this gives **2,228→2,024→1,984**,
with 40 installed sparse relations, all 16,777,216 exact Brent
coefficients and three exact blocks zero. See
`16x16x16_m1984_Q_B-EVEN-TRIANGLE-STAR-PAIR-s6-certificate.json`.
The masks are different from the heavier 1,807 example; the two
ranks are not directly comparable.

The first matched outer sweep charged this basic stand-alone
family to seven complete palettes, comparing to both stronger
lower/boundary star prices and capped archived portfolios. It
found 17,236 same-stencil priced gains in 7,612,904 cases but no
full-shape strict result, so the uniform cubic saving does not
by itself establish an outer frontier. Data in
`B-EVEN-TRIANGLE-CUBIC-OUTER-7.json`. The promising continuation is
to retain the ordinary extra stars in the same gauge before
charging the triangular correction, rather than replacing their
price with a different stand-alone mask construction.
