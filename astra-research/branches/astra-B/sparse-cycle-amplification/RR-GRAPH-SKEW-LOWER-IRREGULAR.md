# A degree-sensitive exact lower bound on graph masked multiplication

**Scope and prior reduction first.** For a bipartite graph G with
E edges and m nonisolated right vertices, write \(T_{G,w}\) for the
width-w physical mask tensor; set \(q=w-1\). The results below
are **exact rank over every field**, not border rank or evidence
of a dense exponent separation. The leading regular width-two
claim is **already a simple consequence of known dense work**:
if each right degree is at least n, restricting A's physical row
axis to an n-dimensional Vandermonde space gives a tensor whose
output image has dimension nm and which is isomorphic there to
\(\langle n,w,m\rangle\). Each column's neighborhood evaluation
is injective and it has an independent output coefficient space,
so one simply changes its output basis. If the original tensor
is concise in C of dimension E, and the restriction has output
image \(C'\) of dimension nm, choose E−nm original terms with
C-factors independent modulo \(C'\), and quotient out their span.
They vanish, \(C'\) injects, and the restricted tensor remains
isomorphic. This proves
\[
                         R(T_{G,w})\ge E-nm+R(\langle n,w,m\rangle).
\]
In particular [Yang v3](https://arxiv.org/html/2609.14393v3)
already implies \(R\ge E+2m+n-3\) for \(w=2,m\ge n\ge4\);
it gives \(Q^3+2Q^2+Q-3\) on the literal affine mask.
For \(w>2\), the analogous restriction and rank-lift inequality
on the B mode after deleting the other A lanes adds
\((w-2)m\). Do **not** present those regular bounds as new.

What follows is the directly adapted **degree-sensitive** graph
form of the commuting-diagonal and skew arguments of Shitov and
Yang, covering patterns where low-degree columns cannot be
ignored. If a set S of right vertices has degree at least \(d+1\)
(\(d\ge1\)), then
\[
 R(T_{G,w})\ \ge\
 E+qm+\left\lceil
       \frac{dq|S|}{qd+\max(1-q(d-1)/2,\,0)}\right\rceil.      \tag{G1}
\]
Thus for width two the contribution in addition to the generic
\(E+m\) base bound is at least \(\lceil |S|/2\rceil\) when the selected
columns have degree at least 2, at least \(\lceil 4|S|/5\rceil\)
at degree at least 3, and \(|S|\) at degree at least 4.
For \(w\ge3\), degree at least 3 already contributes all \(|S|\).
For the full set \(S\) of right vertices, \(d\le qm\), and
\(q(d-2)\ge2\), the refined argument additionally gives
\[
                         R\ge E+wm+\lceil d-1-1/q\rceil.      \tag{G2}
\]
At width two this is the dense-transfer bound above; for greater
width the affine specialization differs by only one from that
regular dense transfer. Neither formula gives an asymptotic
multiplicative breakthrough above the leading E. No novelty
claim is made beyond the explicit irregular adaptation.

## 1. Graph Vandermonde normalization

Work over an algebraic closure, since any base-field exact
decomposition extends without increasing rank. In a rank-R
decomposition write the bilinear map as \(W D(A) Z(B)\), where
\(D(A)\) is diagonal of the first-factor forms, Z the right
input linear map and W the output map; no first factor is
zero (otherwise delete the term). W is surjective because an
edge coordinate unit can be obtained by a single active lane
and endpoint pair. Z is injective because every column has an
incident edge. Drop isolated left vertices.

Choose a generic physical row vector \(u_0\) with all
coordinates nonzero and with each polynomial
\(\alpha_r(u_0 p)\) in the row covector p not identically zero:
for each nonzero \(\alpha_r\), at least one of its restrictions
to a width coordinate is a nonzero row functional, so a finite
union of proper subspaces is avoided. This step is **before**
choosing the auxiliary row chart, not an arbitrary prior
Vandermonde with possible identically vanishing first factors.
Choose pairwise different field elements \(z_a\) indexed by
left vertices. Set
\(u_i(a)=u_0(a)z_a^i\), \(0\le i\le d\), and
\(V=\operatorname{span}(u_0,\ldots,u_d)\).
Restriction to the neighborhood of each column in S is
injective on V by the Vandermonde determinant.

For (G1) choose p generically so \(D(u_0p)\) is invertible.
For (G2) all columns are in S and one can **also** insist
that for each nonzero B,
\(\{D(u_i p)Z(B):0\le i\le d\}\) is independent.
Indeed fix B, choose any nonzero physical column j of B,
and select a p with \(p B_j\ne0\). Then at the edges into
that column any nonzero linear combination \(u\in V\) yields
a nonzero \(W D(up) Z(B)\); this makes \(u\mapsto D(up)Z(B)\)
injective. Whether this holds depends only on the support of
\(Z(B)\), not its nonzero values: coordinatewise multiplication
by those values just rescales the nonzero coordinates. Hence
for each realized support at least one maximal minor is a
nonzero polynomial in p. There are finitely many supports.
Avoid their zero loci along with those for invertibility.
Now use p as lane zero with any complementary covectors as
lanes 1..q, changing the right lanes dually; the physical graph
remains unchanged. Abbreviate \(D_i=D(u_i\text{ lane }0)\),
\(D'_s=D(u_0\text{ lane }s)\).

## 2. Kernel and skew batch

Let U be all wrong-lane B inputs (lanes 1..q, dimension qm)
and \(U_S\) their subspace supported on selected columns S.
Let \(\tau_s\) move wrong lane s to zero and erase other lanes.
Let K=\(\ker W\) and \(J=D_0 Z(U)\subset K\).
Then \(\dim J=qm\). Define on \(U_S\)
\[
 f_i(x)=D_i Z(x),\qquad
 g_s(x)=D'_s Z(x)-D_0 Z(\tau_s x),\qquad
 L(x_1,\ldots,x_d)=\sum_{i=1}^d f_i(x_i)\bmod J .
\]
They land in K or K/J: lane-zero inputs see wrong lanes
as zero, and \(u_0\) in lane s matches \(u_0\) in lane zero
times the moved B. For an alternating \(d\times d\) array c
of vectors in \(U_S\) (zero diagonal **also in char 2**),
write \(H(c)_i=L(c_{i,*})\). Use q independent such arrays
\(c^{(s)}\). The linear map on \(x=(x_1,\ldots,x_d)\) and
these arrays is
\[
       \Phi=(L(x),\ (-g_s(x_i)+h(c^{(s)})_i\bmod J)_{s,i}),
       \qquad h(c)_i=\sum_j f_j(c_{ij}).
\]
If \(\Phi=0\), for each s the expression
\[
        D'_s\sum_i f_i(x_i)-\sum_i D_i g_s(x_i)
\]
lies in \(D'_s J+\sum_i D_iJ\): the terms
\(\sum_{ij}D_i D_j Z(c^{(s)}_{ij})\) cancel by commuting
diagonals and alternating signs. The displayed expression is
\(D_0\sum_i D_i Z(\tau_s x_i)\). Divide by the known
invertible D0 and apply W. The \(D_i J\) contributions vanish,
and the remaining \(D'_s J\) contribution is \(u_0\) times
a wrong-lane column coefficient. More concretely on any
\(j\in S\) and every adjacent row a, this says
\[
             \sum_{i=1}^d u_i(a)(x_i)_{s,j} = u_0(a)y_j
\]
for a scalar \(y_j\) independent of a. Neighborhood-wise
Vandermonde injectivity forces \((x_i)_{s,j}=0\) for
all i. This holds for every s,j; thus all \(x_i=0\).
The remaining kernel is exactly \(0\oplus(\ker H)^q\).
Writing \(t=\dim(K/J)=R-E-qm\), comparison of dimensions gives
\[
                           dq|S|+q\operatorname{rk}H
                              \le\operatorname{rk}L+qd t.   \tag{G3}
\]

The ordinary skew bound is
\(2\operatorname{rk}H\ge(d-1)\operatorname{rk}L\).
For completeness two alternating arrays c,c' map bijectively
to the row list \(c_{i,*}+c'_{i+1,*}\) for \(1\le i<d\).
In the kernel, the diagonal constraints first give both
neighboring diagonals zero. Induct on distance from that
diagonal; each next upper diagonal for c is forced by the
previous upper diagonal of c', and each next lower diagonal
for c' by the previous lower one of c. Alternation gives
both sides of every diagonal, independent of characteristic.
The dimensions match. Apply L to the rows of this isomorphism
and compare to \((H(c),H(c'))\). Using this bound and
\(\operatorname{rk}L\le t\) in (G3) yields (G1), also for d=1
with no skew coordinates.

## 3. Refined margin when all columns qualify

Let \(\rho\) be the maximum rank of a scalar combination of
the d maps \(f_i\bmod J\), \(i\ge1\). It is at least d.
To see this choose d coordinates such that projection of J
on them is onto (possible since \(\dim J=qm\ge d\)).
Choose a nonzero combination of \(D_0,\ldots,D_d\) vanishing
at these d diagonal slots. Its corresponding map
\(B\mapsto D Z(B)\) is injective by strong normalization.
On U its image vanishes in the selected slots, so its sum
with J gains d dimensions over J. Mod J the \(f_0\) part
vanishes, proving \(\rho\ge d\) and hence \(\operatorname{rk}L\ge d\).

The refined skew inequality is
\[
          \operatorname{rk}H\ \ge\
                 \tfrac d2\rho+\tfrac{d-2}{2}\operatorname{rk}L.
\]
To see it, change basis in the d slot space so the first map
\(F_1=f_1\bmod J\) realizes \(\rho\); congruence of alternating
arrays and the matching invertible output-coordinate change
preserve ranks. The alternating arrays whose **lower-right
block** is zero have an image whose projection onto
coordinates 2..d is a Cartesian product of \(d-1\) copies
of \(\operatorname{im} F_1\) and hence rank at least
\((d-1)\rho\). Quotient those coordinates by \(\operatorname{im}F_1\):
this kills that contribution and gives the skew augmentation
of the remaining d−1 maps with image rank
\(\operatorname{rk}L-\rho\). The ordinary skew bound there
gives \((d-2)(\operatorname{rk}L-\rho)/2\); add the two results.
We do not assume the first output coordinate of the lower-right
zero array is zero. This argument credits Yang v3 Lemmas
11,13,14; the graph-specific part is the Vandermonde
neighborhood condition and the simultaneous q lanes.

If \(q(d-2)\ge2\), substitute these bounds with
\(\rho,\operatorname{rk}L\ge d\) into (G3). This yields
\(t\ge m+d-1-1/q\), proving (G2).

## 4. Replay and limitations

Run `python3 replay_rr_graph_skew_lower.py`. Four independent
exact controls (one C4-free affine, one with both uniform and
sparse low-degree column classes, fields GF(7), GF(8), GF(11))
construct physical masked decompositions plus cancelling products.
These exercise the full B-lane gauge, 110 literal commuting
diagonal equations, the neighborhood-wise Vandermonde check,
and exact rank \(\operatorname{rk}\Phi=d\dim U_S+q\operatorname{rk}H\)
on every fixture, including width three and characteristic two.
The fixtures verify identities, not tight tensor rank. The
ordinary sparse rank lift above is an explicit known-baseline
attempt, not a proof of novelty for (G1) on every irregular
subfamily. We do not infer a border-rank bound by extending the
field or by replacing exact decompositions with degenerations.
