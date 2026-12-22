# Iterated skew and multipilot compression: a half-\(Q^2\) rank gap

**Superseded quantitative bound.** The independently audited
[regular-mask proof](RR-REGULAR-SCHUR-FULL-LANE-LOWER.md) obtains a full
additional \(N\) over \(E+wN\) for every balanced growing-degree
regular mask, by reapplying Kneser on the complete union of large
blocks. The prefix-skew and multipilot lemmas below are used
unchanged in that proof.

**Theorem candidate, independent audit requested.** Let \(N=Q^2\),
\(E=Q^3\), and \(T_{G,w}\) be the one-coordinate affine-incidence mask
\(y=ax+b\) over label order Q, with width \(w\ge2\). For each fixed w,
over every data field, as Q ranges over prime powers,
\[
                     R(T_{G,w})\ge E+(w+1/2)N-O_w(Q^{5/3}).    \tag{P}
\]
This is an **exact masked** rank result, not a border-rank bound,
a new square exponent, or a new regular result inherited from an
already known dense lower bound. The leading term is still E.
The same proof in people-independent notation bounds the error by
\(O(Q^{5/3}+N\sqrt{w^3/Q})\) when \(w^3=o(Q)\); assertions with growing w
refer to this uniform error, not the fixed-w constant notation.

Proof structure: use [Yang's commuting/skew device](https://arxiv.org/html/2609.14393v3)
and its [graph adapter](RR-GRAPH-SKEW-LOWER-IRREGULAR.md). The single-pilot
[Schur-block argument](RR-AFFINE-SCHUR-RANK-LOWER.md) is a prior
local precursor at width two; it proves only the smaller \(1/9\)
fraction. The key new idea of using the **increment** of a span of
generic images, rather than a single-map rank, for tangent
compression was developed jointly with branch C (C956 direction).
Here we match that prefix by iterating the skew restriction.
Neither proof route is an assumption on the form of an optimal
masked algorithm. No publication or comprehensive priority claim.

## 1. Generic image ranks and the iterated skew inequality

Work over an algebraic closure, and consider an R-term exact
decomposition \(T= WD(A)Z(B)\) as in the graph adapter. Nonzero
\(q=w-1\). If \(R>E+(w+1)N\), (P) is immediate; otherwise keep
this a priori bound, in particular \(R-E-qN\le2N\).
Choose a generic covector p in the lane space and a generic full
support row vector \(u_0\) so \(D_0=D(u_0p)\) is invertible.
Let \(U=\mathbb F^N\otimes\ker p\) be the wrong-lane B space
of dimension qN. Use \(J=D_0 Z(U)\subset K=\ker W\) with
\(\dim J=qN\), and define all the maps
\[
        F_u:U\longrightarrow K/J,\qquad
        x\longmapsto D(up)Z(x)\pmod J .
\]
This family is linear in u for each p and \(u_0\). For i≥0 let
\(r_i\) be the generic rank of the sum of the images of i generic
row tests, with \(r_0=0\). Equivalently it is the largest over
all \(p,u_0,u_1,\ldots,u_i\) on the invertibility locus:
augment a generator for J (rank fixed) with the i sampled
image generators, so ranks are polynomial-minor conditions on
an affine patch. Generic tuples of length d+1, \(d=Q-1\),
can realize every such rank for every subtuple, and also make
\(u_0,\ldots,u_d\) a basis upon restriction to every right
neighborhood. All constraints are finitely many nonempty open
conditions. The neighborhood condition is nonempty by scaled
Vandermonde vectors, and intersects the other conditions.
For generic tuples, submodularity of image dimensions gives
\(r_{i+1}+r_{i-1}\le2r_i\) (two overlapping i-subtuples).
Thus increments \(\tau_i=r_i-r_{i-1}\) decrease and
\(\tau_i\le r_i/i\le2N/i\).

Use \(L(x_1,\ldots,x_d)=\sum_i F_{u_i}(x_i)\) and its skew augmentation
H with zero diagonal, including characteristic 2.
For an arbitrary fixed ordered list of these maps, identify the
images of the first i with span \(S_i\). Restrict the alternating
arrays to those with lower-right block zero. In output coordinates
2..d their images contain the direct product of \(d-1\) copies of
\(\mathrm{im}F_{u_1}\), so their image rank is at least
\((d-1)\tau_1\); no assumption is needed on coordinate 1.
Discard coordinate 1 and project the others to the quotient by
\(\mathrm{im}F_{u_1}\), killing that constituent. The remaining map
is exactly the ordinary skew augmentation on the lower-right
block using the projected F's. Apply the same restriction there
and iterate. Thus for **every** \(j\le d\),
\[
                 \operatorname{rk} H
                    \ge\sum_{i=1}^j(d-i)\tau_i\ge (d-j)r_j . \tag{P1}
\]
This uses successive quotients by the actual previous image
span, not d independent copies of the unprojected first map.

The graph-adapted multi-lane skew inequality (G3) gives
\[
 d qN+q\operatorname{rk} H
        \le r_d+qd(R-E-qN).
\]
Together with (P1),
\[
                 R\ge E+wN+(1-j/d)r_j-\frac{r_d}{qd}.        \tag{P2}
\]
In particular the extra gain is close to \(r_j\), not half of it
when a short prefix is used. It is the same \(r_j\) to be charged
against the low-rank alternative below.

## 2. Tangent compression of only the last prefix increment

Fix a generic tuple for p, \(u_0,u_1,\ldots,u_j\). Modulo \(S_{j-1}\),
the maximum rank of any \(F_u\) is at most \(\tau_j\): adjoining u
cannot make the total image dimension exceed the generic maximum
\(r_j\). The map \(F_{u_j}\) attains \(\tau_j\). Choose its kernel P
in U after that quotient, of codimension \(\tau_j\). The same
maximum-rank minor argument as in the single-pilot proof implies
\[
                         F_u(P)\subseteq S_j
                         \quad\text{for every }u .          \tag{P3}
\]
Explicitly, in suitable bases the rank-\(\tau_j\) residual map
has only one nonzero upper-left block. The coefficient linear in
s in each \((\tau_j+1)\)-minor of its sum with s times another
projected \(F_u\) gives the zero bottom-right block. Thus the
compression kernel pays only the **increment**, while the
fixed expanded image can occupy the whole sampled span \(S_j\).

The product space \(S=\alpha(\mathbb F^N p)*Z(P)\) lies in K and
by (P3) has dimension \(\le qN+r_j\). Let \(I=\operatorname{supp} S\).
Its B-code restricted to I has dimension \(qN-\tau_j\), because the
generic first-factor space has the invertible coordinate vector
\(a_0\). For any missing index set \(I^c\), the \(\beta_i\)'s restricted
to the wrong hyperplane rank at most \(\tau_j\) by vanishing on P.
Make p generic so the restriction rank for every subset of
\(\beta_i\)'s is globally maximum across projective hyperplanes;
this is another finite collection of nonvanishing-minor tests.
Thus restriction of these missing forms to **any** correct lane
has rank \(\le\tau_j\): a line lies within some hyperplane, and its
rank cannot exceed the maximum over hyperplanes. No orientation
dependent or adaptive index-set exception is needed.

Now exactly as in the single-pilot proof, if X is the union of
active physical rows in the kernel of restricting
\(\alpha(\mathbb F^N p)\) to I, then \(|\Gamma(X)|\le\tau_j\).
The affine real incidence mixing estimate gives
\(|X|\le Q\tau_j/(N-\tau_j)\). For \(j\to\infty\) this is \(O(Q)\)
using the generic increment bound. By
[the coordinate Schur product Kneser theorem, Mirandola–Zémor
Theorem 3.3](https://arxiv.org/abs/1501.06419), the generic stabilizer
partition of S on I has at least
\[
               B_{\rm blocks}\ge N-r_j-\tau_j-O(Q)          \tag{P4}
\]
nonempty blocks. All are dependent sets of original output terms:
their nonzero projected pieces of S lie in K. The qN wrong-lane
dimension has canceled from (P4), which is why there is a uniform
gain above \(wN\) rather than one decreasing as \(1/w^3\).

## 3. \(w+1\) orientations and surviving slots

Over the common generic rational chart for p, \(u_0,\dots,u_j\),
the support I, dimension test and ranks of \([S,\pi_D S]\) for
all coordinate subsets D are constant. Consequently the collection
of coordinate projections stabilizing S, and hence its partition,
is constant. This is the finite minor argument from the single-pilot
proof, with the larger family of parameters but no changed logic.
Choose \(w+1\) snapshots from this common nonempty open, with the
first w lane covectors a basis and the last having all coefficients
nonzero in that basis. Such projective general position is also a
nonempty open condition in the snapshot product space.

For one chosen p and its P, let \(V_p\) be the physical right
subspace of vectors v with \(v\otimes\ker p\subset P\). In the
wrong-lane space, P has codimension \(\tau_j\); test the q
basis vectors of \(\ker p\) to see that \(V_p\) has codimension
at most \(q\tau_j\). Put \(V_*=\bigcap_p V_p\) over the
w+1 snapshots, dimension \(n\ge N-q(w+1)\tau_j\).
For a block, the partial tensor on \(u\) and \(v\in V_*\)
viewed as an output-vector-valued lane matrix has
\(p^T M z=0\) for all \(z\in\ker p\) at each chosen p.
For each scalar output functional, this means all the chosen
p's are left eigenvectors. The first w define a diagonalizing
basis, and the last's nonzero coefficients force all eigenvalues
equal. Thus block partials restricted on **every right lane** to
\(V_*\) have the scalar lane-identity form \(M_\ell\otimes I_w\).
No assertion of this scalar property on right inputs outside
\(V_*\) is necessary.

Let e' be the dimension of the output space after restriction
to \(V_*\) in all right lanes. Kill E−e' original term slots
by selecting C factors independent modulo that image, preserving
its injection. In each active Schur block at least one original
slot survives, because its original C factors had a dependence.
This is valid even if all its surviving slots evaluate to zero
on \(V_*\). Now project the output factors of each block
onto the actual output image \(C_\ell\) of its restricted partial;
this leaves its tensor unchanged. For \(e_\ell=\dim C_\ell\),
its slot count \(r_\ell\) has \(r_\ell-e_\ell\ge1\) if
\(e_\ell=0\), and otherwise
\(r_\ell-e_\ell\ge q\sqrt{e_\ell}\). The latter follows by
restricting the common lane-identity partial tensor to one
lane and using the elementary rank lift on the opposite mode:
it loses \(q\max(a_\ell,b_\ell)\) effective input directions,
where physical concise dimensions satisfy \(a_\ell b_\ell\ge
e_\ell\) and its output image has not changed.

## 4. Robust multi-lane quotient and accounting

The width-two robust output-quotient lemma in the previous note
extends in exactly the following way. After restriction on the
physical right to an n-dimensional subspace on all lanes,
quotient its actual output image e' by an arbitrary h-dimensional
subspace. Then
\[
                  R_{\rm rem}
                    \ge e'-h+wn-\left(\frac{q}{Q}+\frac1d\right)h,
                   \qquad d=Q-1,\ q(d-1)\ge2 .              \tag{P5}
\]
To check the only two changed losses: in the decomposition of
this quotient, \(\ker Z\) on the wrong right-lane space has
dimension at most \(qh/Q\). Some one of its q lane projections
has dimension at least its dimension divided by q. Testing A only
on the dual lane, graph regularity and a pivot physical coordinate
set in that projected subspace show that at least Q times that
dimension of pre-quotient outputs die. Therefore
\(\dim(D_0Z(U))\ge qn-qh/Q\). In the multi-skew shape take
q independent alternating arrays, one for each wrong lane, exactly
as in the [graph adapter](RR-GRAPH-SKEW-LOWER-IRREGULAR.md).
The commuting equations for x can now hold up to the h-dimensional
output quotient separately for each lane. Neighborhood independence
means the x-kernel projected to each lane has dimension at most h,
so its total dimension is at most qh. With x=0 the c-kernel is
still \((\ker H)^q\). Thus
\[
    dqn+q\operatorname{rk}H-qh
       \le \operatorname{rk} L+qd\dim(K/J).
\]
The usual skew bound \(2\operatorname{rk}H\ge(d-1)\operatorname{rk}L\)
gives the claimed \(n-h/d\) cost in \(K/J\).
Use the *actual* output image after restriction, not an assumed
\(Q^3\) output dimension there.

As before, choose small blocks with \(e_\ell\le Q^{4/3}\).
There are at most \(R/Q^{4/3}=O(Q^{5/3})\) large ones if w≤Q.
Quotient the output by the span of the \(C_\ell\) of small blocks.
Its kernel on the previously retained output image has dimension
\(h\le\sum_{\rm small}e_\ell\), even if some individual \(C_\ell\)
are not contained in that image. Charge the first E−e' killed
slots, then the still surviving small-block slots, then (P5).
Each small block contributes at least \(1-O(Q^{-1/3})\) to the
extra surplus: \(e_\ell=0\) contributes one slot; otherwise
the loss term in (P5) divided by \(q\sqrt{e_\ell}\) is
\((1/Q+1/(qd))\sqrt{e_\ell}=O(Q^{-1/3})\).
Using (P4) and \(n\ge N-q(w+1)\tau_j\) gives
\[
                   R\ge E+(w+1)N-r_j
                             -O\big(Q^{5/3}+w^3 N/j\big).    \tag{P6}
\]
When (P4) is negative, the same lower bound remains valid by
discarding it in favor of a nonnegative block count. The effect
of multiplying the block lower bound by \(1-O(Q^{-1/3})\)
loses only \(O(Q^{5/3})\); this uses a lower bound of at most
N, not an upper bound on the actual number of blocks.

For fixed w, take \(j=\lfloor\sqrt d\rfloor\), using \(r_j\le r_d\le2N\).
Then (P2) is \(E+wN+r_j-O(Q^{3/2})\); (P6) is
\(E+(w+1)N-r_j-O_w(Q^{5/3})\). The maximum yields (P).
For growing w with \(w^3=o(Q)\), take \(j\) within an integer of
\(\sqrt{w^3 d}\); the same estimates prove the stated uniform
error. Do not mix this growing-width lower with the separate
width-two upper arithmetic compiler.

## 5. Checks and baselines

- The [width-two Schur replay](RR-AFFINE-SCHUR-RANK-LOWER-REPLAY.json)
  exercises three **different** moving compression kernels with
  the same stabilizer partition, actual zero restricted blocks
  retaining original slots after rank lift, and nonzero quotient
  loss in the skew kernel; the multi-lane skew signs are checked
  by [the graph-skew replay](RR-GRAPH-SKEW-LOWER-REPLAY.json),
  including characteristic two. Neither finite replay is a numerical
  lower-bound calculation at large Q. A distinct recurrence replay
  and audit are requested for (P1) and the multi-pilot subtraction.
- At width two the direct dense Vandermonde restriction with
  \(\langle Q,2,Q^2\rangle\) gives \(E+2N+Q-3\) by Yang v3.
  The same restriction plus the lane-rank lift supplies
  \(E+wN+Q-3\) for all w≥2; the width-generalized Yang graph
  argument improves this by at most one. That direct known transfer
  does not explain **the additional \(N/2\)** in (P).
- The argument relies on elementary expansion only to control
  the dimension of the first code lost on the missing term
  coordinates; the other properties are right regularity and
  neighborhood injectivity of generic row tests. No result here
  assumes a private matching tape, or moves from exact rank to
  border rank. Targeted further comparisons with exact tensor
  lower bounds for prescribed sparse outputs are still appropriate.
