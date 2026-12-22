# Exact optimized two-input rank at excess (3,1)

Let K,b,m,n be integers with 3<=b<K, n>=120, m>=2n-1.
Take the ordinary product of an m-by-K and a K-by-n matrix
over any field. Prescribe arbitrary native linear input spaces
of dimensions

    dim U = m(K-b)+3,  dim V = nb+1,

and leave the entire m-by-n output intact. The minimum exact
bilinear tensor rank over these choices is **m+3n**.

In particular at m=2n it is **5n**, closing the previous
six-product interval. At that aspect ratio the geometric
border optimum is 3n+2 by the [border-rank proof](BORDER-RANK.md). Thus the optimized gap is
exactly 2n−2, and the rank ratio tends to 5/3. Both minima allow all
input spaces of the specified dimensions, not only coordinate masks.
The new result does not compute the rank of an
unrestricted square product or improve its exponent.

## 1. Structural reduction

The upper is integer and literal: give U full rows at K-b
private middle labels, and V full columns at b other labels.
Give U one additional coordinate at each of three V-private
labels, and V a single coordinate at one U-private label.
Exactly 3n+m scalar monomials remain.

For the lower it suffices to extend the field to its algebraic
closure, still considering exact CP rank (not border rank).
Let P be the collective middle image of V of dimension p,
and Q the part of P killed by every element of U. The actual
product factors through middle M=P/Q of dimension c and the
projected concise input banks U', V' of dimensions u,v. The
quotient kernels have dimensions at most m(K−p), n(p−c), so
with s=p−b the estimates are

    s>=1,  u>=ms+3,  v>=n(c−s)+1,  c>=s+1.

These follow by projecting to M and killing only inert input
directions. In particular every nonzero projected U' evaluates
nontrivially on some V', since the collective V' image spans M;
and a nonzero projected V' cannot have image in a common kernel
of U'. The rank of the resulting concise tensor equals that
of the original restriction by using linear sections.

Given any exact formula of length r, choose a rank-one
physical output covector pairing nontrivially with all its
nonzero decoder matrices. This exists over the closure because
each condition is a nonempty open condition on an irreducible
parameter space (rank-one matrices linearly span the dual).
That scalar slice has matrix rank at most c, while by the
full-row-rank concise encoders and an invertible diagonal
of decoder weights it has rank at least u+v−r (Sylvester).
Hence r>=(m−1)s+(n−1)(c−s)+4. If c>=4 or if c>=3,s>=2 this
is at least m+3n, using m>=2n−1. Below that target it remains
that c=2 or 3 and s=1.

Choose a generic line L in M whose first-bank evaluation
image E_e has dimension e>=u/c. Write E for the m-dimensional
left exterior, and F for the n-dimensional right exterior
coordinate space; products are viewed in E tensor F. The pure
V'-fiber with images in L is L tensor W with d=dim W>=1,
since v>=n(c−1)+1. Its products span E_e tensor W; hence
ed<=r<m+3n, giving d<=7. Let U_0 be the section killing L.
It has dimension >=3, with collective exterior image D_0
of dimension d_0>=2 (the quotient middle has dimension ≤2).
The projection of V' to (M/L) tensor F has codimension ≤d−1
and thus contains (M/L) tensor F' with dim F'>=n−2(d−1)
(intersect the at most 2(d−1) column linear equations).
Lift this block through V' by a linear section; U_0 kills its
L-component. The resulting core has output span D_0 tensor
F' and hence rank >= d_0 dim F'.

Use S=D_0 tensor F as a protected output space. The image
of the full product off S has dimension at least
(e−d_0)d. Indeed the above star E_e tensor W projects there.
Choose that many actual gate decoder vectors independent
modulo S; their images span at least the projected product
space. One can project output to kill their span and fix S,
so the remaining formula retains the core exactly. This
gives

    r >= (e−d_0)d + d_0 dim F'
      >= d(m+3) + d_0(n−12−3d),

because e=u−dim U_0>=m+3−2d_0. The lower remains valid if a
displayed substituted term e−d_0 is negative (the true number
deleted is always nonnegative). If d>=2, the RHS is at least
2m+2n−60>=m+3n. Hence d=1 and F'=F. Then if d_0>=4 the sharper
bound r>=m+3+d_0(n−3)>m+3n is a contradiction. Thus d_0≤3
and e−d_0>=m−6.

## 2. A small-core gap

If a matrix subspace S_4 of dimension four is contained in
D tensor H* with dim D≤3, dim H≤2, then the product on a full
H tensor F bank has exact rank at least ceil(10n/3).
Here is a finite universal certificate. In the 2-by-2 case
S_4 is full. For its normalized slice basis I,E12,E21 and
the exterior (Koszul) map on these three A-slices, block
elimination at I gives rank 4n+rank([E12,E21] tensor I_n)
=6n; the commutator is invertible also in characteristic
two. This gives geometric lower 3n but not enough here. For
the required exact bound use the Shitov operator argument
given below.

In the 3-by-2 case the annihilator of S_4 is a 2D pencil of
3-by-2 matrices in the dual coordinate pairing. If its normal
rank is 1, all pencil combinations have rank ≤1, so two
independent rank-one generators share a column or a row
factor: if neither factor is shared, their sum has rank two.
Shared image means a zero row in the primal and gives full
2-by-2. Shared row factor leaves one free 3-vector column
and one additional scalar in the other column. Its exact rank
is at least 4n: eliminate n input directions associated to the
scalar column's right row, then set the extra scalar to zero,
retaining the full 3-by-n outer product. More explicitly,
the n right directions are independent encoders when the
other right row is zero and the extra scalar variable is
nonzero; solve n gate equations and the substitution changes
only terms containing this scalar.

If the pencil has normal rank 2, the standard Kronecker form
over the closure gives one left singular block L_j^T of
index j=0,1,2 and a regular block of size 2−j. At j=2 there
is only L_2^T; at j=1 choose the scalar to be s (the two
independent rows of L_1^T absorb the parameter change).
At j=0 the regular 2D pencil is either diagonal with two
distinct projective roots, or a single Jordan block. A
scalar repeated-eigenvalue 2-by-2 block would have coefficient
span 1, which is not the case. Thus the four normal forms give
the equations below, for entries x_0,...,x_5 of the primal
space in row-major order.

    L_2^T                 x_0+x_3=0, x_2+x_5=0
    L_1^T plus scalar     x_0+x_5=0, x_2=0
    diagonal              x_0=0,     x_3=0
    Jordan                x_0+x_3=0, x_1=0

Row/column equivalence on the dual merely applies inverse
physical basis changes on the primal. Use the four remaining
coordinates as the A-basis, and in dimension four wedge
from degree two to degree three. Its per-column 12-by-12
matrix has respectively unit minors of orders 12, 11, 10,
10, exhibited by `verify.py`. Since each rank-one tensor
contributes a matrix of rank at most C(3,2)=3, and physical
columns give n block copies, this proves the required bound
in every characteristic.

For completeness, here is the required exact full 2-by-2
lower, the special case of the primary Shitov proof. For a
decomposition write D(A) for its diagonal coefficient
evaluations and B,J for right encoding and output decoding.
The identity is J D(A) B=A tensor I_n. Normalize an invertible
generic A to I by right multiplication (and invertibly rechart
the right input), such that all diagonal evaluations at I
are 1. By physical conjugation choose E11 representing a
generic rank-one idempotent on which every evaluation is
nonzero. Such a choice avoids finitely many hypersurfaces
because rank-one matrices of nonzero trace form a dense
subset of the rank-one variety. Then JB=I. Denote by H1,H2
the two right row subspaces and put H=D(E11) B H2⊂ker J,
of dimension n. For v∈H2 the two kernel classes

    D(E12)Bv−D(E11)B(E12 v) mod H,
    D(E21)Bv mod H

give a joint injective map to (ker J/H)^2. If both vanish,
write their representatives as D(E11)B v', D(E11)B v''
with v',v''∈H2; multiply the first equation by D(E21)
and the second by D(E12), subtract, cancel the diagonal
D(E11), then apply J. It gives −E21 E12 v=−E12 v'' (the
term E21 v' vanishes); the two sides are in disjoint rows,
so v=0. Thus n<=2(r−3n), giving r>=ceil(7n/2).
This paragraph is credited prior art, not a new lower for
ordinary (2,2,n).

We also use the elementary three-dimensional version: such a
matrix space on a full right bank gives rank >=3n. If either
row or column marginal is at least three, this is a physical
input/output flattening. Otherwise it is a hyperplane of
2-by-2 matrices. A rank-two defining form yields equal
diagonal slices and the invertible commutator argument just
described. A rank-one form yields a triangular hyperplane,
where eliminating n gates on the pure-column right directions,
then zeroing the corresponding left variable, leaves a 2n
output marginal. In triangular coordinates
(ax+by,cy), remove the x-input directions (by solving gate
equations for x as a function of y), then set a=0, retaining
(by,cy) on independent b,c,y.

## 3. Recover the apparent overlap exactly

Any r<m+3n would now force dim U_0=3. If its dimension were
larger, the four-dimensional lemma together with the existing
off-S peeling would give r>=m−6+ceil(10n/3)>m+3n. Hence
e=u−3>=m, so e=m and U' is fully parameterized by (e,u_0) with
e∈E and u_0∈U_0. Likewise W is a line and V' projects onto
(M/L) tensor F, with kernel W. Write the product as

    u_0 f + sum_i L_i(e) f_i + e (w+sum_i R_i(f_i)),

where f_i∈F index a basis of M/L, w∈W, and L_i:E→E,
R_i:F→F are linear. Let P:E→E/D_0 and Q:F→F/W be the quotient
maps. If E' is the full product output span off S, the same
decoder peeling argument shows dim E'<=r−3n since the core
is retained. It contains all (E/D_0) tensor W via the
pure-w product. Therefore the output modulo both D_0 and W
has span dimension at most (r−3n)−(m−d_0)<=d_0−1.

On the ith axis this output is exactly the image of the
linear map

    P L_i tensor Q + P tensor (Q R_i).

A nonzero P L_i(e) for e∈ker P would already give image
dimension n−1. Thus P L_i factors through P. If its induced
operator on E/D_0 is nonscalar, choose v with v and Lbar_i v
independent, applying a quotient that kills v but not Lbar_i v
again forces image dimension n−1. Thus P L_i=λ_i P, and the
map is P tensor (Q R_i+λ_i Q). Since m−d_0>d_0−1, it follows
Q R_i=−λ_i Q.

Replace L_i by L_i−λ_i id_E and redefine w by
w+sum_i(R_i+λ_i id_F)(f_i), a legal independent parameter
change along W. Now every L_i has image in D_0 and the right
cross terms are gone. Set w=0. The resulting core is that of
the possibly enlarged matrix space U_0+im(e↦(L_i(e))_i),
still in D_0 tensor (M/L)*. If enlarged to dimension ≥4,
peel m−d_0 decoders of the pure-w star off S and retain this
whole enlarged core, contradicting r>=m−d_0+ceil(10n/3).
Thus the L(e) belong to U_0. Absorb them by an invertible
left parameter change; the exact product is expressed as

    u_0 f + e w,     u_0,e and f,w independent.

The two outputs are permitted to overlap. Nevertheless eliminate
m left input directions associated to e: choose m gates whose
first encoders restrict to a basis of E* when u_0=0 (they span
it by the pure-w product). Restrict e to the linear graph of
u_0 solving these gate equations, deleting the m gates. Set w=0
and the entire unchanged U_0-times-full-right core survives.
This yields >=m+3n gates, the contradiction. The proof never
uses semicontinuity of exact rank, and the endpoint
m=2n−1 is included.

## Prior comparisons and exact replay

Primary prior-art checks on arXiv, GitHub, and 2025–26 preprints
were run before the proof and repeated for this scope. The close
ordinary benchmarks are [Shitov 2026](https://www.researchgate.net/publication/413758894_Determining_the_tensor_rank_of_2_2_m_matrix_multiplication_with_GPT-56_Sol),
[Yang 2026](https://arxiv.org/abs/2609.14393), and
[Jeserigk and collaborators, 2612.06173](https://github.com/Justus42/matmul-rank-n2m).
They analyze unrestricted (2,2,n) and (3,2,n) banks, not this
finite minimized rank over prescribed arbitrary subspaces.
For the standard pencil form see
[Dmytryshyn–Dopico, Theorem 2.1](https://gauss.uc3m.es/fdopico/papers/laa2016-4.pdf);
for wedge flattenings see [Landsberg–Ottaviani](https://toc.ilab.sztaki.hu/articles/v011a011/v011a011.pdf).
The geometric proof uses the disjoint outer/dot bound specialized in
[the auxiliary lemmas](AUXILIARY.md), independently of the exact theorem.
The target comparisons are explicit: existing unrestricted thin
matrix-multiplication results, the December one-layer boundary, and
classical aggregation bounds study different tensors or fixed masks.

    bash replay-all.sh

The replay constructs integral unit-minor witnesses, checks
finite arithmetic guards, and verifies all integer Laurent
coefficients through degree zero on the optional shared-border
coordinate fixture. It does not substitute data for the
arbitrary-oblique lower proof.

The two retained verifier files and expected outputs are unchanged from the
independently checked exact and border checkpoints (manifests `07e4b58b…6524`
and `ad36297a…5fb`). The packet carries only this one restricted family.
