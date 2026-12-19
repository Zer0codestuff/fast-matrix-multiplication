# A finite-field factorial penalty for minimum-call border multiplication

Consider one ordinary product of format (m,n,p), built from D+1 calls of
formats (a,b_i,c), with the same outer widths, **two sandwich input
encodings**, and arbitrary linear output decoders. Let a|m, c|p,
s=ac, D=mp/s≥2, and all b_i<n. At this minimum possible proper border
budget, existence is equivalent to Σ b_i≥Dn. For every feasible menu
and every integer k≥1, the **least possible maximal coefficient pole
order** at residual O(t^k) is exactly

    (D−1)k + Σ_(j≥1) floor(D/q^j)       over a finite field F_q,
    (D−1)k                             over an infinite field.

The coefficient pole is measured on the contribution of an individual
call to the total bilinear map, after regrouping entries. It is not
a bound on a choice of gauge for individual input or output maps.
The upper bounds are native, use **all three maps sandwiches**, and
work in every field. The lower bound allows arbitrary output decoding.
Over a prime field the additive penalty is v_q(D!), by Legendre's
formula. Over F_q it is (D−digit_sum_q(D))/(q−1).

Example: (2,3,1) from three (1,2,1) calls requires maximal pole k+1
over F₂ and k over F₃, at every accuracy order k. At D=128, first
order needs a pole of order 254 over F₂, compared with 127 over fields
with at least 129 elements. This is a fixed-resource result, not an
unrestricted scalar-rank or computational complexity claim.

A stronger termwise statement explains the penalty: each call must
pay a pole of order (D−1)k **plus its total pairwise projective-collision
valuation** with all other contracted factors. In the reals, every
call must have weight Ω(ε^(-(D−1))) at residual ε, with a multiplicative
penalty for near-parallel contracted factors.

## 1. Compression and the scalar pencil

Write H=mp=Ds. Regroup the coefficient equations as

    Σ_i K_i⊗Y_i = I_H⊗I_n + O(t^k),   rank(K_i)≤s, rank(Y_i)≤b_i<n.

See the [wrapper regrouping and rank argument](../double-floor/README.md).
Normalize each Y_i to have entry valuation zero, compensating in K_i.
For the proof only, extend to an infinite residue field if needed; entry
valuations of the original family do not change. Choose constant
functionals g(I_n)=1, f(I_n)=0 with g(Y_i),f(Y_i) units. A primitive
constant term of rank<n is nonzero and is not a scalar identity, so
these choices avoid finitely many proper (affine) hyperplanes. Discard
any zero terms provisionally and pad their outside blocks with zero
factors; they will be ruled out below (one can assign their unused
Y_i primitive proper factors for the proof).

Contract by g to get S_g=I_H+O(t^k), then normalize
K_i'=S_g^(-1)g(Y_i)K_i. With K_i'=P_i Q_i padded to width s,

    Σ_i K_i'=PQ=I_H,  M=P T Q=O(t^k),
    T=diag(d_i I_s),  d_i=f(Y_i)/g(Y_i) (units).

P concatenates P_i, Q stacks Q_i. Write I−QP=ZW using a basis Z of
ker P and its coordinate projection W. Then WZ=I_s, WQ=PZ=0.
Use W_i for the block columns of W and Z_i for the block rows of Z.

For a vector x in the i-th block, W x=0 implies x=Q P x.
Since T x=d_i x, then M P x=d_i P x. But d_i I−M is invertible,
hence x=0. Thus W_i is invertible; by the transpose argument Z_i
is invertible too. The same proof rules out repeated d_i, since a
common eigenspace of T of dimension> s cannot inject via W.
Set U=PTZ and V=WTQ. U has full column rank: Ux=0 would give
T Zx=Zy for some y, and the i-th block gives d_i x=y for every i
by invertibility of Z_i. As the d_i are distinct, x=0; likewise
V has full row rank. Direct block multiplication gives

    (d_i I−M)P_i=U W_i,      Q_i(d_i I−M)=Z_i V.              (1)

Thus all K_i' have rank s and none of the calls can be zero.

For any other constant f' annihilating I_n, let e_i=f'(Y_i)/g(Y_i),
M'=P diag(e_i I_s) Q=O(t^k), U'=P diag(e_i I_s) Z.
Using (1) and cancelling W_i gives

    (e_i I−M') (d_i I−M)^(-1) U = U'.

Rescale U,U' by a common scalar so U is primitive. Write R_i for
(d_i I−M)^(-1), and subtract two of the displayed equations; use
R_i−R_j=(d_j−d_i)R_iR_j. After multiplying on the left by R_i^(-1):

    (e_i−e_j)U + e_j(d_j−d_i)R_j U
        = (d_j−d_i) R_i^(-1) M' R_i R_j U.

All resolvents are integral units and R_j=d_j^(-1)I+O(t^k).
Because U is primitive, this yields

    ν(e_i/d_i−e_j/d_j) ≥ k + ν(d_i−d_j).                     (2)

Fix f and choose g generically also to detect the initial coefficient
of every nonzero difference A_i−A_j where A_i=Y_i/f(Y_i). These
differences are nonzero since the d_i cannot repeat, and such g exist
because the affine space g(I_n)=1 spans the full dual. Then
ν(d_i−d_j)=ν(A_i−A_j). As e_i/d_i=f'(A_i), (2) says the first
nonzero coefficient of each A_i−A_j is a scalar identity.

The leading Y_i modulo scalars therefore give one common nonzero
projective line, already over the original residue field. Pick a
native f_0 annihilating I_n and nonzero on that line. Switching the
normalizations from f to f_0 does not change any pair distance or
its scalar-leading property: the difference of the two normalization
scalars has valuation at least k above the pair distance, by (2)
with f'=f_0. Thus for **native** labels α_i=g_0(Y_i/f_0(Y_i)),
where g_0(I_n)=1 and g_0 is any native functional, all differences are
nonzero and

    ν(α_i−α_j)=ν(d_i−d_j)=ν(Y_i∧Y_j).

For the last equality, taking a basis with first coordinate f gives
A_i first coordinate one, so the minimum valuation of the wedge
equals that of A_i−A_j; the normalization factors are units.

## 2. A per-call determinant bound

Let p_0(x)=∏_i(x−d_i), p_i(x)=p_0(x)/(x−d_i), and set

    B(x)=p_0(x) W (xI−T)^(-1) Z = Σ_i (W_i Z_i) p_i(x).

The determinant of the bottom-right block of the inverse of xI−T
in the basis [Q,Z] equals det(xI_H−M)/det(xI−T) by block Gaussian
elimination (equivalently the complementary principal minor identity).
Since det(xI−T)=p_0(x)^s, this gives

    det B(x)=det(xI_H−M),
    p_i(d_i)^s det(W_iZ_i)=det(d_iI_H−M).                   (3)

The last determinant on the right is a unit.

Form the full block matrices C=[Z,TZ,...,T^D Z] and
E=[W; WT; ...; WT^D]. Factoring Z_i and W_i out of each node
block shows that det C det E is the block Vandermonde determinant
squared times ∏ det(W_i Z_i). By (3) the Vandermonde factors cancel
exactly up to sign, leaving ∏ det(d_iI_H−M), a unit.

On the other hand, multiply C on the left by [P;W] and E on
the right by [Q,Z]; these gauges are inverse and their determinants
cancel. In the first gauged matrix the initial block is [0;I_s].
The remaining upper blocks have form M^(j−1)U plus earlier
blocks times right coefficients: use the recursion
PT^(j+1)Z=M PT^j Z+U WT^j Z. Column elimination preserving
determinant therefore gives the inner Krylov matrix
C_0=[U,MU,...,M^(D−1)U]. The row-transposed argument gives
E_0=[V;VM;...;VM^(D−1)]. Hence det C_0 det E_0 is a unit too.

Let ν(∧^s U) denote the minimum valuation among the s-minors,
and similarly for V. Each block M^j U contributes a valuation at
least ν(∧^s U)+s j k to the block determinant (by the
Cauchy–Binet formula). Summing those contributions in both matrices,

    ν(∧^s U)+ν(∧^s V) ≤ −s(D−1)k.

By (1), the s-th exterior power of K_i' is the outer product
of ∧^s U and ∧^s V, scaled by det(W_i Z_i) and multiplied by
exterior powers of the unit resolvents. Its valuation is exactly
the sum of those three valuations. Since
s ν(K_i')≤ν(∧^s K_i'), equation (3) proves the termwise lower bound

    −ν(K_i⊗Y_i) = −ν(K_i')
                 ≥ (D−1)k + Σ_(j≠i) ν(α_i−α_j).            (4)

The initial normalization was by compensating scalars; multiplying
K_i by g(Y_i) and S_g^(-1) did not change its valuation.

## 3. Exact discrete optimum and native construction

In F_q[[t]], the number of residue classes inside any one class after
one extra digit is q. Starting with D+1 labels, keep choosing a
largest sub-class until the labels separate. One label i therefore
lies in classes of size at least ceil((D+1)/q^j) at every depth j.
Its total collision valuation is at least Σ_j (ceil((D+1)/q^j)−1)
=Σ_j floor(D/q^j). This proves the claimed maximum-pole lower bound.

Use labels made from the base-q digits of the integers 0,...,D, with
least significant digit as the constant and fixed distinct field
elements for the digit values. Modulo t^j every class now has
size at most ceil((D+1)/q^j), and the class of label 0 attains
all these bounds. At least two labels differ in their first digit.
Over an infinite field just choose distinct constant labels.

For the upper construction trim capacities to Σ b_i'=Dn and place
the call slots along a cyclic list of the n contracted coordinates
(as in [the earlier construction](../double-floor/README.md)).
Each coordinate occurs in D calls and omits exactly one. Every
call is omitted somewhere, since b_i'<n. Give call i node x_i=t^k α_i.
At a coordinate omitting j its Lagrange weight is

    λ_i=(x_i−x_j) / ∏_(r≠i)(x_i−x_r)       for i≠j.

Outside block input/output powers are 0,...,D−1 and D−1,...,0
respectively and factor across the two outer axes by the mixed-radix
tile label. The identity moment at degree D−1 is exact; higher
moments vanish to order k and lower ones vanish exactly. All maps
are sandwiches. The numerator minimum valuation in each call is k
because at least two α residues are present and each omitted node
occurs. Thus the pole of that call is precisely
(D−1)k+Σ_(r≠i)ν(α_i−α_r). This meets (4) and the trie bound.
The construction uses no field extension. Necessity of Σ b_i≥Dn
is the reshuffled rank bound. Any smaller call count is impossible
by volume since every b_i<n.

## 4. Real per-call conditioning and clustering

Use the real norm normalization of Y_i and the uniformly bounded
g,f with uniformly nonzero evaluations from
[the earlier real proof](../double-floor/CONDITIONING.md). For
sufficiently small ε, terms K_i' are uniformly bounded multiples
of K_i and M=O(ε); all d_i are bounded above and separated from 0
(not necessarily from one another). Equations (1) and (3) hold and
the determinant product of C_0,E_0 stays uniformly bounded below,
because each det(d_i I−M) does. Replacing the block valuation
argument with exterior-norm submultiplicativity and Hadamard gives

    ||∧^s U|| ||∧^s V|| ≥ C ε^(−s(D−1)).

The resolvents have uniformly bounded inverse norms. Apply the
exterior version of (1) and (3) to each call; also
|d_i−d_j|≤C||Ŷ_i∧Ŷ_j||, where Ŷ_i is Frobenius-normalized
and the wedge uses that Euclidean coefficient space. This gives
a dimension-dependent positive c such that every call satisfies

    ||K_i||_2 ||Y_i||_F
      ≥ c ε^(−(D−1)) ∏_(j≠i) ||Ŷ_i∧Ŷ_j||_F^(-1).

No actual rounding model is assumed. The real Vandermonde witnesses
above have noncolliding directions and attain the exponent on every
individual call.

## Exact local replay

`python3 -B biaxial/native-pole/replay.py` checks the compression,
block determinant and Vandermonde identities over Q, and checks
the pole and residual equations of native-field witnesses by clearing
polynomial denominators. Fields include F₂, F₃, F₄, F₅, and F₇.
Both tightly saturated and volume-slack heterogeneous menus are
tested. No external dependencies, no publication.
