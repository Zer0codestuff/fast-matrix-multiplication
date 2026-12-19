# Exact square matrix multiplication under three independent full linear groups

Over the native field F_q with q≥3, put an **independent** GL_n(F_q)
on each of the three vertex indices of square matrix multiplication,
with the opposite basis change at the other occurrence of each
index. Require invariance of the reduced active projective term set.
Put

    L_0=(q^n−1)(q^(n−1)−1)/(q−1)^2,
    L_1=(q^n−1)q^(n−1)/(q−1).

The exact minimum product count is

| Square size and characteristic | Exact constrained minimum |
|---|---:|
| n≥3, char divides n | L_0³ |
| n≥3, char does not divide n | L_1³ |
| n=2, characteristic two | (q+1)³ |
| n=2, odd characteristic | |PGL_2(F_q)|² = q²(q²−1)² |

At n=1 the answer is one. Over the native F2 the answer is 27
at n=2 and there is no reduced invariant active support at n≥3.
These are fixed-action counts, not unrestricted ranks. In
particular, the two-dimensional odd-characteristic case disproves
an automatic product rule for independent one-index optima:
over F3, 576 terms suffice where that product rule would give 1,728.

For the upper bounds other than the odd-characteristic n=2 case,
tensor the three [one-index pairing formulas](full-linear.md) and
group the incident factors at each vertex. All resulting terms
have nonzero coefficients; their distinct projective lines are
permuted by the three groups. At n=2 even, the same construction
uses q+1 lines per edge, including the native F2 example.

## Trace-active terms: a Fitting-space lower bound

Represent each simple term by its three coefficient arrows U,V,W
around the directed cycle. Fully contract the three vertex pairs.
On the target this gives n³; on a term it gives tr(WVU). If n is
nonzero in the coefficient field, at least one active term has
nonzero cyclic trace.

Each cyclic composition has a Fitting decomposition into its
stable image and its nilpotent kernel (image and kernel of the
nth power). The arrows intertwine the cyclic compositions.
Each induces an injection on the stable image of its source:
if the arrow kills a vector there, the cyclic composition kills
it too, but is invertible on its stable image. Going around the
cycle shows each stable image has the same dimension r≥1. The
projective stabilizer preserves these decompositions; scaling
a term's arrows rescales the compositions by a nonzero scalar
and changes none of them.

If 1≤r<n, at each vertex the number of ordered complementary
image/kernel choices is the Gaussian count

    [n choose r]_q q^(r(n−r)) ≥ [n choose 1]_q q^(n−1)=L_1.

Here Gaussian coefficients are symmetric and increase towards the
middle (this also follows from their consecutive product ratios).
The three groups act independently on the three pairs, so the
term orbit has at least L_1³ lines. If r=n, all arrows are
invertible, and two adjacent projective arrow matrices can be
chosen independently by base changes. The orbit has at least
|PGL_n(F_q)|² lines, which is ≥L_1³ for n≥3. For an explicit
comparison use |GL_n|≥q^(n²)/4 and L_1<q^(2n−1)/(q−1):
the ratio is at least q^(2n²−6n+3)(q−1)/16>1 for n≥3,q≥3.
This proves the trace-active half at every n≥3.

## Defining characteristic: flag and arrow lower bounds

Assume char divides n. We prove that **every** nonzero term
orbit has length at least L_0³. If all three arrows have rank one,
the image and kernel at each vertex determine a line pair and
hence at least L_0 choices per vertex, independently. The following
three lower bounds handle ranks above one.

* A rank-r arrow projects its term orbit onto the projective space
  of all rank-r matrices, of size M_r=[n choose r]_q² |GL_r|/(q−1).
  In particular M_r≥q^(r(2n−r))/(4(q−1)).
* At a vertex let incoming image rank be a, outgoing kernel
  codimension b, and intersection dimension t. Write u=n−b−t.
  The number of flags with these dimensions is

      [n choose a]_q [a choose t]_q [n−a choose u]_q q^((a−t)u).

  Choose the image, the intersection in it, and the projected
  kernel modulo it; the final factor counts lifting graphs.
  This is at least q^F, with
  F=(a+b)n−a²−b²+t(a−b−t).
  Flags at distinct vertices vary independently. A rank-r
  arrow and the flag at its **third vertex** also vary
  independently, by disjoint groups.
* Within a fixed flag at a vertex, act by any invertible map
  on the intersection J of dimension t and leave a compatible
  complement unchanged. This acts trivially on the quotient
  by the outgoing kernel, hence fixes the outgoing arrow and
  preserves all flags. It varies the incoming arrow by at least
  |PGL_t| projective choices when t≥1; for t=2 this is
  q(q²−1). Choices on several vertices are independent if
  made in this way, as source quotients stay fixed. If a
  projection also fixes the arrow opposite a vertex, this
  local operation still remains free.

The inequality |GL_r|≥q^(r²)/4 is elementary: for q≥2 the first
two factors in the normalized product are at least 1/2, 3/4 and
the remaining product is at least 1−Σ_(j≥3)2^(-j)=3/4.

### Large sizes and the finite middle cases

For n≥6 an arrow rank≥4 suffices by M_r alone:
M_r≥q^(8n−16)/(4(q−1))>L_0³ for q≥3, using
L_0³<q^(6n−3)/(q−1)^6. For ranks a,b,c≤3, the sum of the
three flag exponents is at least

    E=2n(a+b+c)−2(a²+b²+c²)−(ab+bc+ca),

because t(a−b−t)≥−ab. Except for all ones and (3,3,3), the
nine-case check at n=6 gives E≥31, and it increases by at least
8 per unit n. Thus E≥8n−17, enough for n≥6. The triple (3,3,3)
gives E=18n−81, enough at n≥7. At n=6 if any t<3 its flag gains
at least five exponents over the coarse E=27. If all t=3, use
one local |PGL_3| freedom in addition to q^27. Both exceed L_0³.

An invertible arrow at n=4 or n=5 allows a second arrow's full
rank orbit in the same lower count: after choosing the first
arrow, identify its endpoints along it; the identified vertex
and the third vertex still vary independently on the second
arrow. The product is at least
q^(n²+2n−1)/(16(q−1)^2), exceeding L_0³. At n=5 a rank-four
arrow gives M_4 times at least q^4 choices of a proper nonzero
image at the third vertex; this also exceeds L_0³. At n=4 a
rank-three arrow similarly gives M_3 times at least q³ choices.
Here q≥4 (characteristic two), so the normalized |GL_3| product
is at least 1−1/(q−1)≥2/3, and this bound exceeds L_0³.

For n=5 only ranks ≤3 remain; here q≥5. The minimum exponents
obtained by taking t=min(a,n−b) in the flag bound are

| rank triple | 112 | 113 | 122 | 123 | 133 | 222 | 223 | 233 | 333 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| total flag exponent | 23 | 21 | 24 | 21 | 22 | 24 | 20 | 20 | 24 |

The endpoint t=0 gives no smaller count exponent, by concavity
of t(a−b−t). If a rank-three arrow is present, consider its
target vertex. If t<2, that vertex's exponent increases by at
least three; otherwise a local |PGL_t| freedom gives a factor
at least q². Hence the lower bound is q^22 overall. This exceeds
L_0³ because (q−1)^6/q^5>1 for q≥5.

For n=4 only ranks one and two remain. The nonconstant tuples
112,122,222 have flag exponents 15,14,12. At an incoming rank-two
vertex, reducing t below 2 gains at least two exponents, or at
least three if the outgoing rank is also two. Otherwise the
local |PGL_2| factor is ≥(3/4)q³. Thus 112 and 122 have lower
bound at least (3/4)q^17. For 222 one or more reduced intersections
give, with the remaining local freedoms if needed, at least
(3/4)q^18. If none is reduced, apply the three independent
local freedoms to q^12. All these estimates exceed L_0³ at q≥4.

### Native defining-characteristic size three

Here q is a power of three. Write S=q²+q+1, so L_0=S(q+1) and
M_2=S² q(q²−1)≥L_0². An invertible arrow can be gauged first
as above. If another arrow has rank two or three its residual
orbit is ≥L_0². If both other arrows have rank one, the
residual orbit of the two opposite rank-one arrows is governed
by their independent pair flags at the two remaining vertices
and still has at least L_0² lines. Also M_3≥L_0, so invertible
cases are done.

For rank tuple 112, choose the rank-two arrow and the independent
rank-one pair flag at its third vertex, giving M_2 L_0.
For 222, each flag is a two-dimensional image and a line
kernel; the number is S(q+1) if incident and S q² otherwise.
Both are ≥L_0. For 122 use the rank-two arrow opposite the
vertex of incoming rank two and outgoing rank one. There the
flag has t=1 or t=2. At t=1 the flag length is S(q+1)q,
and M_2 times this count exceeds L_0³. At t=2 the length is S,
but the extra local |PGL_2| freedom, preserving the opposite
arrow, again makes the product exceed L_0³. This exhausts
n=3 in defining characteristic.

## Square size two

In even characteristic allrank-one orbits have size at least
(q+1)³. With one invertible arrow, the gauge and the two
remaining rank-one flags give at least |PGL_2|(q+1)².
With two or three invertible arrows their independent projective
choices give |PGL_2|². Both bounds exceed (q+1)³, also at q=2.
For native F2 and n≥3, restriction to the subgroup on one
index invokes the nonexistence theorem for [full single-index
symmetry](full-linear.md).

In odd characteristic a trace-active term exists. For all
rank-one arrows its orbit has L_1³>L_*² where L_*=|PGL_2|.
With exactly one invertible arrow gauge it first: both remaining
independent flags must be nonincident (the full contraction is
nonzero), yielding L_* L_1²>L_*². At least two invertible
arrows give ≥L_*² directly.

Here is a matching single-orbit construction. On Mat_2 use the
nondegenerate determinant polar form

    <X,Y> = tr(X adj(Y)),

where adj denotes the linear two-by-two adjugate. For each
projective invertible matrix U let E_U be the polar-orthogonal
rank-one projector onto its line; <U,U>=2 det U≠0. The uniform
sum of all E_U is zero. Indeed left/right invertible actions
are similitudes for the polar form and permute these projectors.
Their sum therefore commutes with all left and right matrix
multiplications (each group linearly spans the matrix algebra),
so is scalar. Its trace is |PGL_2|, zero in F_q, while 4 is
invertible, so the scalar vanishes.

Choose uniform weight a≠0,−1 and add one at the four polar
orthogonal invertible lines represented by I, diag(1,−1),
E_12+E_21, E_12−E_21. Their four projectors sum to identity.
Thus there are nonzero α_U with Σ α_U E_U=I on Mat_2.
Apply this identity to adj(A) and take adjugates to recover

    A = Σ_U α_U tr(U A) adj(U) / <U,U>.

Multiply two such identities, then take the trace with C.
Every pair U,V gives one ordinary bilinear product with
output trace vector adj(U)adj(V); its line is the inverse
of VU. All three coefficient arrows are invertible, with
the cyclic product scalar. Their projective support is one
orbit of size L_*², and all weights are nonzero. This is the
promised exact fully symmetric 576-product example at q=3.

## Replay

The standard-library audit `independent_linear_test.py` reproduces
the exact flag tables, checks orbit-count lower bounds on a
range of field sizes and dimensions, and constructs and verifies
every coefficient of the size-two F3 formula together with the
independent action generators. This is an exact restricted-rank
classification on native finite coefficients, not an unrestricted
asymptotic exponent or an assertion about arbitrary extension
fields.
