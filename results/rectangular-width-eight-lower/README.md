# A width-eight lower bound by elementary modification

**Theorem.** For multiplication of a $2\times8$ matrix by an $8\times2$
matrix over any field,
$$
25\le \underline R_{\rm geom}(M_8)
\le \underline R_{\rm Laurent,k}(M_8)\le26 .
$$

The upper bound follows from two disjoint width-four products.
The new step in the lower argument is to use the obstruction to lifting
a quotient. When it is nonzero, its extension produces a different flat
family with the same generic fiber. For the last possible width-eight
profile this extension has an explicit split middle term. A second
quotient then lifts, which gives a contradiction. The proof allows
arbitrary poles and works in positive characteristic, including two.

This concerns geometric border rank and Laurent approximation. In
particular, the lower bound is not an algorithm using 25 products.
For context see [Landsberg and Ryder, section 3](https://arxiv.org/abs/1509.08323)
and [Conner, Harper and Landsberg](https://arxiv.org/abs/1911.07981).

## 1. Input from the paired exterior maps

We use [the paired quotient argument, sections 1 through 5](../short-rectangular-all-fields/README.md).
Here are the exact consequences needed. Suppose the geometric border
rank were at most 24. The generic exterior rank gives equality. Over an
algebraic closure choose the simultaneous width-torus-fixed special
quotients and a complete DVR family through them as in that proof.
Write $R$ for the DVR, $\pi$ for its parameter, $X=\mathbf P^3$,
$i:D=\mathbf P^1\times\mathbf P^1\hookrightarrow X$ for the rank-one
quadric and $L=\mathcal O_D(3,0)$.

On the left we have a flat family $\mathcal S=H/K(G)$ on $X_R$, where
$K:G\to F$ is the varying exterior map between bundles and $H$ is the
flat limit of the sum of the individual image sheaves. In particular
$H$ is reflexive on the regular total space and $F/H$ is flat over $R$.
The generic fiber of $\mathcal S$ is globally generated. Its special
fiber is
$$
\mathcal S_0=i_*\left(L\otimes\bigoplus_{j=1}^4 I_{Z_j}(-a_j,-b_j)\right).
$$
Here $Z_j$ are finite subschemes, possibly empty. Each summand is
embedded by an ideal on a distinct width label of the special cokernel
$i_*L^{\oplus8}$. Write $\ell_j$ for the lengths. The paired determinant
comparison, including divisorial torsion, and the Hilbert polynomials give
$$
\sum a_j=a,\quad\sum b_j=b,\quad a+b=8,\quad
\sum(a_j b_j-\ell_j)=3b,\quad a_j,b_j\ge0 .
$$
There is a second family with the same properties in its own orientation,
using the dual map twisted by $\mathcal O_X(1)$ and exchanging the two
rulings. Its totals are $(b,a)$. The two lists of ideals need not coincide.
In particular $a,b\ge3$. We can use the side with $a\le b$, so the only
possibilities are $(3,5)$ and $(4,4)$.

## 2. A failed quotient lift produces a new family

Let $\mathcal T$ be any flat family of coherent sheaves on $X_R$ with
globally generated generic fiber. Consider an exact sequence on the
special fiber
$$
0\longrightarrow A\longrightarrow\mathcal T_0\longrightarrow B
\longrightarrow0,\qquad B\ne0,\quad H^0(X,B)=0 .
$$
Then there is a flat family $\mathcal T'$ with the same generic fiber
and a **nonsplit** sequence
$$
0\longrightarrow B\longrightarrow\mathcal T'_0\longrightarrow A
\longrightarrow0. \tag{1}
$$
In particular $\operatorname{Ext}^1_X(A,B)=0$ rules out the original
special quotient.

To see this, start with the given quotient and try to lift it to flat
quotients $B_n$ over $R/(\pi^n)$ with flat kernels $A_n$. Compatible
lifts at every step give a point of the relative Quot scheme over $R$
(use an affine neighborhood of the special point and completeness).
A nonzero flat quotient generically without sections would follow by
constancy of Hilbert polynomial and semicontinuity. This contradicts
generic global generation.

At a failed step from $n$ to $n+1$ take
$\mathcal T'=\ker(\mathcal T\to B_n)$. It is flat by torsion freeness
over $R$ and only changes the special fiber. Reduction gives (1) with
kernel $\operatorname{Tor}_1^R(B_n,R/(\pi))=B_n[\pi]\simeq B$
by flatness over $R/(\pi^n)$. To check nonsplitting set
$J=\mathcal T'/\pi^{n+1}\mathcal T$. Inside its submodule
$\pi^n\mathcal T/\pi^{n+1}\mathcal T=\mathcal T_0$ take $A$.
The obstruction sequence
$$
0\longrightarrow B\longrightarrow J/A\longrightarrow A_n
\longrightarrow0
$$
is killed by $\pi^n$ since $A_n$ reduces into $A$. Its reduction modulo
$\pi$ is exactly (1). Indeed $A$ lies in $\pi J$ since its sections
locally lift to $\mathcal T'$, then multiply by $\pi^n$.
Also $\pi^{n+1}\mathcal T\subset\pi\mathcal T'$, so the middle term
reduces to $\mathcal T'/\pi\mathcal T'$. Exactness on reduction uses
flatness of $A_n$ over the truncated base.

The class over $X_n$ is determined by this reduction, since
$\operatorname{Ext}^1_{X_n}(A_n,B)=\operatorname{Ext}^1_X(A,B)$
by derived restriction and flatness of $A_n$. A splitting would lift
the quotient. Namely, take the inverse image in $J$ of the section image
as the next kernel in $\mathcal T/\pi^{n+1}\mathcal T$. It reduces to
$A_n$ with new layer $A$, and the quotient reduces to $B_n$ with new
layer $B$. Multiplication by $\pi^n$ identifies these layers with the
respective special fibers, giving flatness by the square-zero criterion.
This contradicts failure at that step and proves the assertion.

We will use the following line-bundle consequence several times. Put
$T(c,d)=i_*L(-c,-d)$. Suppose one summand is $B=T(u,v)$ with $v>0$.
It has no sections. For any other line summand $T(c,d)$ the inequalities
$$
u>c,\qquad v>d,\qquad \max(u-c,v-d)\ge3 \tag{2}
$$
give $\operatorname{Ext}^1_X(T(c,d),B)=0$. The two terms to check are
$H^1(\mathcal O_D(c-u,d-v))$ and
$H^0(\mathcal O_D(c-u+2,d-v+2))$, by the Cartier normal bundle.
Both vanish by (2). Thus a direct sum of lines with this property
cannot occur.

## 3. Numerical possibilities

If $(a,b)=(3,5)$ then $\sum a_j b_j\le ab=3b$. There are no finite
defects and all positive degrees are on one label. The line test (2)
excludes this.

If $(a,b)=(4,4)$ then
$$
\sum_{j\ne k}a_j b_k+\sum_j\ell_j=4 .
$$
If the degrees are spread over more than one label, the only unordered
lists of positive bidegrees are $(3,4),(1,0)$ and $(4,3),(0,1)$, with
no finite defects. Indeed $\sum a_jb_j\ge12$ requires both maxima at
least three, on the same label (different maxima give at most eight).
If both maxima are three, the dot product is at most ten. The remaining
mixed lists are exactly the two stated. In each, (2) holds for the
other labels relative to the major line, a forbidden quotient.

It remains to consider a single label of bidegree $(4,4)$, called the
major label, with four units of finite length to distribute.

## 4. The major ideal has no finite defect

Work at any closed point of $D$. Choose completed local coordinates so
the total local ring is $P=A[[z]]$, $A=k[[x,y,\pi]]$, with $z=0$
cutting out $D$ after reduction modulo $\pi$. The native exterior
matrix at one width has five unit pivots and a final equation $z$.
Eliminate the $40$ unit pivots on the total space, choosing bases
compatible with the special width labels. The remaining presentation
of $\operatorname{coker}K$ is $zI_8+\pi E(z)$.

As an $A$-module this cokernel is free of rank eight, represented by
constant vectors in $z$. For existence split off the constant part of
a vector and replace $z$ times the remainder by $-\pi E(z)$ times
the remainder. Iteration converges $\pi$-adically, including the
successive preimages of the subtracted multiples of the matrix.
For uniqueness reduce an equality of a constant vector and a matrix
multiple modulo $\pi$. Both the constant and the multiplier vanish
modulo $\pi$, so divide and repeat.

In these coordinates $M=\mathcal S\subset A^8$ has quotient $F/H$.
This quotient is torsion-free **over $A$**. In fact as a $P$-module it
has no associated prime of height at least two by reflexivity of $H$
and the depth lemma applied to $0\to H\to F\to F/H\to0$. Reflexivity
persists on completion by flat base change of duals. A nonzero
$A$-torsion element would give an associated prime containing a nonzero
element of $A$ as well as the presentation determinant. No height-one
prime can contain both. A prime factor from $A$ stays prime in $P$,
and the coefficient of $z^8$ in that determinant is a unit.
Thus $M$ is reflexive over $A$ by the same depth lemma. Its reduction
injects into $(A/\pi)^8$ and has the four actual special ideals.

Project $M$ onto the four active coordinates. This is injective by
generic rank and torsion freeness, and still injective after reduction.
Write $J\subset A^4$ for the image. Its determinant on double duals is
multiplication by a nonzero $f\in A$ after trivializing the determinant
line. At every height-one prime, Smith form gives $fA^4\subset J$ there.
The inclusion holds globally by reflexivity of $J$.

Put $A_0=A/(\pi)$. Up to order of coordinates, $J_0$ is
$(gI_0)\oplus I_1\oplus I_2\oplus I_3$ with $g$ a local equation of
the major divisor and each $I_j$ of finite colength in $A_0$.
At every height-one prime of $A_0$ its inverse image in $A$ has height
two, where $J$ is free by reflexivity and regularity. Reduce the
determinant in such a basis. All $I_j$ are units there, so
$f\bmod\pi$ has precisely the divisor of $g$. They are associates in
the factorial ring $A_0$. Consequently $g A_0^4\subset J_0$.
On the first coordinate cancellation gives $I_0=A_0$.
This works at every point without any reducedness assumption on the
major divisor.

## 5. Four points on one ruling

The possible special fiber now has the form
$$
B\ \oplus\ \bigoplus_{j=1}^3 i_*(I_{Z_j}L),\qquad
B=T(4,4)=i_*\mathcal O_D(-1,-4),\qquad \sum\ell_j=4 .
$$
We try the quotient onto $B$. For a finite scheme $Z$ the degree-one
Cartier change-of-rings sequence gives
$$
\operatorname{Ext}^1_X(i_*(I_Z L),B)
=\operatorname{Ext}^1_D(I_Z,\mathcal O_D(-4,-4)).
$$
The possible normal term $\operatorname{Hom}_D(I_Z,\mathcal O_D(-2,-2))$
vanishes, since forms on an ideal of finite colength with values in a
line bundle extend across the missing points. One can also obtain the
sequence by derived restriction to $D$, whose two homology sheaves here
are $I_Z L$ and $I_Z L(-2,-2)$. The ideal sequence and surface duality
identify the last Ext group with the dual of the cokernel of
$$
H^0(\mathcal O_D(2,2))\longrightarrow H^0(\mathcal O_Z(2,2)). \tag{3}
$$

For length at most four this map is onto unless $Z$ has length four and
is contained scheme-theoretically in a ruling line. Here is a direct
argument. Choose affine coordinates $x,y$ containing the support and
put $V=\langle 1,x,y\rangle$ in the finite coordinate algebra. If
$\dim V=3$, its products span the whole algebra. Indeed, in length
four failure of growth would make $V$ a subalgebra containing both
generators. If $\dim V=2$, the two coordinates are affine functions of
one generator. When both are nonconstant, the products of bidegrees at
most $(2,2)$ span through degree four in that generator. If one is
constant, the available powers through degree two suffice up to length
three and the cokernel at length four has dimension one. Dimension one
of $V$ gives only a reduced point. This includes nonreduced schemes.

By section 2 the incoming Ext group to $B$ must be nonzero. Hence all
four points occur on one label, on a single ruling, and the extension
space is one-dimensional. There are also two unmodified copies of $i_*L$.

## 6. The unique nonzero extension

Suppose first that the ruling has class $(0,1)$. Choose its equation
and a section of $\mathcal O_D(4,3)$ restricting to the degree-four
equation of $Z$ on that ruling. Such a section exists by taking the
degree-four polynomial in the varying coordinate times a cubic nonzero
at the fixed coordinate. These two sections form a regular sequence
cutting out $Z$. Their Koszul resolution, tensored by $L$, reads
$$
0\to L(-4,-4)\to L(-4,-3)\oplus L(0,-1)\to I_Z L\to0.
$$
This extension is nonsplit since $I_Z$ is not locally free at its
support while the middle term is a bundle. Its pushforward remains
nonsplit by full faithfulness of the closed immersion. It therefore
represents the unique nonzero class up to scalar and isomorphism of
the middle term. The two other copies of $i_*L$ have zero incoming
Ext to $B$, so they split off the extension (1).

Consequently the elementary modification of section 2 has special fiber
$$
T(0,0)^{\oplus2}\oplus T(4,3)\oplus T(0,1).
$$
The projection onto $T(4,3)$ is forbidden by (2). For the opposite
ruling the sections have degrees $(3,4)$ and $(1,0)$. The new special
fiber is $T(0,0)^{\oplus2}\oplus T(3,4)\oplus T(1,0)$ and the same
test applies to $T(3,4)$. Only the bidegrees of the ideal resolution
are exchanged here. The ambient line $L$ stays fixed.

This exhausts the profiles and excludes geometric border rank 24.

## Reproduction and limits

The proof is independent of enumeration. The following standard-library
check lists the numerical profiles up to permutation, tests the line
inequalities and checks the intersection number and Chern character
of both replacements. It does not formalize the sheaf arguments.

```sh
set -eo pipefail
shasum -a 256 -c SHA256SUMS
python3 -B profiles.py | cmp - profiles.json
(cd ../short-rectangular-all-fields && python3 -B verify.py | cmp - verified.json)
```

The last command checks the integral blocks, including the 13-product
formula used twice for the stated upper bound.
