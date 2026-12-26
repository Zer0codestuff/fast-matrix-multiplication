# A slope obstruction for rectangular border rank

Write $M_t$ for the matrix multiplication tensor $\langle 2,2,t\rangle$,
equivalently the product of a $2\times t$ matrix by a $t\times2$ matrix.

**Theorem.** Over an algebraic closure, $\underline R(M_t)\ge 3t+1$
at $t=10$ in every characteristic, and at $t=12,14$ in every
characteristic other than three. The method independently excludes
equality at $3t$ for the smaller even widths, given the paired quotient
calculation. Together with the [odd-width obstruction](../odd-rectangular-geometric-border/README.md)
this gives the lower bound for all $1\le t\le 15$ outside characteristic
three, and through 11 in characteristic three. It applies to native Laurent
formulas as well. This result is a lower bound. It does not construct
matching upper certificates beyond width seven.

The argument gives a general numerical filter for saturation. As soon
as a gap in the slopes is too large, a change of the special fiber must
improve its filtration. At an extremal filtration the second moment is
forced to be large by the Euler pairing and small by the gap bound.
At widths twelve and fourteen there are only three lists left, for
which an obstruction to extending a line bundle across the double
quadric is useful.

## 1. Starting family

Use [the paired exterior maps, sections 1 through 5](../short-rectangular-all-fields/README.md)
and [the elementary modification lemma, section 2](../rectangular-width-eight-lower/README.md).
We recall exactly which information they supply. Suppose
$t=2r$ and the geometric border rank is $3t$, the generic projected
exterior lower bound. Let $X=\mathbf P^3$, $i:D\hookrightarrow X$ be
the smooth quadric $\mathbf P^1\times\mathbf P^1$ and
$L=\mathcal O_D(3,0)$. There is a flat family $\mathcal T$ on $X$ over
a complete DVR, with globally generated generic fiber, and special fiber
$i_*(L\otimes E)$ for a torsion-free sheaf $E$ on $D$. Initially
$E\subset\mathcal O_D^{\oplus t}$, with
$$
\operatorname{rk}E=r,\qquad c_1(E)=(-a,-b),\qquad
\operatorname{ch}_2(E)=3b,\qquad a+b=2r,\qquad b\ge r. \tag{1}
$$
Here and below the degree-two character is integrated over $D$.
The family is the quotient of the limiting sum of term images by the
actual exterior map. One can choose the side with $b\ge r$ because the
two normalized first Chern classes agree and the dual construction
exchanges the rulings.

For a quotient of the special fiber with kernel $A$ and nonzero target
$B$ having no global sections, the elementary modification lemma gives
another flat family with the **same generic fiber**, and special fiber
in a nonsplit extension of $A$ by $B$. Briefly, lift the quotient to
successive infinitesimal neighborhoods. It must fail at some step by
properness of the Quot construction, completeness and semicontinuity.
Taking the kernel of the last successful quotient on the total space
gives the new family. Its reduction represents the obstruction to the
next lift, so the resulting extension is nonsplit. The proof in the
linked lemma checks this identification also for a singular kernel.

## 2. Numerical conventions

Use slope stability for the ample line $\mathcal O_D(1,1)$. For the
torsion-free semistable factors $E_j$ of the Harder-Narasimhan filtration
write
$$
m_j=\operatorname{rk}E_j,\qquad c_1(E_j)=(-u_j,-v_j),\qquad
d_j=(u_j+v_j)/m_j,\qquad z_j=\operatorname{ch}_2(E_j).
$$
Thus the $d_j$ are the negatives of the slopes in strictly increasing
order. We use the usual filtration by saturated subsheaves, so the
factors are torsion-free. We will also use the elementary slope facts
that maps from a higher semistable slope to a lower one vanish, and that
the maximal degrees of subsheaves are bounded above by the filtration
polygon. The latter follows by intersecting with the filtration and
summing the semistable bounds.

For a semistable factor on the quadric,
$$
4z_j \ \le\ 4u_jv_j/m_j
= m_j d_j^2-(u_j-v_j)^2/m_j . \tag{2}
$$
Here is a characteristic-independent proof. A semistable sheaf $F$ of
rank $m$ has $\dim\operatorname{Hom}(F,F)\le m^2$. Refine it into
slope-stable torsion-free factors of the same slope and use left
exactness in each variable. Between stable factors of the same slope
the Hom dimension is at most one. A nonzero map is an isomorphism
outside a finite set and extends on double duals, which are stable
bundles of the same slope. Also $\operatorname{Ext}^2(F,F)=0$ by
duality and the negative canonical bundle. Riemann-Roch on the smooth
surface gives
$$
m^2+2m\operatorname{ch}_2(F)-c_1(F)^2
=\chi(F,F)\le m^2 .
$$
This proves (2), including for non-locally-free factors.

For an extension on $X$ of $i_*A$ by $i_*B$, multiplication by the
quadric equation on the middle term induces a map
$$
A\longrightarrow B(2,2). \tag{3}
$$
We call it the normal map. It vanishes exactly when the whole middle
term is annihilated by the reduced equation, so is an extension on
$D$. It is functorial under pullback on the source and pushout on the
target. These observations follow by multiplying any lift of a local
section by the equation.

## 3. An extremal filtration and the gaps

Start from (1). Allow a cut of the filtration just before any $d_j>3$,
with prefix $P$ and quotient $Q$. Then $L\otimes Q$ has all slopes
negative, hence has no sections. Apply section 1 to the special quotient
$i_*(L\otimes Q)$. If the new extension has zero normal map, keep the
new family, whose special fiber after untwisting is an extension
$$
0\longrightarrow Q\longrightarrow E'\longrightarrow P\longrightarrow0
\tag{4}
$$
on $D$. It is torsion-free, retains (1), and is nonsplit. It need not
retain the original embedding in the trivial bundle.

Consider all families reached by finitely many such steps, including
the starting family. Every $d_j$ stays nonnegative. Initially this
follows from the embedding. At each step the polygon of $E'$ lies
on or below the old polygon in the usual degree convention. Indeed any
subsheaf in (4) has its intersection with $Q$ and its image in $P$,
so its degree is bounded by the sum of those two filtration bounds,
at most the old polygon at its rank. The slope-zero initial piece, if
present, still embeds into a trivial bundle. It injects into $P$ by
vanishing of maps to $Q$, then into the old slope-zero piece by the
same slope argument. This proves the assertion by induction.

There are only finitely many polygons since $m_jd_j$ are nonnegative
integers summing to $2r$. Choose one minimal for pointwise comparison.
Among families with that polygon choose lexicographically minimal
successive cumulative values of $\operatorname{ch}_2$ at the breaks.
This is possible since (2) bounds each integer $z_j$ above, and their
sum is $3b$.

Now (4) is impossible at every permitted cut. Otherwise the new polygon
must be the same. Each new prefix through the cut injects into the
corresponding old prefix, by projection to $P$ and slope vanishing.
Their ranks and degrees agree, so the quotient has finite length.
The new cumulative characters through the cut cannot increase and at
the cut must strictly decrease, since an isomorphism there would split
(4). This contradicts the choice of family.

Thus **at every cut with next value greater than three, there exists an
extension on $X$ with nonzero normal map**
$P\to Q(2,2)$, where the common twist $L$ has been canceled in the map.
Since twisting by $(2,2)$ adds four to the slope, each gap is at most
four. A gap larger than four would be a permitted cut with no such map.
At a gap equal to four the map necessarily factors from the last
semistable factor of $P$ to the first of $Q$, with the indicated twist.

Repeat each $d_j$ exactly $m_j$ times to obtain $s_1,\ldots,s_r$.
The necessary conditions are
$$
0\le s_1\le\cdots\le s_r,\qquad s_{i+1}-s_i\le4,\qquad
\sum_i s_i=2r,\qquad \sum_i s_i^2\ge 12b\ge12r . \tag{5}
$$
A value occurring $m$ times has $m$ times that value integral. The
second moment bound is the sum of (2).

## 4. Small ranks

The largest value $s_r$ is at least six by (5), since
$\sum s_i^2\le s_r\sum s_i$. But the largest two values sum to at least
$2s_r-4$, so $s_r\le r+2$ when $r\ge2$. For $2\le r\le5$ the second
moment is at most
$$
(r+2)^2+(r-2)^2<12r .
$$
Indeed, the sum is fixed and one puts as much mass as allowed into the
largest entry and the rest into one entry. The case $r=1$ is immediate.
In particular $r=5$ gives the incompatible bounds 58 and 60.

For $r=6,7$ equality $s_r=6$ would force all entries to be zero or six,
which is impossible by the gap and sum. Thus the largest entry is
strictly greater than six. At $r=6$ it is unique, and at $r=7$ a repeat
would leave less than two units for the entry preceding the repeats,
violating the gap. A unique largest entry is integral.

* At $r=6$ the maximum is seven or eight. With seven the remaining five
  units must contribute at least 23 to the second moment. Their largest
  entry is at least $23/5$, hence unique and integral, so five. That
  leaves a forbidden gap from zero. With eight the remaining four units
  must be concentrated in the preceding entry.
* At $r=7$ the maximum is at most eight, since nine would require at
  least $9+5+1$ units. With seven the remaining seven units must
  contribute at least 35. Their maximum is at least five and at most
  $11/2$ by the gap. It is unique, hence five, leaving at most
  $5^2+2^2=29$. With eight the preceding entry is at least four and at
  most five by the gap and sum. It is unique, so it is four or five.
  In the former case the remaining two units must be concentrated by
  (5), and in the latter the gap forces the remaining unit into one
  entry.

The resulting lists are
$$
(0^4,4,8),\qquad (0^4,1,5,8),\qquad (0^4,2,4,8).
$$
Here $0^4$ means four zeros. In all three cases (5) forces $a=b=r$.
The slope-zero piece $H$ has first Chern class zero since it embeds
into a trivial bundle. In fact $H^{\vee\vee}\simeq\mathcal O_D^4$.
Project to four generically independent coordinates. The determinant
of the induced map on the double dual is a nonzero constant. Thus
$\operatorname{ch}_2(H)=-\ell(\mathcal O_D^4/H)$.

## 5. A normal map that would extend a determinant

Let $U$ be a line bundle or a line bundle tensored by a finite-colength
ideal on $D$. Suppose an extension on $X$ of $i_*U$ by
$i_*U(-2,-2)$ has normal map an isomorphism. Then the two degrees of
$\det U$ must be equal as elements of the ground field.

Indeed the middle sheaf $J$ is a module on the double quadric $2D$.
The normal map assumption identifies its restriction to $D$ with $U$
and makes
$\mathcal O_D(-2,-2)\otimes U\to J$ injective, so
$\operatorname{Tor}^{2D}_1(J,\mathcal O_D)=0$.
Choose a surjection of a bundle onto $J$ on $2D$. Its kernel restricts
to a bundle on $D$ since $U$ has projective dimension at most one
there. The kernel itself is locally free. For precision, locally on
$2D$ the resolution of $\mathcal O_D$ by copies of $\mathcal O_{2D}$
with differential the quadric equation is periodic. The isomorphism
assumption gives vanishing of every positive Tor of $J$ against
$\mathcal O_D$. The kernel thus has vanishing first Tor and lifting a
basis on $D$ gives a basis by Nakayama. The determinant of the resulting
bundle resolution extends $\det U$ to $2D$.

A line bundle extending to $2D$ has its logarithmic differential class
in the image of
$H^1(D,\Omega_X^1|_D)\to H^1(D,\Omega_D^1)$. This follows by taking
$d\log$ of the lifted transition functions, since
$\Omega^1_{2D}|_D=\Omega^1_X|_D$ by differentiating the squared equation.
The restricted Euler sequence gives a one-dimensional source generated
by the hyperplane class, whose image is $(1,1)$. On the two projective
lines the logarithmic differential class of $\mathcal O_D(p,q)$ is
$(p,q)$ in the ground field, as is also seen from the coordinate
transition functions. This proves the assertion. In particular it
excludes the degree difference three outside characteristic three.

For the next two sections write $F_d$ for a rank-one factor at value
$d>0$, **before** twisting by $L$. It has the form
$I_Z(-u,-v)$ with $u+v=d$. A nonzero normal map between such factors
with gap four forces the bidegrees to differ by $(2,2)$, because the
map extends to the double duals and the total degrees then agree.
In that case it also requires inclusion of the source ideal in the
target ideal. We apply section 5 only when we have an actual extension
of the two corresponding twisted sheaves, obtained by restriction and
projection along direct summands as specified below. A map of graded
objects alone would not suffice.

## 6. Width twelve

Here the list is $(0^4,4,8)$. The last gap and the total degrees force
$$
F_4=I_{Z_4}(-2,-2),\qquad F_8=I_{Z_8}(-4,-4).
$$
Put $h=\ell(\mathcal O_D^4/H)$, $p=\ell(Z_4)$, $q=\ell(Z_8)$.
The character in (1) gives $h+p+q=2$ since $4+16-18=2$.
The normal map across the last gap gives $p\ge q$. Across the first
gap it gives a nonzero map $H\to I_{Z_4}$. It extends on double duals
to a constant projection $\mathcal O_D^4\to\mathcal O_D$, so $h\ge p$.
Consequently $q=0$.

If $p=0$, the prefix of values zero and four splits as
$H\oplus\mathcal O_D(-2,-2)$. In fact $H^1(H(2,2))=0$, since
$\mathcal O_D(2,2)^{\oplus4}$ surjects on sections onto the length-two
quotient. For the latter assertion the annihilator subscheme of a
length-two module has length at most two (at a double point the module
is cyclic or killed by the maximal ideal), and $(2,2)$ separates every
such scheme. Restrict the nonzero-normal extension at the last cut to
the summand $L(-2,-2)$ in the twisted prefix. Its normal map is an
isomorphism to the twisted target after the normal shift. Section 5
contradicts the degrees $(1,-2)$.

If $p=1$, then $h=1$. The constant projection above gives
$H=I_{Z_4}\oplus\mathcal O_D^3$ in suitable coordinates, by equal
colength. The quotient with factors $F_4,F_8$ is split since
$H^1(I_{Z_4}(2,2))=0$. At the first cut restrict to the summand
$I_{Z_4}L$ and push out to $F_4\otimes L$ in that split quotient.
The normal map is an isomorphism by the choice of the projection.
Now $\det(I_{Z_4}L)=L$ has degrees $(3,0)$, again excluded by section 5.

## 7. Width fourteen

For $(0^4,1,5,8)$ write $(u,v)$ for the degree pair of $F_1$ in the
negative convention, with $u+v=1$. The middle gap of four forces
the pair for $F_5$ to be $(u+2,v+2)$. Thus $F_8$ has pair
$(5-2u,5-2v)$. At the last cut only $F_5$ can map to $F_8(2,2)$
by the slope test. A nonzero map requires
$3-3u\le2$ and $3-3v\le2$. Integrality forces $u,v\ge1$,
a contradiction in every characteristic.

For $(0^4,2,4,8)$ the second moment equals 84, so all inequalities
in (2) are equalities, with $u_j=v_j$ throughout. Thus $H$ is trivial
and $F_2,F_4,F_8$ are the lines of bidegrees $(-1,-1),(-2,-2),(-4,-4)$.
There are no finite defects. The filtration on $D$ splits by the
vanishing of $H^1(\mathcal O_D(c,c))$ for every $c$. Restrict the last
cut extension to $F_4\otimes L$. Its normal map is an isomorphism,
excluded as in section 6 outside characteristic three.

This completes the proof. In characteristic three the determinant
test as given imposes no contradiction for degree difference three.
In particular these last two widths are not asserted there by this
argument.

## Reproduction and background

[Huybrechts and Lehn, chapters 1 and 2](https://www.cambridge.org/core/books/abs/geometry-of-moduli-spaces-of-sheaves/families-of-sheaves/FEE57E4165D5DC8DCCB457A62C3D9839)
give background on filtrations and families of sheaves. For the matrix
multiplication problem see [Landsberg and Ryder](https://arxiv.org/abs/1509.08323)
and [Conner, Harper and Landsberg](https://arxiv.org/abs/1911.07981).

The standard-library replay independently enumerates the rational
lists in (5) by rank and total degree. The HN, deformation and determinant
arguments are mathematical proofs and do not depend on the program.

```sh
set -eo pipefail
shasum -a 256 -c SHA256SUMS
python3 -B slopes.py | cmp - slopes.json
```
