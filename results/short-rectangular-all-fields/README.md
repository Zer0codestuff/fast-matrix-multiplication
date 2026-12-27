# Exact border ranks of two-by-two matrix multiplication through width seven

Write $M_t$ for multiplication of a $2\times t$ matrix by a $t\times 2$
matrix. The trace pairing and cyclic permutation identify this problem with
$\langle 2,2,t\rangle$. Write $C_t$ for the same product with the left
entry $(1,1)$ deleted.

**Theorem.** Over every field $k$, for $1\le t\le 7$,
$$
\underline R_{\rm geom}(M_t)=\underline R_{\rm Laurent,k}(M_t)=3t+1.
$$
For $1\le t\le 4$ the two border ranks of $C_t$ equal $3t-1$.
All the upper certificates have coefficients in $\{0,1,-1\}$ at each
Laurent degree. No individual product has a pole of order greater than four.

Geometric border rank means membership in the Zariski closure of sums
of simple tensors over an algebraic closure. Laurent border rank here
uses a sum of products of linear forms with Laurent polynomial
coefficients over $k$, cancelling all negative degrees and giving the
specified tensor in degree zero. Any such certificate gives the geometric
upper bound after scalar extension. Neither definition is ordinary
bilinear rank. The masked lower bounds follow by putting back the two
products using the missing entry.

**What changes.** The lower argument rules out equality at $3t$ for
$t=4,6$ and recovers the odd-width obstruction. It uses both image
quotients of a varying exterior map. Their divisorial torsion has to match.
At width six a quotient with no sections would lift to a nonzero quotient
of a globally generated sheaf. The upper argument gives an integral
replacement for the rational eleven-product block, in particular covering
characteristics $2,3,5,7$ at widths six and seven. No claim is made here
for all even widths or about the matrix multiplication exponent.

## 1. The exterior map and the rank-one quadric

Work over an algebraically closed field. Let $U,V$ have dimension two
with bases $u_i,v_j$ and let $A=U\otimes V$. Write $X=\mathbf P(A)$
for lines, $Q$ for the universal quotient of rank three, and
$P=\Lambda^2 Q=Q^\vee(1)$ up to a constant determinant line.
Use $W$ of dimension $t$ as the width space. For the tensor
$\sum_{ij\alpha}(u_i\otimes v_j)\otimes(v^j\otimes w^\alpha)
\otimes(u^i\otimes w_\alpha)$ the projected exterior map is
$$
K_0:G=V\otimes W\otimes Q \longrightarrow
F=U^\vee\otimes W\otimes P,\qquad
(\xi_j)_j\longmapsto
\left(\sum_j\overline{u_i\otimes v_j}\wedge \xi_j\right)_i .
$$
Here the width factor is carried along unchanged. A simple tensor
contributes a map of rank at most two at every center. At one width the
determinant is a nonzero section of $\mathcal O_X(2)$. Indeed at the
center $u_0v_0+u_1v_1$ put $e=\overline{u_0v_0}$,
$f=\overline{u_0v_1}$, $g=\overline{u_1v_0}$. The equations
$e\wedge \xi_0+f\wedge\xi_1=g\wedge\xi_0-e\wedge\xi_1=0$
in the basis $e,f,g$ have only the zero solution, also in characteristic
two. This proves $\underline R_{\rm geom}(M_t)\ge 3t$ by closedness of
matrix rank conditions.

At the center $u_0v_0$ the two equations use rows $(0,f)$ and $(g,h)$,
where $h=\overline{u_1v_1}$. The kernel has dimension one. In the output
the missing coordinate is $u^0\otimes (g\wedge h)$. By equivariance
the determinant vanishes on the smooth rank-one quadric
$i:D=\mathbf P(U)\times\mathbf P(V)\hookrightarrow X$ and cuts it with
multiplicity one by degree. The adjugate kills the cokernel by the
reduced equation, so this constant corank gives a line on $D$. At a
line pair $(\ell,m)$ the output projects onto
$\ell^\vee\otimes\Lambda^2((U/\ell)\otimes V)$, hence the line is
$L=\mathcal O_D(3,0)$, suppressing constant lines. In particular
$$
\operatorname{coker}K_0=i_*L^{\oplus t},\qquad
\operatorname{coker}K_0^\vee=i_*(L^\vee\otimes N)^{\oplus t},
\quad N=\mathcal O_D(2,2).
$$
The second equality also follows by duality for a Cartier divisor.
Twisting the dual map by $\mathcal O_X(1)$ exchanges the two ordinary
wedge constructions up to sign, since $Q\otimes P\to\det Q$ is a perfect
pairing. The right cokernel line after this twist is $\mathcal O_D(0,3)$.

## 2. A simultaneous limit

Suppose equality holds at $3t$. On the parameter space of $3t$ simple
summands take the open where the exterior determinant is nonzero as a
section. At a general center all term images sum directly since their
ranks add to $6t$. Each term with first vector $a$ has image sheaf
isomorphic to $Q/\mathcal O_X a$ in a fixed output direction. The section
of $Q$ has a single regular zero $[a]$, so the kernel of wedging is
exactly $\mathcal O_X a$ by the Koszul sequence. The image is reflexive
by the length-one resolution and local freeness away from that point.
The sum of these sheaves injects, by generic injectivity and torsion
freeness. The dual side has the same description after the indicated twist.

Record the tensor and the two quotients of $F$ and $G^\vee$ by these
sums in the product of tensor space with the two projective Quot schemes.
One may use a dense flat open of the parameters, stable under diagonal
changes of width basis. Take the closure. Its projection contains $M_t$
by properness and the border assumption. The nonempty projective fiber
there has a fixed point under the width torus. For example take limits
successively under the commuting coordinate one-parameter subgroups,
retaining each previous fixed locus. By curve selection there is a
degeneration to this point over a complete discrete valuation ring $R$,
with genuine summands at the generic point. For this last step one can
first compactify the parameter graph also in the summand coordinates,
choose a point above the fixed point, take a curve through it meeting
the dense open, then normalize and complete. Only the special quotients
need to be invariant.

Write $\pi$ for the uniformizer, $\eta$ for the generic fiber, and use
the same bundle letters on $X_R$. Let $H\subset F$, $H'\subset G^\vee$
be the two kernels of the flat quotients. The varying map $K$ factors
through $H$ and $K^\vee$ through $H'$ since the quotients have no
$\pi$-torsion. Thus their special quotients are sheaves $i_*D_L$ and
$i_*D_R^{\rm raw}$ on the reduced quadric. Put
$$
D_R=D_R^{\rm raw}(1,1),\qquad E_L=D_L(-3,0),\qquad E_R=D_R(0,-3).
$$
Each $E$ is a quotient of $\mathcal O_D^{\oplus t}$, with torsion allowed.

The Hilbert polynomials of $i_*D_L$ and $i_*D_R$ are both those of
$$
2t[P]-3t([Q]-[\mathcal O_X])
=3t[\mathcal O_X]-5t[\mathcal O_X(-1)]+2t[\mathcal O_X(-2)]
$$
by the generic description, the universal sequence and flatness. This
uses the twisted right quotient. For a sheaf $E$ of rank $r$ with
$c_1(E)=(a,b)$ and top Chern character $c=\operatorname{ch}_2(E)$
integrated on $D$, the Euler characteristic of $E(p,q)$ is
$r(p+1)(q+1)+a(q+1)+b(p+1)+c$. This follows by additivity from line
bundles on the product. Comparing at $(p,q)=(d+3,d)$ on the left and
$(d,d+3)$ on the right with
$t(3\binom{d+3}3-5\binom{d+2}3+2\binom{d+1}3)$ gives
$$
r=t/2,\qquad a_L+b_L=a_R+b_R=t,\qquad
c_L=-3b_L,\qquad c_R=-3a_R .
$$
This already rules out odd $t$.

## 3. The normalized first Chern classes coincide

The point of taking the two limits together is the equality of subobjects
$$
H'=\operatorname{im}(H^\vee\longrightarrow G^\vee)
$$
on the **total space**, using the map $G\to H$. Both $H$ and $H'$ are
reflexive. On the generic fiber this follows from the term description.
At special points of total codimension at least two the flat quotient has
depth at least one whenever nonzero, so the kernel has depth at least two.
The map from $H^\vee$ is injective by generic invertibility. It suffices
to compare the two reflexive subobjects in codimension one. Horizontally,
away from term centers, the map to the direct sum of the individual
image sheaves dualizes to the sum of the individual dual images. Indeed
each individual image is locally a subbundle there, so restriction to
its dual from the ambient dual is surjective. At the generic point of
the special fiber $K$ is invertible. This proves the equality. Specializing
a dual may still produce a defect.

Localize at the generic point of any curve of $D$ in the special fiber.
The regular local ring $B$ of the total space has dimension three,
$B_0=B/(\pi)$ is regular of dimension two, and the local ring of $D$
is a DVR. Reflexivity gives a free resolution of $H$ of length at most
one over $B$ and $T=\operatorname{Ext}^1_B(H,B)$ has finite length,
since $H$ is free in codimension two. Reduce the resolution and its
dual modulo $\pi$. The comparison gives
$$
0\longrightarrow H^\vee/\pi H^\vee
\longrightarrow H_0^\vee\longrightarrow T[\pi]\longrightarrow0,
\qquad \operatorname{Ext}^1_{B_0}(H_0,B_0)=T/\pi T .
$$
Here $H_0$ denotes the special fiber. The second group is also
$\operatorname{Ext}^2_{B_0}(i_*D_L,B_0)$ by the quotient sequence.
The free part over the divisor DVR contributes zero and the torsion
part contributes its length, by a composition series and the Koszul
resolution of the residue field.

Set $i_*S=H_0/K_0(G)\subset i_*L^{\oplus t}$. Locally $S$ is free
over the divisor DVR. The map $H_0^\vee\to G^\vee$ is injective.
With image $J$, the preceding comparison and flatness give
$J/H'_0=T[\pi]$. Meanwhile $G^\vee/J$ injects into
$\operatorname{Ext}^1_{B_0}(i_*S,B_0)$ by dualizing the defining
sequence of $S$. This Ext group is free over the divisor DVR. Thus the
right torsion has length $\ell(T[\pi])$, equal to $\ell(T/\pi T)$ by
the kernel and cokernel of multiplication by $\pi$. All torsion
multiplicities along curves agree.

For the free parts let $S^{\rm sat}$ be the saturation of $S$ in
$L^{\oplus t}$ with torsion-free quotient. The quotient $G^\vee/J$
is precisely the image of
$$
\mathcal{E}xt^1_X(i_*L^{\oplus t},\mathcal O_X)
\longrightarrow\mathcal{E}xt^1_X(i_*S,\mathcal O_X).
$$
Indeed the map from $G^\vee$ onto the first Ext sheaf is surjective
as $F$ is locally free, and the two boundary maps commute.
On $D$ away from a finite set this is restriction of linear forms
tensored by $N$. The restriction image before this twist is
$(S^{\rm sat})^\vee$ inside $S^\vee$, since the saturation is locally
a direct summand there. Consequently with $B'=S^{\rm sat}\otimes L^\vee$
the normalized left and right free parts in codimension one are
$\mathcal O_D^{\oplus t}/B'$ and $(B')^\vee$. Their determinants agree.
These are natural identifications on the complement of finitely many
points, so they determine the determinant classes. Adding the matched
torsion cycles proves
$$
c_1(E_L)=c_1(E_R)=(a,b),\qquad a+b=t .
$$

## 4. The only possible width-six profile

The fixed torus acts trivially on $D$ with distinct characters on the
width coordinates. Each normalized kernel in $\mathcal O_D^{\oplus t}$
therefore splits by labels. Each of its $t/2$ nonzero summands is an
ideal of the form $I_{Z_j}(-a_j,-b_j)$ with $a_j,b_j\ge0$ and $Z_j$
zero-dimensional, possibly empty. This follows by taking the double dual
of each ideal and factoring out the corresponding effective divisor.
Both lists have $\sum a_j=a$ and $\sum b_j=b$. Subtracting the kernel
classes from the trivial bundle gives on the two sides respectively
$$
3b=\sum_{j\ {\rm left}}(a_j b_j-\ell(Z_j))\le ab,\qquad
3a=\sum_{j\ {\rm right}}(a_j b_j-\ell(Z_j))\le ab.
$$
Since $a+b=t>0$, both are positive and $a,b\ge3$. This excludes $t=2,4$.

For $t=6$ we must have $a=b=3$. Equality in the two sums makes every
$Z_j$ empty. On either side all positive bidegrees occur on a single
label, since every cross term $a_j b_k$ for $j\ne k$ vanishes. In
particular on the left the previously defined $S$ is
$$
S\simeq L^{\oplus 2}\oplus L(-3,-3)
=\mathcal O_D(3,0)^{\oplus 2}\oplus\mathcal O_D(0,-3).
$$

## 5. Lift the negative quotient

On the total space take $\mathcal S=H/K(G)$. The map $G\to H$ stays
injective as a sheaf on the special fiber since $K_0$ does. Thus
$\mathcal S$ is flat over $R$ with special fiber $i_*S$. Generically it
is globally generated, being a quotient of a sum of $Q/\mathcal O_X a$.

Project the special fiber onto $B_1=i_*\mathcal O_D(0,-3)$ and call its
kernel $A_1=i_*L^{\oplus 2}$. Then
$\operatorname{Ext}^1_X(A_1,B_1)=0$. Indeed the local-to-global terms
for one copy are
$$
H^1(D,\mathcal O_D(-3,-3))=0,\qquad
H^0(D,\mathcal O_D(-3,-3)\otimes N)=0 .
$$
The second term uses the normal bundle in the sheaf Ext for a Cartier
divisor, and the first vanishes by the product formula.

For clarity, this vanishing lifts the quotient even if $\mathcal S$
is singular. Over $R/(\pi^n)$ write a lift as $\mathcal S_n\to B_n$
with flat kernel $A_n$ and flat quotient. In $\mathcal S_{n+1}$ let
$J$ be the inverse image of $A_n$. Inside $\pi^n\mathcal S_{n+1}$,
identified with $\mathcal S_1$, take $A_1$. Then
$$
0\longrightarrow B_1\longrightarrow J/A_1\longrightarrow A_n
\longrightarrow0
$$
is killed by $\pi^n$ since $A_n$ reduces into $A_1$. Its class lies in
$\operatorname{Ext}^1_{X_n}(A_n,B_1)=\operatorname{Ext}^1_X(A_1,B_1)$
by derived restriction and flatness of $A_n$ over the base. Take a
splitting and use the inverse image of the section as $A_{n+1}$.
The kernel and quotient are flat by the square-zero flatness criterion,
as multiplication by $\pi^n$ identifies their new layers with $A_1$
and $B_1$. This gives compatible points of the relative Quot scheme.
They give an actual point over the complete DVR by taking an affine
neighborhood of the special point and passing to the inverse limit.

The lifted quotient is nonzero generically by constancy of its Hilbert
polynomial. It has no generic global sections by semicontinuity from
$H^0(X,B_1)=0$. A nonzero quotient of a globally generated sheaf cannot
have this property. This excludes $t=6$ and proves all the required
lower bounds.

## 6. Integral upper certificates

[The four corner formulas](corners.json) are lists of products in order
$(A,B,C)$, with $C$ the output coordinates. Each factor is a list of
triples `[ij, e, c]` encoding $c s^e$ times the $(i,j)$ coordinate
with one-based indices. For instance `[12,-1,1]` means $s^{-1}$ in
row one, column two. The verifier expands over the integers and checks
every exponent through zero, including every coefficient whose target
is zero. Specialization to any field preserves the identities.

Take two corner formulas of widths $h,k$ sharing only summation index
one. Swap the two rows of the second left matrix and of its output,
and relabel summation indices $2,\ldots,k$ there by $h+1,\ldots,h+k-1$.
At the shared index the two surviving rows are complementary. This gives
the full tensor of width $t=h+k-1$ with
$(3h-1)+(3k-1)=3t+1$ products. The script tests all 16 ordered pairs.

The width-one formula is immediate. The width-two formula is the
Bini-Capovani-Lotti-Romani block as displayed by
[Landsberg and Ryder, section 6, equation (2)](https://arxiv.org/abs/1509.08323).
The width-three block is a relabeling of the first eight terms of the
[stored width-five formula](../odd-rectangular-geometric-border/smirnov-5.json).
For zero-based indices $(i,j,k)$ on the old short, inner and width
wires respectively, let $\sigma(2)=1,\sigma(0)=2,\sigma(1)=3$.
The old second input $(j,k)$ becomes the new first input
$(2-j,\sigma(k))$, the old dual output $(k,i)$ becomes the second
input $(\sigma(k),1+i)$, and the old first input $(i,j)$ becomes
the output $(2-j,1+i)$.

### The width-four block

Starting with the support of [Smirnov's eleven products](https://www.mathnet.ru/eng/zvmmf10181),
one can replace the constants by the
[seven-parameter rational formulas](family.json). The keys of each
factor are the same two-digit indices. Multiply the listed coefficients
of $A_{ij},B_{jk},C_{ik}$ respectively by
$$
s^{p_i+q_j},\qquad s^{-q_j+r_k},\qquad s^{-p_i-r_k}.
$$
With $p=(0,0)$, $q=(-2,-2,1,0)$ and $r=(0,2)$ the required 67 active
identities hold in $\mathbf Q(x,y,z,u,v,a,b)$. This describes a family
on an open parameter domain. No moduli dimension or classification of
all formulas is asserted.

To obtain the integral block, first multiply the second factor of
product three by its output coefficient at $22$ and divide the third
factor by the same coefficient. Cancel before specializing. Now take
$$
x=s^2,\quad y=z=s,\quad u=v=1,\quad a=b=0,\qquad
p=(0,-1),\quad q=(-1,-1,1,0),\quad r=(0,2).
$$
This changes the weights and can introduce poles, so the generic
identities alone do not justify the specialization. The family check
compares **each individual product** with the stored finite ternary
formula through degree zero. It checks all 285 supported product
coordinates by exact rational arithmetic. The independent integer
expansion of the stored formula is sufficient for the upper theorem.
It does not require the family or division in the coefficient field.

## 7. Context and reproduction

[Landsberg and Ryder, section 3](https://arxiv.org/abs/1509.08323)
describe the bounds $3t$ and $3t+\lceil t/7\rceil$ and the prospect of
$3t+1$. [Conner, Harper and Landsberg](https://arxiv.org/abs/1911.07981)
give the width-three result.
[Alekseev and Smirnov](https://www.mathnet.ru/eng/spm47) give the
width-four approximate upper and study the distinct ordinary rank.
[Denker et al., Appendix G](https://arxiv.org/html/2608.23399v1#A7)
list the interval $[12,13]$ for width four. The
[previous odd-width argument](../odd-rectangular-geometric-border/README.md)
includes a more general rectangular obstruction and checks the older
rational width-seven tape. Its characteristic exclusions for that tape
do not apply to the integral formula here.

## Alternative integral certificates for width seven

[@legallydav1dpro on X](https://x.com/legallydav1dpro) supplied two
alternative certificates. Each uses 22 products and has maximum pole order
four. Count one entry for each nonzero Laurent coefficient of a factor
and one raw triple for each choice of three entries in a product before
collection, including positive degrees.

| Certificate | Entries | Raw triples | Corner products agreeing through degree zero |
| --- | ---: | ---: | ---: |
| [Original](corners.json) | 224 | 804 | 11 of 11 |
| [Sparse replacement for corner 4](alternatives/sparse.json) | 168 | 292 | 0 of 11 |
| [Termwise patch to corner 4](alternatives/termwise.json) | 224 | 732 | 11 of 11 |

The sparse replacement preserves all eleven leading tensors and the sum
through degree zero. Products 3 and 8 cancel at $s^{-3}A_{24}B_{31}C_{22}$,
a coordinate absent from the original products. The termwise patch instead
replaces products 1 and 5 (one-based) and preserves the specialization
checked by `verify_family.py`. These counts measure representation size.
The border rank is unchanged and no runtime claim follows.

## Reproduction

Run from this directory with assertions enabled.

```sh
set -eo pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
python3 -B verify_family.py
```

The first Python script needs only the standard library. The second
requires SymPy. Both check upper identities. Sections 1 through 5 are a
mathematical proof of the lower bounds, separate from the computations.

Run `python3 -B verify_alternatives.py` with SymPy to check the counts,
the individual products and all ordered joins for both alternatives.
The script also replays the symbolic specialization for the termwise
patch. It uses a temporary directory and leaves the original data intact.
