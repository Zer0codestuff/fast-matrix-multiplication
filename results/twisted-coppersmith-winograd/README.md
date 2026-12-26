# Geometric border rank of twisted Coppersmith-Winograd tensors

Let $K$ be algebraically closed, of arbitrary characteristic. All border ranks
are taken in the Zariski topology for ordinary three-factor decompositions.
One can start over any field and extend scalars to its algebraic closure.

For $q\ge 1$, let $R$ be **any** $q\times q$ matrix. Write $a,b,c$ for
columns of $q$ high variables, and use subscripts $0,h$ for separate scalar
variables. Put

$$
T_R = a_0 b^T c+b_0 a^T c+c_0 a^T R b,
\qquad
U_R = T_R + a_0 b_0 c_h + a_0 b_h c_0 + a_h b_0 c_0 .
$$

Write $\operatorname{br}$ for geometric border rank and set

$$
2m=\operatorname{rank}(R^T-R),\qquad d=\operatorname{rank}R .
$$

The difference is alternating even in characteristic two, and $d\ge m$.

**Theorem.** The big tensor always satisfies

$$
\operatorname{br}(U_R)=q+2+m .
$$

The little tensor has $\operatorname{br}(T_R)=2$ for $q=1$. For $q\ge 2$,

$$
\operatorname{br}(T_R)=
\begin{cases}
q+1+m & d=m,\\
q+2+m & d>m.
\end{cases}
$$

The one-product saving occurs, for example, on a direct sum of $m$
strict upper triangular two-by-two matrix units, possibly padded by zeros.
The twist need not be invertible or diagonalizable.

## Consequences and comparison

* For a permutation twist with cycle lengths $s_i$, one has
  $2m=\sum_i(s_i-\gcd(s_i,2))$. Indeed, the kernel of the difference
  is the fixed space of the square of the permutation, counted by cycles
  in every characteristic. For $q\ge2$ both ranks equal $q+2+m$.
  The big permutation family appears in
  [Alman and Vassilevska Williams, Definition 3.1](https://people.csail.mit.edu/virgi/matmultlimits.pdf).
* For $q=2l$ and $J=\left(\begin{smallmatrix}0&I_l\\-I_l&0\end{smallmatrix}\right)$,
  the alternating tensor
  $a_0 b^T J c-b_0 a^T J c+c_0 a^T J b$
  is $T_{-J}$ after the invertible substitutions $a\mapsto -a$ and
  $c\mapsto Jc$ in $T_{-J}$. Its border rank is $3l+2$ outside
  characteristic two and $2l+2$ in characteristic two.
  [Conner, Huang and Landsberg, Theorem 1.3 and Section 7](https://people.tamu.edu/~jml/CHLlaser5-6-21.pdf)
  give the complex upper bound for every $l$ and equality through $q=10$.
  Section 5 below gives a uniform lower bound by a singular-triple argument.

These are single-tensor statements. They give no new bound on the exponent
of dense matrix multiplication. The comparisons identify specific earlier
results and make no claim of priority over all literature.

## 1. Upper bounds

Fix $\Delta=R-R^T$. The matrices with this difference form an irreducible
affine translate of the symmetric matrices. It suffices to prove the big
upper bound on a dense open set there, since a geometric border rank upper
condition is closed. Restricting away the $h$ variables then gives the same
upper for the little tensor.

On $\operatorname{rad}\Delta$, the restriction of $R$ is symmetric.
Generically, its successive principal pivots in a chosen basis are all
nonzero. Split it off by congruence and diagonalize it with these pivots.
Left and right orthogonality to the radical agree. On the remaining
$2m$-space, the generic block $D$ is invertible and $D^{-1}D^T$ has distinct
eigenvalues avoiding $1,-1$. To check nonemptiness, in a symplectic basis
take blocks $\left(\begin{smallmatrix}0&\rho\\\sigma&0\end{smallmatrix}\right)$
with $\rho-\sigma=1$ and both entries nonzero. Choose the ratios and their
reciprocals pairwise distinct and different from $1,-1$. This only excludes
finitely many choices at each step. The matrix $M=D^{-1}D^T$ satisfies
$M^T D M=D$, so its eigenlines pair only with reciprocal eigenlines.
Thus the generic remaining block is an orthogonal sum of $m$ such
off-diagonal blocks, allowing any nonzero entries. All congruences are
legitimate because applying a basis change simultaneously to $a,b$ and
its inverse transpose to $c$ preserves the two identity pairings.

For each nonzero scalar block $d_i$ choose $\alpha^2=d_i$. Use the product

$$
t^{-2}(a_0+t\alpha a_i)(b_0+t\alpha b_i)(c_0+t\alpha^{-1}c_i).
$$

For a two-by-two block with entries $R_{ij}=\rho,R_{ji}=\sigma$, take
the following three products, each times $t^{-3}$.

$$
\begin{aligned}
&(a_0+t^2 a_i)(b_0+t^2 b_i)(c_0+t c_i),\\
&(a_0+\rho t^2 a_i)(b_0+t b_j)(c_0+t^2 c_j),\\
&(a_0+t a_j)(b_0+\sigma t^2 b_i)(c_0+t^2 c_j).
\end{aligned}
$$

The constant terms of the $q+m$ products give exactly $T_R$. All negative
terms are of the form
$s a_0 b_0 c_0 + L_A b_0 c_0 + a_0 L_B c_0 + a_0 b_0 L_C$,
with each linear form $L$ having valuation at least $-2$. Add

$$
t^{-5}(a_0+t^5(a_h-L_A))(b_0+t^5(b_h-L_B))(c_0+t^5(c_h-L_C))
-(s+t^{-5})a_0b_0c_0 .
$$

Every term with two perturbations has valuation at least one.
This gives the three corners and cancels all poles at the cost of just two
more products.

For the special little upper, $T_0$ is the constant term of

$$
t^{-1}\left(\sum_i(a_0+t a_i)(b_0+t b_i)c_i-a_0b_0\sum_i c_i\right).
$$

Adding a rank factorization of $R$ costs $d$ products. When $q=1$, the
difference of $(a_1+t a_0)(b_1+t b_0)(c_1+t R_{11}c_0)$ and
$a_1b_1c_1$, divided by $t$, gives the two-product upper for every twist.

## 2. Simultaneous compression of commutators

We use the following standard interpretation of a border decomposition.
Take an integral tensor over a discrete valuation ring with residue the
target, expressed over the fraction field as a sum of $r$ products. This
is available by taking the closure of the graph of the product-sum map
with its parameter space embedded in projective space, taking a curve
through a point over the target with generic point in the graph, and
normalizing the curve. A finite extension is harmless. Individual products
may have poles. Matrix ranks can only drop upon specializing integral
matrices. A fraction-field subspace of dimension $s$ has a limit of the
same dimension, by intersecting with the ambient free lattice and reducing
the resulting saturated submodule. Every integral vector in that subspace
reduces into the limit.

Let a slice $M$ be invertible of size $n$, with $M_i$ other slices.
For a row probe $p^T$ and column probe $w$ consider the alternating matrix
indexed by the other slices

$$
K_{ij}(p,w)=p^T(M_i M^{-1}M_j-M_j M^{-1}M_i)w .
$$

On a border decomposition all these matrices are integral. We can perturb
the normalizing slice covector by terms of positive valuation to avoid the
finitely many zero evaluations on nonzero summands. Over the fraction
field absorb the evaluations into one factor. Then $M^{-1}M_i=U D_i V$
with $UV=I_n$ and $D_i$ diagonal of size $r$. Put $E=I_r-VU=PQ^T$,
using $s=r-n$ columns in each factor. The diagonal matrices commute, so

$$
[M^{-1}M_i,M^{-1}M_j]=U(D_j E D_i-D_i E D_j)V .
$$

Consequently **the whole family at once** has a representation

$$
K(p,w)=F(p)G(w)^T-G(w)F(p)^T ,
$$

where row $i$ of $F$ is $-p^T M U D_i P$ and row $i$ of $G$ is
$(Q^T D_i Vw)^T$. Both have $s$ columns. In particular every residue
matrix has rank at most $2s$. A fixed projection by congruence on the
slice indices preserves the representation.

For $U_R$, the $a_0$ slice exchanges $0,h$ and acts identically on the
highs. Taking the two physical probes at coordinate $0$ gives precisely
$R^T-R$ on the $q$ high slices. Therefore $r\ge q+2+m$, proving the
big formula.

## 3. An obstruction at equality

Here and below $v\wedge w=vw^T-wv^T$.
Let $H$ have dimension $2m>0$, let $\Omega$ be an invertible alternating
matrix on these coordinates, and let $L\subset H$ have dimension greater
than $m$. Let $v$ range through an affine translate $v_*+L$ and $w$
through all of $H$.

**Lemma.** The family
$K_0(v,w)=\Omega+v\wedge w$ cannot be the coefficientwise residue of an
integral family

$$
K(v,w)=F(v)G(w)^T-G(w)F(v)^T
$$

with $F,G$ affine linear in their separate arguments over the fraction
field, each of size $2m\times m$.

**Proof.** If $m=1$, the upper right entry of the displayed factorization
has coefficient matrix of rank at most two between affine coordinates
$(1,v)$ and $(1,w)$. The target has rank three, since $L=H$ and the
nonzero constant adds one to the rank-two alternating pairing.

Suppose $m\ge2$. Rescale the first column of $F$ and inversely rescale
the first column of $G$ so that this column of $F$ has integral affine
coefficients with a nonzero reduction $f(v)$. This is possible since
$K$ is generically invertible. No boundedness of the remaining columns
is required. Denote the integral column itself by $\tilde f(v)$.

For generic fixed $w$, let $D_w$ be the limit of the column space of
$G(w)$. It has dimension $m$ because $K_0(v,w)$ is generically invertible
(the determinant is already nonzero at $w=0$). The image of $K_0(v,w)$
in $\bigwedge^2(H/D_w)$ is zero for all $v$. Indeed over the fraction
field the projected bivector vanishes, and one can project using an
integral basis extending a basis of the saturated column lattice.
Taking differences gives $l\wedge w=0$ in the quotient for every $l\in L$.
If $w\notin D_w$, this would force $L\subset D_w+Kw$. Then
$\dim L=m+1$ and $w\in L$, impossible for generic $w$ since $m+1<2m$.
Thus $w\in D_w$ and $\Omega$ also vanishes in the exterior square of the
quotient. Equivalently, $D_w$ is Lagrangian for $\Omega^{-1}$.
Indeed $\Omega$ sends its annihilator onto $D_w$ by dimension.
In particular $\ell=w^T\Omega^{-1}$ annihilates $D_w$.

Fix generic $v,v'$ and $w$ and put $u=K(v,w)^{-1}\tilde f(v)$, an integral
vector. Invertibility makes the square concatenation $[F(v),G(w)]$
invertible over the fraction field, so $G(w)^T u=e_1$. It follows that

$$
K(v',w)u-\tilde f(v')=-G(w) F(v')^T u .
$$

The left side is integral. Its residue therefore belongs to $D_w$,
even if the factors on the right have poles. Since
$\ell K_0(v,w)=(1+\ell v)w^T$, reduction followed by application of
$\ell$ gives, on eliminating the scalar $w^T\bar u$,

$$
(1+\ell v)\ell f(v')=(1+\ell v')\ell f(v).
$$

This polynomial identity holds for all $\ell$ because $w$ ranges densely
and $\Omega$ is invertible. Its degree-one part gives $f(v')=f(v)$.
Its degree-two part then gives $\ell(v'-v)\ell f(v)=0$. Taking distinct
$v,v'$ forces $f(v)=0$ identically, a contradiction. $\square$

The argument uses the coupling of different probes in one decomposition.
The pointwise rank inequality alone is at equality on the generic
matrices in this lemma.

## 4. Little twists with an invertible slice

Suppose $R$ is not alternating, so there is an $x$ with $s=x^T R x\ne 0$.
Normalize at the first-mode covector $(1,x)$. The physical slice and
the high slice in direction $a$ are

$$
M=\begin{pmatrix}0&x^T\\ R^T x&I_q\end{pmatrix},
\qquad M_a=\begin{pmatrix}0&a^T\\ R^T a&0\end{pmatrix}.
$$

With row and column probes $(1,u)^T$ (transposed as a row) and
$(1,Rx-s w)$, block inversion gives, on all high indices,

$$
K_0(u,w)=R^T-R+(Ru-R^Tx)\wedge w .
$$

Indeed $M^{-1}=\operatorname{diag}(0,I_q)-
\binom{1}{-R^T x}(1,-x^T)/s$. At $w=0$, Section 2 yields
$r\ge q+1+m$. This suffices if $d=m$.

For $d>m>0$ choose a linear projection $\pi:K^q\to K^{2m}$ that is
injective on $\operatorname{im}(R^T-R)$ and has
$\operatorname{rank}(\pi R)=\min(2m,d)$. These are two nonempty open
conditions on the same affine space. Then
$\Omega=\pi(R^T-R)\pi^T$ is invertible, since the alternating matrix
is a nondegenerate bivector on its image. If $r=q+1+m$, Section 2
after this projection gives a forbidden representation in Section 3.
Here $L=\operatorname{im}(\pi R)$, $v_*=-\pi R^T x$, and the projected
$w$ is arbitrary. Use fixed affine sections of the two surjections to
choose the original probes. This proves the extra unit.

For completeness, whenever $q\ge2$ and $d>0$, the first Koszul
flattening alone gives $r\ge q+2$. Explicitly, on a tensor
$x\otimes y\otimes z$ it sends $u\otimes\beta$ to
$(x\wedge u)\otimes\beta(y)z$ and has rank at most $q$ per summand.
Write $A,B,C$ as low lines plus high spaces. On high $u$ and high
$\beta$, projection onto low-wedge-high times high $C$ is an isomorphism
of dimension $q^2$. Low $u$ and high $\beta$ give rank $d$ in
low-wedge-high times low $C$. High $u$ and low $\beta$ give rank $q$
in high-wedge-high times high $C$, since $u\mapsto(e_i\wedge u)_i$
is injective. The latter two images have zero projection to the first
component and are independent. Thus $qr\ge q^2+q+d$.
This handles $m=0,d>0$ including alternating twists in characteristic two.
The ordinary first-mode flattening has rank $q+1$ for every $R$,
settling $R=0$ and the lower bound for $q=1$.

## 5. Alternating little twists

It remains to consider a nonzero alternating $R$ in characteristic
different from two, with $\operatorname{rank}R=2m$. We prove
$r\ge q+2+m$ by induction on $q-2m$. Choose coordinates by congruence
in which the last $q-2m$ coordinates span the radical.
Write each summand of a border decomposition as
$\lambda_i A_i\otimes B_i\otimes C_i$, taking each factor integral
and primitive, with scalar weights over the fraction field.

**Eliminating a radical coordinate.** If the residue of some $C_i$
has nonzero coefficient at a radical coordinate $j$, set $a_j=b_j=0$
and project the third factor to remove that summand. Concretely, keep
all basis vectors other than $e_j$ and send $e_j$ to the negative sum
of the other components of $C_i$ divided by its $j$ coefficient, a unit.
This is integral and kills $C_i$ exactly. In the restricted target there
is no $c_j$ left, so its residue is precisely the smaller tensor with
one zero row and column deleted. Induction gives
$r-1\ge(q-1)+2+m$. This branch can occur only if $q>2m$.

**An exact singular triple.** Otherwise every third residue belongs to
the low line plus $\operatorname{im}R$. For generic high $x$ use the
three covectors

$$
X=(1,x),\qquad Y=(1,-x),\qquad Z=(1,Rx).
$$

All three pairwise partial contractions of the target vanish by
$R^T=-R$ and $x^T R x=0$. All residue factors have nonzero evaluations
on their respective covectors for a common generic $x$. For the third
mode this uses the chosen coordinate splitting, in which
$\operatorname{im}R$ is the span of the first $2m$ high coordinates.
Normalize the evaluations to one, absorbing units into the weights.

Write $\mathcal T$ for the integral sum, and put
$g_A=\mathcal T(-,Y,Z)$, $g_B=\mathcal T(X,-,Z)$,
$g_C=\mathcal T(X,Y,-)$ and $h=\mathcal T(X,Y,Z)$. All vanish in
the residue. Some weight $\lambda$ has valuation at most zero because
the target is nonzero. Replace its term $\lambda A\otimes B\otimes C$ by

$$
(\lambda-h)
\frac{\lambda A-g_A}{\lambda-h}\otimes
\frac{\lambda B-g_B}{\lambda-h}\otimes
\frac{\lambda C-g_C}{\lambda-h}.
$$

Each new factor evaluates to one. The new total has all three pairwise
contractions exactly zero. The change to each normalized factor has
valuation at least $1-\operatorname{val}(\lambda)$ and the weight changes
by an element of positive valuation. Expanding the difference one factor
at a time proves that the total still has the same residue.

**The two dimensions saved in the defect space.** Use $X,Y,Z$ as low
covectors and the original high covectors in each mode. Let $D_a$ be the
diagonal of high first-factor evaluations, so $D_X=I$ in the extended
notation. Absorb the weights in the second factors. Write $b,U_0$ for
their low row and high rows, and $c,V$ for the low column and high
columns of the third factors written as rows. The high square
$M_0=U_0 V$ of the $X$ slice has residue $I_q$. Set
$U=M_0^{-1}U_0$, $E=I_r-VU$. The exact partial contractions give

$$
bV=0,\qquad Uc=0,\qquad bD_a c=0,\qquad bc=0 .
$$

The row $v(a)=bD_a V$ and column $u(a)=U D_a c$ are integral, with
residues $a^T$ and $R^T a$, respectively. In particular $b,c$ are both
nonzero. On $H=\operatorname{im} E$ of dimension $r-q$, we have
$b=bE$ and $c=Ec$. The bilinear form
$P(a,a')=bD_a E D_{a'} c$ factors through
$\ker(b|_H)/\langle c\rangle$, of dimension $r-q-2$.
Indeed $E D_{a'}c$ is killed by $b$ and $bD_a$ kills $c$.

Commutativity of the diagonal matrices now gives

$$
P(a,a')-P(a',a)=-v(a)u(a')+v(a')u(a).
$$

The right side is integral with residue of rank $2m$ since its matrix
is $R-R^T=2R$. Therefore $2m\le 2(r-q-2)$. This proves the claimed
lower bound and completes the induction. $\square$

## Exact replays

Run from this directory with Python 3.10 or later and assertions enabled.

```sh
python3 -B big.py | diff -u big.json -
python3 -B skew.py | diff -u skew.json -
python3 -B little.py | diff -u little.json -
```

The first expands the big degeneration and checks permutation formulas.
The second expands the alternating upper bound, checks a binary Gram
construction and a Koszul flattening, and verifies the singular-triple
repair with Laurent coefficients and finite-field identities.
The third checks the little slice formula, the exceptional ranks,
the coupled-probe factorization and the transport identity. The replays
exercise finite instances. The proof over a valuation ring, including
the limiting subspace argument, is independent of such tests.
