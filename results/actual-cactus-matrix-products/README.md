# Actual cactus rank of rectangular and square matrix products

Write $M(a,b,t)$ for multiplying an $a\times b$ matrix by a $b\times t$
matrix. The cactus rank $\mathrm{cr}$ is the minimum length of a finite
subscheme of the three-factor Segre variety whose **actual linear span**
contains the tensor. Smoothable rank $\mathrm{sr}$ requires a smoothable
subscheme. We take ranks over the algebraic closure. All lower bounds also
apply to schemes over the original field, and all constructions work over
the original field.

**Theorem 1.** In every characteristic, for $t\ge 1$,

$$
\mathrm{cr}(M(2,2,t))=\mathrm{sr}(M(2,2,t))
=R(M(2,2,t))=\lceil 7t/2\rceil .
$$

The same three ranks coincide at 15 for $M(3,2,3)$ and 20 for $M(3,2,4)$.
Here $R$ denotes ordinary tensor rank. More generally the following lower
bounds hold for arbitrary finite schemes, including nonreduced ones.

| Unordered pair of dimensions | Lower bound on $\mathrm{cr}(M(a,b,t))$ |
| --- | ---: |
| 2, 2 | $\lceil 7t/2\rceil$ |
| 2, 3 | $\lceil 24t/5\rceil$ |
| All other pairs with $a,b\ge 2$ | $(a+b)t$ |

All permutations of the three dimensions are available by cyclically
permuting a trace or transposing and reversing its factors.

**Consequence.** Splitting the width into groups of seven and one
possible remainder, the [all-field Laurent formulas](../short-rectangular-all-fields/README.md)
give geometric border rank at most $3t+\lceil t/7\rceil$ for $M(2,2,t)$.
The gap from actual cactus rank is at least
$\lceil t/2\rceil-\lceil t/7\rceil=5t/14+O(1)$ in every characteristic.
At width eight the actual rank in all three senses above is 28, while
[geometric border rank is between 25 and 26](../rectangular-width-eight-lower/README.md).
A limiting span can be larger than the span of the limiting scheme.

**Theorem 2.** A scheme supported at one point gives

$$
\mathrm{cr}(M(n,n,n))\le 6n^2-10\lfloor n/2\rfloor^2+2 .
$$

For even $n$ this is $7n^2/2+2$, and the bound improves to $7n^2/2$
in characteristic two. The [separate square lower bound](../ordinary-cactus-lower/README.md)
has leading coefficient $11/4$. We make no smoothability assertion about
this one-point construction and draw no conclusion about the exponent.

## 1. Commuting lifts for an arbitrary finite scheme

Work over an algebraically closed field $K$. Put $A=K^{a\times b}$,
$V=K^{b\times t}$ and $W=K^{a\times t}$. For a spanning finite scheme
$Z$ of length $r$ in $\mathbf P(A^*)\times\mathbf P(V^*)\times\mathbf P(W)$,
put $S=H^0(Z,\mathcal O_Z)$. This commutative algebra has dimension $r$.
In each factor choose a linear coordinate nonzero at all support points.
The resulting affine charts contain the whole scheme and trivialize the
three restricted line bundles. Restriction then gives maps
$f:A\to S$, $B:V\to S$, $c:W^*\to S$.

Span membership says that the tensor annihilates the kernel of restriction
on sections of degree $(1,1,1)$. The induced functional on the image
extends linearly to some $\ell:S\to K$. Thus for all $x,v,h$,

$$
h(xv)=\ell(f(x)B(v)c(h)).
$$

Let $D(x)$ be multiplication by $f(x)$, and define $\Pi:S\to W$ by
$h(\Pi z)=\ell(zc(h))$. Then $\Pi D(x)B(v)=xv$ and all $D(x)$ commute.
Testing matrix units makes $B$ injective and $\Pi$ surjective. No
nondegeneracy of the pairing defined by $\ell$ is needed.

At each closed point the residue of $f$ is a nonzero linear functional
since the trivializing coordinate maps to 1. Rank-one matrices span $A$,
so the product of those residue evaluations on $pq^\top$ is a nonzero
polynomial. Choose a rank-one matrix where it is nonzero. Its image is
a unit. If that matrix is $L E_{11} T^{-1}$, replace $D(x),B(v),\Pi$
by $D(LxT^{-1}),B(Tv),L^{-1}\Pi$. The identity still holds and
$D(E_{11})$ is invertible. Base extension for these choices preserves
length and span membership.

## 2. One quotient and simultaneous skew defects

Let $d=a-1$, $s=b-1$, $E=E_{11}$, $Y_i=E_{i+1,1}$ and $X_j=E_{1,j+1}$
for $1\le i\le d$ and $1\le j\le s$. Let $U\subset V$ consist of matrices
with first row zero. The map $\phi_j$ copies row $j+1$ into the first
row of an otherwise zero matrix. Put

$$
J=D(E)B(U)\subseteq\ker\Pi,\qquad
Q=\ker\Pi/J,\qquad q=\dim Q=r-(a+b-1)t .
$$

Both $f_i(u)=D(Y_i)B(u)$ and
$g_j(u)=D(X_j)B(u)-D(E)B(\phi_j(u))$ lie in $\ker\Pi$.
Define $L:U^d\to Q$ by $L(u)=\sum_i f_i(u_i)\bmod J$.
Let $\mathcal A$ be the space of $d\times d$ skew matrices over $U$
with **zero diagonal**, also in characteristic two. Set

$$
h_i(C)=\sum_k f_k(C_{ik}),\qquad H(C)=(h_i(C)\bmod J)_i .
$$

Pair cancellation gives $\sum_i D(Y_i)h_i(C)=0$. Consider

$$
\begin{aligned}
\Phi: U^d\oplus\mathcal A^s&\longrightarrow
\mathrm{im}\,L\oplus(Q^d)^s,\\
(u,C_1,\ldots,C_s)&\longmapsto
\left(L(u),\,(-g_j(u_i)+h_i(C_j)\bmod J)_{i,j}\right).
\end{aligned}
$$

Its kernel is $0\oplus(\ker H)^s$. Indeed, for a kernel element fix $j$,
multiply the first raw representative by $D(X_j)$ and the corresponding
other representatives by $D(Y_i)$ and add. Commutativity cancels the
mixed terms, and the skew terms sum to zero. This leaves

$$
D(E)\sum_i D(Y_i)B(\phi_j(u_i))\in D(X_j)J+\sum_i D(Y_i)J .
$$

Insert the definition of $J$, commute and cancel $D(E)$, then apply
$\Pi$. Since $Y_iU=0$, the sum $\sum_i Y_i\phi_j(u_i)$ belongs to
$X_jU$. The latter uses only the first output row. Every summand uses
a different row $i+1$, hence each vanishes. Running over all $j$
recovers $u=0$. The remaining conditions are exactly $H(C_j)=0$.
This argument acts on representatives in $S$ and needs no action on $Q$.
Dimensions give

$$
dst+s\,\mathrm{rank}\,H\le \mathrm{rank}\,L+dsq . \tag{1}
$$

We also have $2\,\mathrm{rank}\,H\ge(d-1)\,\mathrm{rank}\,L$.
For $d\ge2$ send $(C,C')\in\mathcal A^2$ to the $d-1$ rows
$C_{i,:}+C'_{i+1,:}$. In the kernel, $C_{i,i+1}=0$ and the two
skew symmetries imply $C_{ij}=C_{i+1,j-1}$ for $j>i+1$.
Iteration hits a zero diagonal or adjacent entry. Thus $C=0$ and
then $C'=0$. Both spaces have dimension $d(d-1)\dim U$, so this
map is bijective. Applying $L$ to the rows now surjects onto
$(\mathrm{im}\, L)^{d-1}$ through two copies of $H$. For $d=1$
the inequality is automatic.

Combining with (1) gives the integer dimension inequality

$$
dst\le dsq+\left(1-s(d-1)/2\right)\mathrm{rank}\,L .
$$

Order $a\ge b$. If $s(d-1)\ge2$ this gives $q\ge t$. The remaining
pairs $(d,s)=(1,1),(2,1)$ give $t\le2q$ and $2t\le5q/2$
respectively, since $\mathrm{rank}\,L\le q$. This proves the table.

## 3. Upper witnesses and scope

Strassen's seven products on each width pair and four products on a
last singleton give $\lceil7t/2\rceil$. The division-free
[Hopcroft and Kerr](https://doi.org/10.1137/0120004) upper bounds
give 15 and 20 after permuting dimensions. These are reduced schemes
and hence smoothable. Together with the lower bounds, this proves
Theorem 1.

The ordinary-rank antecedents are Shitov's [width-two argument](https://www.researchgate.net/publication/413758894_Determining_the_tensor_rank_of_2_2_m_matrix_multiplication_with_GPT-56_Sol)
and [Yang's skew construction](https://arxiv.org/html/2609.14393v3).
Here a finite scheme supplies commuting operators, and each input row
uses a separate skew matrix with a common tuple $u$. The
[strict ordinary bound for dimensions 3 and 2](https://arxiv.org/html/2609.22054v1)
does not by itself establish strictness for nonreduced schemes when
$5\mid t$. This remains open in this argument.

For a concrete distinction, the 13 primitive leading terms of the
[Alekseev and Smirnov width-four Laurent formula](https://www.mathnet.ru/eng/spm47)
have distinct supports. Their integer column matrix has ten nonzero
Smith factors, all units. Appending the target gives eleven, again
all units. In every characteristic the limiting points span a vector
space missing the target. Section 2 excludes every length-13 scheme
at this width, including other choices of support.

## 4. A one-point construction for square multiplication

Put $m=\lfloor n/2\rfloor$. Split each physical index into two size-$m$
sets $L,H$ with matching internal coordinates and at most one extra
index. Use a fresh variable for each entry involving an extra index.
For all other entries choose a variable by its row and column within
the block and the following label.

| Factor in $\mathrm{tr}(ABC)$ | HH | LL | LH | HL |
| --- | --- | --- | --- | --- |
| A | X | Z | P | U |
| B | Y | X | P | V |
| C | Z | Y | P | W |

There are $e=7m^2+3(n^2-4m^2)=3n^2-5m^2$ variables, distinct within
each factor. For a commutative cubic monomial assign its occurrences
to the three factors whenever possible. Its ordered trace coefficient
is independent of the assignment.

* A swap of A and B requires both labels to be among X and P. The A
  column is in H and the B row in L in either assignment, so the trace
  vanishes. The other swaps follow by cyclic permutation.
* Orient a three-cycle so the variables move from A to B, B to C and
  C to A. The original labels are in X/P, Y/P and Z/P respectively.
  All columns are in H. If P occurs, some row is in L. After reassignment
  all rows are in L and that P column is in H. Both coefficients vanish.
  Without P the same within-block cycle is tested up to cyclic rotation,
  first in H and then in L. Reversing the comparison covers the inverse.

This also handles repeated occurrences. On the monomial basis of the
polynomial ring define $\lambda$ by this common value on assignable
cubics and zero elsewhere. It evaluates products of the three lists
to the required tensor, with no polarization denominators.

The ideal $I=\{f:\lambda(fg)=0\text{ for every }g\}$ contains all
monomials of degree at least four. The quotient $S$ is finite local
of length equal to the rank of the moment pairing. Only degrees
adding to three pair. If the degree-one by degree-two block has rank
$\rho$, this length is $2+2\rho\le2+2e$.

For even $n$ in characteristic two, the sum of the rows for the diagonal
variables of U, V and W is zero in this block. Indeed the only supported
cubics using one of these private blocks are the entries summed in

$$
\mathrm{tr}(PYW+UPZ+XVP+ZPW+PVY+UXP).
$$

Each uses just one private variable. Contracting each private block
with the identity gives twice the sum of the traces of $PX,PY,PZ$
by cyclicity. The relation is nontrivial, so $\rho\le e-1$.

Finally add 1 to one designated entry in each list. This preserves the
cubic evaluations because all new terms have smaller degree. Divide
each list by its designated unit $w_A,w_B,w_C$, respectively. The
subalgebra of $S$ generated by the normalized coordinates gives a
closed immersion of its spectrum in the product of the three affine
charts. All nonanchor entries are nilpotent. The immersion into the
projective product is closed as well, since the finite scheme is proper
and the target separated. On this subalgebra the functional
$z\mapsto\lambda(w_Aw_Bw_Cz)$ recovers every target coefficient.
This proves Theorem 2. For general Segre-Veronese bounds see
[Ballico, Bernardi and Gesmundo](https://arxiv.org/abs/1707.06389).

## Replay

Both scripts use only Python 3.9+ standard-library modules. Run with
assertions enabled from this directory.

```sh
python3 -IB verify_cubic_moments.py | cmp - punctual.json
python3 -IB verify_witnesses.py
```

The first checks every ordered coefficient at sizes 2, 3, 4, 5, 6, 8,
the characteristic-two row relation for even sizes, and modular ranks.
The second checks all Laurent cancellations, coefficients and unit
pivots. To also check the 324 and 576 ordered Hopcroft and Kerr
coefficients, download the original triads from
[Lille 2 by 3 by 3](https://fmm.univ-lille.fr/2x3x3.html) and
[Lille 2 by 3 by 4](https://fmm.univ-lille.fr/2x3x4.html) into one
directory, keeping the names `2x3x3_tensor.mpl.bz2` and `2x3x4_tensor.mpl.bz2`.
The verifier checks both hashes before parsing integer literals.

```sh
python3 -IB verify_witnesses.py --lille-dir /path/to/triads | cmp - rectangular.json
```

The finite checks complement the arguments for arbitrary dimensions.
No claim of exhaustive priority is made.
