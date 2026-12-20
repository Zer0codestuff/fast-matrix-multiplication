# Exact aggregation with a controlled spectral norm on every leg

This is the algebraic part of [the product and error theorem](FRONTIER.md).
All logarithms are natural. We use the tight support and progression
argument of [Coppersmith and Winograd](https://doi.org/10.1016/S0747-7171(08)80013-2)
and the centered simultaneous contraction viewpoint of
[Solomonik and Bläser, Sections 5 and 6](https://arxiv.org/pdf/2610.26563).
The construction below uses both the 011 and 002 types. Its signs,
two complementary embeddings, and rotation of each independent
contraction are chosen to control the norms through repeated aggregation.
The argument uses exact real identities without a border-rank limit.

## 1. Statement

Put $q=8$, $d=q+2=10$, $y=51/2500$ and

$$
\pi=((1+y)/3,\,2(1-y)/3,\,y/3),\quad
H=-\sum_i\pi_i\log\pi_i,\quad
A=(1-y)\log(q)/3,\quad B=\log d .
$$

Write

$$
\tau_0=(B-H)/A=2.3911176807\ldots,\qquad
\theta_0=H/A=0.9999889902\ldots . \tag{1}
$$

There is a sequence of exact square matrix multiplication formulas
with side $m\to\infty$, length $R=m^{\tau_0+o(1)}$, and an integer
$r=m^{\theta_0+o(1)}$ such that every term has three matrix legs
$F=U,V,W$ satisfying

$$
\operatorname{rank}(F)\le r,\qquad
\|F\|_{\rm op}\le \lambda m^{o(1)},\qquad
\lambda^3 r=m^3/R . \tag{2}
$$

The small loss is uniform over all terms. In particular
$\|F\|_F\le\sqrt r\,\lambda m^{o(1)}$. Two strict inequalities matter
for the application, $\theta_0<1$ and $\tau_0+\theta_0/2<3$.
The [rational checker](frontier.py) verifies both. The speed exponent
in (1) is a parameter of this construction. It is not a proposed
improvement to the best known exponent of matrix multiplication.

## 2. Selecting independent contractions

Take a positive multiple $n$ of 7500 and put
$\ell=(1-y)n/3$, $h=yn/3$. In each of three parts take all words
of length $n$ with counts $(\ell+2h,2\ell,h)$ for symbols $(0,1,2)$.
A triple of words is an edge if their coordinatewise sum is two.
Each of the three permutations of 011 occurs $\ell$ times in every
edge, and each permutation of 002 occurs $h$ times. Indeed the
symbol 2 fixes the latter counts, then the symbol 0 fixes the former.

One can select $\exp(nH-o(n))$ edges with disjoint vertices such that
the only edges among their vertices are the selected ones. Here is a
proof to specify the rate and the induced property.

Each part has $V=n!/((\ell+2h)!(2\ell)!h!)$ vertices and all vertices
have the same degree $D$ by symmetry. There are $VD$ edges, and
two vertices from different parts determine the third. Work modulo
$P=6D+1$. Choose a subset $S$ of size $P\exp(-o(n))$ without
nonconstant three-term arithmetic progressions. For completeness use
$b=\lfloor\sqrt{\log P}\rfloor$ digits in base $2a$, where
$a=\lfloor (P/4)^{1/b}/2\rfloor$, for large $P$. Restrict the digits
to $0,\ldots,a-1$ and take a largest class of digit vectors of fixed
squared Euclidean norm. Its size is at least $a^b/(1+ba^2)$.
The integers lie below $P/4$ and doubling or addition is carry free.
A midpoint on a sphere with both endpoints on it forces equality.
This gives the required size since $\log P=O(n)$, with a singleton
sufficing for bounded $P$.

Take independent uniform residues $\alpha,\beta,g_1,\ldots,g_n$.
For the three parts retain vertices whose respective hashes lie in $S$,

$$
\alpha+g\cdot x,\qquad \beta+g\cdot z,\qquad
(\alpha+\beta+g\cdot(2{\bf1}-v))/2 .
$$

On an edge $(x,z,v)$ the hashes form a progression with the last
hash as midpoint, so all must agree. Each edge survives with
probability $|S|/P^2$. Conditional on its survival $g$ is still uniform,
because of the two independent offsets. A different edge sharing one
vertex then survives with probability $1/P$. Equality of the hashes
requires a dot product of $g$ with a nonzero word difference to vanish.
A nonzero component of that difference is a unit modulo $P$, since it
is $\pm1$ or $\pm2$. This works for each shared part.

Keep just the isolated edges in the surviving hypergraph. The expected
number is at least $VD|S|P^{-2}(1-3(D-1)/P)$, which is
$V\exp(-o(n))$. Isolated edges form an induced matching because any
additional edge on their vertices would have survived the hashes.
Stirling's formula gives $\log V=nH+o(n)$. Any smaller subset of this
matching also works.

## 3. One exact signed embedding

Let $w\in\{1,-1\}^d$ have five of each sign and $J=\operatorname{diag}(w)$.
Choose a $d$ by $q$ matrix $E$ with orthonormal columns spanning
$\{{\bf1},w\}^{\perp}$. Its row norms are all $\sqrt{q/d}$, by the
diagonal of $EE^T=I-({\bf1}{\bf1}^T+ww^T)/d$. In each coordinate use
the following maps from a symbol space into $\mathbb R^d$.

| Symbol | Map | Dimension of source |
| --- | --- | ---: |
| 0 | $\mathbf1$ | 1 |
| 1 | $E$ or $JE$ | $q$ |
| 2 | $w/d$ | 1 |

Use the weighted trilinear sum $\sum_{i=1}^d w_i X_iY_iZ_i$.
Below total degree two the sum vanishes. For 000 use $\sum w_i=0$,
and for 001 both choices of the last map give zero by orthogonality.
For 002 the value is one on unit scalars. For 011 choose $E$ for one
active leg and $JE$ for the other. The pairing is exactly $I_q$.
The two choices may be assigned separately for every edge and
coordinate since no selected vertex is shared.

Tensor these maps over the $n$ coordinates, assigning one word per
leg of a selected edge. Every word has degree $2\ell+2h=2n/3$.
A mixed triple that is not an edge has some coordinate of degree
below two by the total degree. It therefore vanishes, regardless of
the other coordinates. The induced property rules out all unintended
edges. A selected triple contracts in the $\ell$ coordinates shared
by each pair of legs, giving $\operatorname{tr}(XYZ)$ for matrices of
side $s=q^\ell$ after reordering the indices.

In particular, for any $K$ selected edges we have a formula for the
sum of $K$ independent such traces of length $D'=d^n$. It evaluates
at each $z\in[d]^n$ the product of the three sums of embeddings over
the tasks, with sign $\prod_j w_{z_j}$. Absorb this common sign in
one leg. The following structure matters.

* For a given task $i$, leg and $z$, its matrix of coefficients is
  $\gamma F_{i,z}$, with $\gamma=(q/d)^\ell d^{-h}=s/d^{n/3}$.
  Each $F_{i,z}$ is rank one and has unit Frobenius and operator norms.
  Indeed the two groups of $\ell$ active indices give an outer product
  of row vectors and all other contributions are scalars.
* For a fixed leg the column spaces of the maps from distinct tasks
  are orthogonal. Their words differ in a coordinate, and the three
  symbol spaces are orthogonal in the ordinary Euclidean metric,
  independently of the choice of $E$ or $JE$. The common sign on one
  leg preserves orthogonality. Each map is a scaled isometry.
  Consequently, with $F_{i,z}$ referring to the same leg throughout,

$$
\sum_z\operatorname{vec}(F_{i,z})\operatorname{vec}(F_{j,z})^T
 =\mathbf1_{i=j}(D'/s^2)I_{s^2}. \tag{3}
$$

For the factor in (3) take the trace, using $\|F_{i,z}\|_F=1$.
These facts survive independent orthogonal changes of the three
matrix indices within each task, applied consistently on the two
legs sharing an index. They preserve the trace of each independent
matrix product.

## 4. Promoting a square formula

Suppose we have a square formula of side $m$, length $K$, with
parameters $r,\lambda,T$ satisfying $r\lambda^3=m^3/K$. On each
leg separately write $M_i$ for term $i$ divided by $\lambda$.
Maintain

$$
\operatorname{rank} M_i\le r,\qquad \|M_i\|\le T,\qquad
\sum_i M_i M_i^T=\sum_i M_i^T M_i=(Kr/m) I_m . \tag{4}
$$

The scalar product has all parameters one. Suppose Section 2 supplies
at least $K$ tasks. Apply the outer formula to $m$ by $m$ blocks of
side $s$. Its $K$ products give exactly the independent trace sum from
Section 3 after inserting the outer linear forms. The trace identity
holds on blocks by comparing the coefficients in the fixed cyclic
order. We obtain a new formula with parameters

$$
m'=ms,\quad K'=D',\quad r'=Kr,\quad \lambda'=\lambda\gamma,\quad
r'(\lambda')^3=(m')^3/K'.
$$

Its normalized leg matrices are

$$
M'_z=\sum_{i=1}^K M_i\otimes F_{i,z}. \tag{5}
$$

Their ranks are at most $Kr$. For the left covariance, (3) gives
$\sum_z F_{i,z}F_{j,z}^T=\mathbf1_{i=j}(D'/s)I_s$.
Taking the tensor product with the old covariance proves (4) at the
new parameters. The right covariance follows identically.

**Spectral norm.** Choose independent uniform signed permutation
matrices on the three indices of every task. For fixed $z$ and leg,
the summands of (5) are independent centered matrices with norms
at most $T$. Since the row and column factors of $F_{i,z}$ are unit
vectors under independent signed permutations, the two variance
matrices of (5) are both

$$
\sum_i M_i M_i^T\otimes I_s/s=(r'/m')I_{m'}
$$

or the corresponding right covariance. If $r'\le m'$ their norms
are at most one. For $T\ge1$ the
[rectangular matrix Bernstein inequality, Theorem 1.6.2](https://users.cms.caltech.edu/~jtropp/books/Tro14-Introduction-Matrix-FnTML-rev.pdf#page=14)
therefore gives

$$
\Pr\{\|M'_z\|\ge u\}\le
2m'\exp\left(-\frac{u^2}{2(1+Tu/3)}\right).
$$

A union bound over the three legs and all $D'$ terms gives a
simultaneous choice with $T'=10 T\log(12m'D')$. No independence
over $z$ is used. Thus (4) holds again, with only a logarithmic
factor per promotion.

## 5. Iteration and rates

Fix $0<\rho<H/B$ and a positive integer $J$. Choose lengths
$n_1,\ldots,n_J$ tending to infinity through multiples of 7500,
with $n_{j-1}/n_j\to\rho$, for example by rounding
$\rho^{J-j}n_J$. Starting at the scalar formula, promote $J$ times.
The previous length in products at step $j>1$ is $d^{n_{j-1}}$,
strictly below the available $\exp(Hn_j-o(n_j))$ for large lengths.
At every step

$$
\log m_j=A\sum_{i=1}^j n_i,\qquad
\log K_j=B n_j,\qquad
\log r_j=B\sum_{i=1}^{j-1}n_i .
$$

Since $\rho B<H<A$, we have $r_j\le m_j$ for large lengths,
as needed in Section 4. With $J$ fixed, $T_J$ is at most a fixed
power of $n_J$, so $\log T_J=o(\log m_J)$. In the limit

$$
\frac{\log K_J}{\log m_J}\longrightarrow
\frac{B}{A}\frac{1-\rho}{1-\rho^J},\qquad
\frac{\log r_J}{\log m_J}\longrightarrow
\frac{B}{A}\frac{\rho-\rho^J}{1-\rho^J}.
$$

Now let $J$ tend to infinity and $\rho$ increase to $H/B$, choosing
the lengths sufficiently large at each step. This diagonal sequence
proves (1) and (2). All selected formulas are finite. The proof
requires no bound on the efficiency of finding the matching or the
rotations as the base size grows.
