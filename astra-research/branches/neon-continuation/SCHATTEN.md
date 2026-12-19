# Sharp first-order stability exponents for recursive seven-product multiplication

## The result

Take $N=2^L$. At every node, multiply two by two blocks with any
exact real rank-seven bilinear formula. The formula may differ at every
node and with $N$. Use the recursive product tree down to scalar leaves,
with no data-dependent routing. Assume exact inputs and the independent
relative-error model below.

Write $S_p$ for the Schatten norm, the $\ell_p$ norm of the singular
values. In particular $S_1$ is the nuclear norm, $S_2$ is Frobenius and
$S_\infty$ is the spectral norm. Define $D_{p,q\to r}$ as the largest
norm of the output error derivative in $S_r$ on the two unit balls
in $S_p,S_q$.

**Theorem.** For $2\le p,q\le\infty$ and $1\le r\le\infty$, the
optimal first-order exponent in this entire class is

$$
\alpha=2+1/r-1/p-1/q.
$$

Every such tree satisfies $D_{p,q\to r}\ge N^\alpha$. A single
deterministic family of signed and permuted standard Strassen trees
satisfies $D_{p,q\to r}\le N^\alpha\operatorname{poly}(\log N)$
simultaneously for all these norms. In particular the logarithm of
the optimum divided by $\log N$ converges to $\alpha$.

| Input norms | Output norm | Optimal exponent | Per-level base |
| --- | --- | ---: | ---: |
| Frobenius, Frobenius | spectral | 1 | 2 |
| Frobenius, Frobenius | Frobenius | 3/2 | $2\sqrt2$ |
| spectral, spectral | spectral | 2 | 4 |
| spectral, spectral | Frobenius | 5/2 | $4\sqrt2$ |

The matching is in the exponent. The theorem does not determine the
best constant or the necessity of the logarithmic factors.

A larger range follows by a singular value argument. Put
$(a,b,c)=(1/p,1/q,1-1/r)$, with $1/\infty=0$. The same result holds
for $p,q,r\in[1,\infty]$ whenever

$$
a+b+c\le 2,\qquad \max(a+b,b+c,c+a)\le3/2 . \tag{1}
$$

The upper construction still uses exactly $7^L$ multiplications and
$6(7^L-4^L)$ scalar additions or subtractions. It uses no numerical
change of basis other than signed permutations. The choices have a
separate deterministic preparation cost, discussed below.

**Scope.** The lower bound assumes an actual tree of rank-seven
decompositions, with an independently perturbable multiplication at
each leaf and its exact bilinear contribution propagated to the output.
Extra branches, compensated algorithms, shared computations across
different recursive products and arbitrary rank-$7^L$ decompositions
are outside this statement. The norms here are unitarily invariant.
The [entrywise problem](SIGNING.md) has different input and output balls.

## Model

For each fixed size, a scalar arithmetic operation on its current
operands can return its exact result times $1+\varepsilon t$, with
$|t|\le1$ independently for every operation. Copies, signs and index
changes are exact. No range limits. Write $E(A,B;t)$ for the derivative
at zero of the computed product. The exact product is independent of
$\varepsilon$. Thus

$$
D_{p,q\to r}=\sup_{\|A\|_{S_p},\|B\|_{S_q}\le1,\ |t_i|\le1}
\|E(A,B;t)\|_{S_r}.
$$

This also equals the limit of maximum error divided by $\varepsilon$
at fixed size by uniform polynomial expansion on the compact domain.
It does not predict round-to-nearest errors. We take the derivative
before taking $L$ to infinity. In the upper construction each two-entry
input form uses one signed addition. Each output combines its two or
four terms with a balanced sum. The lower bound already holds when all
operations except one leaf multiplication are exact.

## 1. One leaf gives the universal lower bound

Use the trace convention. Each local formula is a list of triples
$(U,V,W)$ in index order $(i,j),(j,k),(k,i)$. The resulting terms
sum to $\operatorname{tr}(ABC)$ when paired entry by entry with $A,B,C$.
A scalar coefficient can be absorbed into any one leg.

By de Groote's classification, as stated and combined with the symmetry
group in [Chiantini, Ikenmeyer, Landsberg and Ottaviani, Theorem 3.2 and
Proposition 4.1](https://arxiv.org/pdf/1610.08364#page=3), every such
decomposition contains a term with all three matrix legs invertible and

$$
|\det U\det V\det W|=1 . \tag{2}
$$

Indeed the identity triple in Strassen is sent to a triple of the form
$P Q^{-1}, Q R^{-1}, R P^{-1}$ up to conventions, transposes, exchanges
and factor scalings of product one. The determinant product is invariant.
The classification over the complex numbers suffices by viewing the
given real decomposition over that field.

At every step follow this term. The leaf factors $U_*,V_*,W_*$ are
tensor products. The geometric mean of the singular values of a
Kronecker product is the product of those means. By (2) the product of
the three geometric means is one. Perturb this leaf alone. Schatten
duality gives the exact maximum response of the leaf,

$$
\|U_*\|_{S_{p'}}\|V_*\|_{S_{q'}}\|W_*\|_{S_r},
\qquad 1/p+1/p'=1/q+1/q'=1 .
$$

Each norm is at least the geometric mean times $N$ to the reciprocal
norm index. Multiplication proves the lower bound. This part works
even outside (1).

For comparison, **stationary standard Strassen** already has the
stronger lower bound $14^L/N^{a+b+c}$ on its own worst case. Test all
three legs on the identity with the appropriate norm scalings. The
absolute product of the three traces is eight on the identity term and
one on each of the six others. Align the independent leaf errors.
Thus the stationary lower bound exceeds the optimal power by a factor
$(7/4)^L$ before logarithmic losses.

## 2. A pair of projections

First take the endpoint $S_2,S_2\to S_\infty$. Its trilinear test
uses two Frobenius inputs and a nuclear test matrix. The following
construction will also treat the two cyclic permutations of that triple.

All local factors now come from standard Strassen by independent signed
permutations of the three indices at each node. For each of the seven
terms, the output leg $W$ is a scalar multiple of a partial isometry.
For the identity term it has rank two, for every other term rank one.
Set $P_W=WW^T/\|W\|_{\rm op}^2$ and $Q_W=W^TW/\|W\|_{\rm op}^2$.
These are orthogonal projections. Write $u=\operatorname{vec}(U)/\|U\|_F$
and $v=\operatorname{vec}(V)/\|V\|_F$. The elementary identities are

$$
\|U\|_F\|V\|_F\|W\|_{\rm op}=2,\qquad
A_r=uu^T\otimes P_W,\quad B_r=vv^T\otimes Q_W. \tag{3}
$$

Here $r$ in $A_r,B_r$ indexes the local product. Both projections act
in dimension eight. Crucially, $u$ uses indices $i,j$ and $P_W$ uses
the **remaining** index $k$. Similarly $v$ uses $j,k$ and $Q_W$ uses
$i$. Pairing with the shared index instead would spoil the argument.

Average over the 64 orientations given by a swap bit and a second-entry
sign bit on each of $i,j,k$. For either family $F=A,B$,

$$
\operatorname{avg}\sum_{r=0}^6 F_r=I_8. \tag{4}
$$

Indeed each projection is conjugated by the tensor product of the three
independently signed permutations, in its own coordinate order. The
signs erase every off-diagonal entry in the average. Swaps equalize
the diagonal. The sum of ranks is $2+6=8$. Equations (3) and (4) hold
in each cyclic order, giving six families in total.

For a prefix of $h$ levels, one of these families gives

$$
H_h=\sum_{|\pi|=h} F_\pi,
\qquad F_\pi=\bigotimes_{j=1}^h F^{(\pi_{<j})}_{\pi_j}.
$$

The parenthesized superscript specifies the node. We allow a fixed
reshuffle of tensor indices to collect like factors. Each $F_\pi$
is still a projection. Let $M_h$ be the largest operator norm of the
six sums $H_h$.

### Why these sums control a common pair of inputs

Write $U_\pi,V_\pi,W_\pi$ for the prefix forms and use the entrywise
pairing. With $C=xy^T$ of rank one,

$$
|\langle W_\pi,C\rangle|
\le \|W_\pi\|_{\rm op}\|P_{W_\pi}x\|_2\|Q_{W_\pi}y\|_2 .
$$

The projections and the normalization in (3) tensor over the path.
Apply Cauchy-Schwarz to the sum of absolute products, putting the
$x$ factor with the first input and the $y$ factor with the second.
The squared sums after normalization are exactly the quadratic forms
of the two $H_h$ on $\operatorname{vec}(A)\otimes x$ and
$\operatorname{vec}(B)\otimes y$. Consequently, by singular value
decomposition of a general $C$,

$$
\sum_{|\pi|=h}
|\langle U_\pi,A\rangle\langle V_\pi,B\rangle
\langle W_\pi,C\rangle|
\le 2^h M_h\|A\|_F\|B\|_F\|C\|_{S_1}. \tag{5}
$$

The same bound holds with the nuclear norm on either of the other
legs. Every path sees the same three matrices.

## 3. Choosing all orientations deterministically

We give a finite block construction that bounds **every prefix** of the
block. For a block of $n$ levels let $m$ be the least power of two at
least $n$ and set $t_j=1/(7m(j+1))$. At step $j$ extend the six sums
from dimension $8^j$ to dimension $8^{j+1}$. Each parent contributes
$Z=F_\pi\otimes I_8$ before assigning its code and
$Y=F_\pi\otimes\sum_r F_r$ afterwards. Thus

$$
0\preceq Y\preceq7Z,\qquad Z^2=Z,\qquad
\operatorname{avg}Y=Z.
$$

Start each of the six working matrices at $D=I+t_j H_j\otimes I_8$.
Process parents in lexicographic order, adding
$\Delta=tY-sZ$ with $s=t_j,t=t_{j+1}$. Choose the code that minimizes
the sum of the six trace powers $\operatorname{tr}((D+\Delta)^m)$.
Use the lowest code to break ties. At every stage $D\succeq I$.

The [trace power argument](DETERMINISTIC.md#one-parent) applies with
the following constants. We have $\|\Delta\|\le7s$ and in fact
$\|\Delta\|\le\max(s,7t)\le1/(2m)$. Also
$\operatorname{avg}\Delta=-(s-t)Z$ and
$\operatorname{avg}\Delta^2\preceq7t^2 Z$ since
$s^2-2st\le0$. Finally $7mt^2\le s-t$. For
$R=D^{-1/2}\Delta D^{-1/2}$ the binomial bound in that argument gives
$\operatorname{avg}(I+R)^m\preceq I$. The trace inequality for powers
of two then gives
$\operatorname{avg}\operatorname{tr}((D+\Delta)^m)\le\operatorname{tr}(D^m)$.
The minimizing code works for the sum over all six families.

Increasing the dimension tensors each previous working matrix with
$I_8$, multiplying its trace power by eight. Thus at depth $h\le n$

$$
(1+t_h M_h)^m\le 6\cdot 8^h(1+1/(7m))^m .
$$

In particular $M_h=O((n+1)^2)$ at every prefix. All the projections
have entries in quarters. Scaling by common denominators gives an
integer algorithm with $2^{O(n)}$ bit cost. There are exponentially
many nodes and matrix entries, and all powering uses $m<2n$ with
polynomial bit length.

To restrict preparation to $O(N^\eta)$ for any fixed $\eta>0$, divide
$L$ into a sufficiently large **constant** number of nearly equal
blocks, resetting to the same prepared subtree at each boundary.
The sums $H_h$ tensor over complete blocks and one partial block.
The maximum $M_h$ over $h\le L$ is then polynomial in $L$, with degree
depending on $\eta$. This proves the claimed uniformity with separate
preparation. As in [the deterministic signing construction](DETERMINISTIC.md#2-uniformity-and-storage),
using blocks of lengths $\lceil\log_2(i+1)\rceil$ instead gives one
infinite tree with polynomial preparation in $L$ and a subpower
$N^{o(1)}$ loss. Repeating one sufficiently large fixed block also
shows that finite-state rules approach the same infimum in the exponent.

## 4. The internal additions

It is important to pass from (5) to first-order error of the actual
recursion. At first order contributions add, so perturb one level at
a time, keeping everything above and below it exact. Leaf products
contribute at most (5) with $h=L$. At internal level $h$ (root $h=1$)
write $i',j',k'$ for suffix indices of length $L-h$. Fix these indices
and slice the original matrices at these suffixes, giving matrices
$A_{i'j'},B_{j'k'},C_{k'i'}$ of side $2^h$.

* On either input an addition multiplies a whole two-entry form by
  its perturbation factor. With an exact suffix dot product this
  inserts a scalar of magnitude at most one on each relevant prefix
  path, so the two sides together cost at most twice (5) on the slices.
* An output sum can affect just part of an output form. Split by the
  last output digit of this prefix. For each of the four choices,
  zero all other rows and columns of the test slice at this digit.
  Such masking is multiplication by coordinate projections on the
  left and right, contractive for every Schatten norm. Each contributing
  term has at most two addition ancestors in this local balanced sum.
  Thus output perturbations cost at most eight times (5) on the slices.

For any of the three endpoint placements of the nuclear norm, sum
the resulting products of slice norms over $i',j',k'$. This is a
trace product of three nonnegative arrays, bounded by the product of
their Frobenius norms. The square sum of Frobenius slice norms is the
original squared Frobenius norm. The square sum of nuclear slice norms
is at most the original squared nuclear norm. For a rank-one matrix
this follows by splitting its two vectors, then the general case
follows by the triangle inequality in $\ell_2$ and an SVD.

We conclude, at each endpoint, that the error trilinear form is bounded
on the three unit balls by

$$
2^L M_L +10\sum_{h=1}^L 2^h M_h
\le 21N\max_{0\le h\le L}M_h . \tag{6}
$$

For $p,q\ge2$ the Frobenius-to-spectral bound already proves the theorem
by $\|A\|_F\le N^{1/2-1/p}\|A\|_{S_p}$ and the analogous input
inequality, then $\|E\|_{S_r}\le N^{1/r}\|E\|_{\rm op}$.

## 5. More Schatten norms

Use the dual test norm $S_{r'}$ on the third leg. Group the singular
values on each unit ball into index ranges $d,\ldots,2d-1$ with $d$
a power of two, truncating at $N$. Each piece on the first leg has
Frobenius norm at most $d^{1/2-a}$ and nuclear norm at most $d^{1-a}$.
The other two legs use $b,c$. There are at most $(L+1)^3$ triples.

For one triple reorder the sizes as $d_1\ge d_2\ge d_3$ and carry the
corresponding reciprocal indices $a_1,a_2,a_3$ along. Place the nuclear
norm at $d_3$ in (6). The size factor beyond (6) is

$$
d_1^{1/2-a_1}d_2^{1/2-a_2}d_3^{1-a_3}
\le N^{2-a-b-c}.
$$

Indeed the log is linear on the ordered simplex of log sizes. Its
vertices have zero, one, two or three sizes equal to $N$, the others
one. The four checks use respectively the sum bound, a pair bound,
$a_3\le1$, and equality. Sum the triples, giving exponent
$3-a-b-c=\alpha$ as claimed.

## Exact checks and relationship to other metrics

Run with Python 3.13, NumPy and assertions enabled.

```sh
python3 -B schatten.py
```

[The checker](schatten.py) tests all 64 local formulas on all 64
coefficient equations, the 2,688 integral projection identities after
scaling by four, and all six averages. It performs the deterministic
construction for depths one and two, checks the score at every
choice and independently replays the resulting circuits on integer
matrices. The depth-two breadth-first codes are
`0, 0, 26, 41, 41, 26, 51, 51`. The external classification and the
all-depth estimates are mathematical inputs, beyond these finite checks.

The [Frobenius growth factor literature](https://doi.org/10.1016/j.jsc.2025.102524)
studies bounds involving sums of products of norms of term factors.
Here the same matrices must serve all the terms and we optimize the
exponent of the derivative itself. We make no priority claim.
