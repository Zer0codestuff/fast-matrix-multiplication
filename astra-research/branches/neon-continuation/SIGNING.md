# Choosing Strassen signs before seeing the inputs

For the independent relative-error model of [the preceding analysis](ADVERSARIAL.md),
let $D_L(0)$ denote the worst first-order absolute entry error on two
unit boxes, at depth $L$ with scalar leaves. The derivative is taken
before the depth limit. The recursive tree is fixed before either the
inputs or perturbations are selected. Its allowed changes are permutations
and signs on the three indices and the transpose symmetry at each node.

**Result.** There is one infinite tree for which

$$
D_L(0) = O\left((L+1)^5(4.964)^L\right)
$$

at every depth. Its permutations use just two states. Its signs may
vary by node. Even an adversary who sees all the signs is covered.
Consequently the infimum of first-order exponential bases satisfies

$$
2+2\sqrt2\ \le\ B_{\rm opt}\ \le\ 1241/250=4.964 .
$$

The same infimum holds for finite-state controllers, with no bound on
the number of states. In particular a finite-state rule with base below
5 exists. We do not give a small such rule. The earlier explicit
[six-level rule](README.md) retains its separate fixed-precision bound.
Each internal call still uses seven products and 18 additions. No claim
about data movement, observed IEEE errors or fixed positive unit roundoff
follows from the first-order bound here.

A second result identifies the infimum exactly as a regularized
optimization on **supports alone**. The only optimizations on a given
finite tree are four positive scalar tests per output. The proof uses
a matrix concentration bound at each level, with only a polynomial
loss over the entire recursion.

## 1. Leaf formulation

Fix an output word $g$ of length $L$ in the four quadrants. Keep paths
$\pi$ through the product tree that contribute to this word. Write
$u_\pi,v_\pi$ for their two signed input forms, tensor products along
the paths. The absolute output coefficients are one. Define $G(g)$ as
the infimum of $\sqrt{\operatorname{tr}D_U\operatorname{tr}D_V}$ over
positive diagonal matrices and positive path weights satisfying

$$
\sum_\pi \lambda_\pi u_\pi u_\pi^T\preceq D_U,\qquad
\sum_\pi \lambda_\pi^{-1} v_\pi v_\pi^T\preceq D_V .
$$

The diagonals may approach zero on unused coordinates. By the
[leaf comparison](ADVERSARIAL.md#reducing-the-error-to-a-sum-over-leaves),
[vector rounding](ADVERSARIAL.md#turning-vector-witnesses-into-real-inputs)
and [whole-word duality](ADVERSARIAL.md#what-finite-state-analysis-can-recover-at-first-order),

$$
K_G^{-2}\max_g G(g)\ \le\ D_L(0)\ \le\
\left(5+16/(2\sqrt2)\right)\max_g G(g). \tag{1}
$$

Here $K_G$ is the real Grothendieck constant. Only the upper inequality
is needed for the numerical construction. It also follows directly by
weighted Cauchy-Schwarz and the leaf comparison. The lower bound
$2+2\sqrt2$ uses the average product of the two Euclidean norms at a node,
as proved in the same comparison.

## 2. A sign-independent test at a cut

Write $X$ for either side, $x$ for its form, and $w$ for its weights
($\lambda$ on the left and $1/\lambda$ on the right). Cut after $j$
levels. For each active product prefix $p$ and each input suffix
coordinate $z$, require

$$
\left(\sum_{\pi=pq} w_\pi |x_{q|p}(z)|^2\right)
\left(\sum_i\frac{|x_p(i)|^2}{D_X(i,z)}\right)\le 1 . \tag{2}
$$

Here $i$ denotes an input prefix coordinate and $x_{q|p}$ is the suffix
form below $p$. Empty forms are the scalar one. All coefficients in (2)
are determined by supports. Necessity follows by restricting the full
Gram inequality to a single suffix coordinate and discarding all paths
outside $p$. The remaining Gram is a scalar times $x_p x_p^T$, which
gives (2) by diagonal rescaling.

For given $j,k$ let $C_{jk}(g)$ be the infimum of the same trace cost
using only (2) at cut $j$ on the left and cut $k$ on the right, with
reciprocal weights. Set $C(g)=\max_{j,k}C_{jk}(g)$. These are scalar
geometric programs. At the two extreme cuts the constraints simplify to

* **Sum** ($j=0$). Each diagonal entry dominates the weighted sum of
  squared coefficients at that coordinate.
* **Path** ($j=L$). Each separate path satisfies
  $w_\pi\sum_i |x_\pi(i)|^2/D_X(i)\le1$.

The two sides may use different cuts. This detail will matter.

**Combining the weights.** Choose witnesses for each pair with both
traces at most $c>C(g)$, rescaling the weights and diagonals by reciprocal
constants as needed. Denote the weights by $\lambda^{jk}_\pi$. Use the
single family

$$
\lambda_\pi=\min_j\max_k\lambda^{jk}_\pi .
$$

For each $j$ it is bounded above by $\sum_k\lambda^{jk}_\pi$.
For each $k$ its reciprocal is bounded above by
$\sum_j 1/\lambda^{jk}_\pi$. Use the sum of all the proposed diagonals
on each side. Then (2) holds at **every** cut. Indeed the rank-one
matrix inequalities equivalent to (2) add linearly at any fixed cut.
Both traces are at most $(L+1)^2c$.

## 3. Random signs suffice simultaneously for all outputs

Fix the permutations and transposes in advance. Independently at each
node multiply the second coordinate on each of the three indices by
an independent uniform sign. Use the same index signs on the two legs
where an index occurs, so the tensor is unchanged. For each input form,
distinct coordinates have zero expected cross product. The two sides
need not be independent.

Fix one word and one side, using the just-constructed $D=D_X$ and $w$
which are independent of all signs. Let $H$ be the final Gram scaled
on both sides by $D^{-1/2}$, and $H_j$ its conditional expectation
after revealing the signs of the first $j$ levels. Unrevealed suffixes
contribute only diagonals, by independence across levels. In particular
$H_j=\sum_p Z_p$, where $Z_p$ is block diagonal in $z$ with block

$$
\left(\sum_{\pi=pq}w_\pi|x_{q|p}(z)|^2\right)
D_z^{-1/2} x_p x_p^T D_z^{-1/2},\qquad D_z(i)=D(i,z).
$$

Thus $0\preceq Z_p\preceq I$ by (2), and $H_0\preceq I$.
On exposing the next level, the contributions $Y_p$ of the different
prefixes are conditionally independent, with mean $Z_p$. Each local
form has at most two nonzeros. Its outer product is bounded in PSD
order by twice its diagonal, since $(a+b)^2\le2(a^2+b^2)$. Tensoring
with the prefix outer product and diagonal suffix, summing over child
products and scaling gives $Y_p\preceq2Z_p\preceq2I$. This bound is per
parent, even though its children share signs.

For $L\ge1$, let $m=\|H_j\|_{\rm op}$. Conditional on the exposed
levels, the [matrix Chernoff inequality of Tropp, Corollary 5.2](https://arxiv.org/pdf/1004.4389#page=21)
gives

$$
\Pr\{\|H_{j+1}\|_{\rm op}> e^{1/L}m+16L^2\mid\mathcal F_j\}
\le 4^L e^{-8L}.
$$

Indeed the bound at threshold $a$ is at most
$4^L\exp(((e^t-1)m-ta)/2)$ for any $t>0$. This also follows by
maximizing $ta-(e^t-1)m$ in the usual Chernoff formula. Take $t=1/L$
and use $e^t-1\le te^t$. If $m=0$ the sum vanishes almost surely.
Iterating the successful inequalities gives
$\|H\|_{\rm op}\le e(1+16L^3)$.

A union bound over the $L$ steps, both sides and all $4^L$ outputs
costs at most $2L\,16^L e^{-8L}$. Even summed over all positive
depths this is less than one. Thus one assignment of signs to the
entire infinite tree works at every depth for any preselected set of
witnesses, one per word and depth. At a single depth, taking
$c$ arbitrarily close to $C(g)$ gives

$$
\max_g C(g) \le \min_{\rm signs}\max_g G(g)
\le e(1+16L^3)(L+1)^2\max_g C(g). \tag{3}
$$

The first inequality holds for every signing. For the second, there
are only finitely many signings at a given depth. Equivalently one
can retain any fixed slack in the infima. Nothing in this argument
samples the input or the rounding errors.

## 4. Four tests characterize the unrestricted infimum

Let $a_n$ be the minimum over unsigned depth-$n$ orientation trees of
the maximum over outputs of the four $C_{jk}$ with $j,k\in\{0,n\}$.
Then

$$
B_{\rm opt}=\lim_{n\to\infty}a_n^{1/n}=\inf_{n\ge1}a_n^{1/n}. \tag{4}
$$

The endpoint tests tensor under concatenation with reset. Use product
weights and tensor the diagonals. In a Sum test the sums factor, and
in a Path test the two reciprocal-diagonal sums factor. Hence
$a_{m+n}\le a_m a_n$, proving the limit assertion by subadditivity
of the logarithms. Necessity and (1) give the lower bound for every
sequence of trees.

For sufficiency fix $n$ and repeat a minimizing tree, resetting at
every block boundary. For any global pair of cuts each complete block
away from the cuts has two endpoint tests, at cost at most $a_n$ in
the infimum. At most two blocks contain an interior cut. A final partial
block may also occur. The costs of these exceptional blocks are bounded
in terms of $n$ alone. The tests (2) tensor in this situation too, since
a prefix and suffix factor into the corresponding parts of the blocks.
Apply (3) and take roots to get the upper bound $a_n^{1/n}$. For a
finite-state realization arbitrarily close to it, choose a long signed
multiple of $n$ and repeat that whole signed tree with reset. The full
Gram bounds tensor directly, and partial blocks contribute a fixed
factor. This proves (4) for the finite-state infimum as well.

## 5. A two-state support rule for Strassen

Use zero-based term order from [the exact formulas](../neon-stability-theorem/verify_all.py).
State 0 uses standard Strassen. State 1 swaps the inner and column
indices, then uses the transpose symmetry. The next state for term $r$
is bit $r$ of 13 or 19, respectively, counting from the least significant
bit. Either start works. Superimpose the signs of Section 3 independently
at each node.

For the following tests allow **both** starting states together in
the list of paths for a word. We may drop any paths. Complementing both
bits of an output digit complements the corresponding input digits and
permutes terms by $(1\ 4)(2\ 3)(5\ 6)$ without changing transitions.
Thus it suffices to treat the two digits 0 and 1 in trace order.
Each digit has six edges $e$ across the two states. Write $S_X(e)$
for its support on side $X$. For each digit and each destination state,
the three incoming products $|S_U(e)|\,|S_V(e)|$ are $2,2,4$.
The union of input supports on each side per digit has size three.

Here are all four bounds for a segment of length $n$.

* **Sum, Sum.** For a path let $m_X$ be its input support size.
  Use $\lambda=\sqrt{m_V/m_U}$. The trace on either side is
  $\sum_\pi\sqrt{m_Um_V}=2(2+2\sqrt2)^n$, by the incoming masses.
* **Sum, Path.** Use $\lambda=m_V$ and the identity on the active
  right coordinates for the Path test. The left Sum trace is
  $\sum_\pi m_Um_V=2\cdot8^n$, and the right trace is at most $3^n$.
  Cost at most $\sqrt2(\sqrt{24})^n$. The reverse case interchanges
  the sides.
* **Path, Path.** Use the positive coordinate weights below. Cost
  at most $24(1241/250)^{n-1}$ for $n\ge1$.

For a pair of global cuts, split the word at the earlier and later cut.
This leaves at most three segments to which these four bounds apply.
The product of the lists with both starting states includes every legal
path, even though some concatenations mismatch at the boundary. Removing
the mismatches preserves (2). Therefore $C(g)=O((1241/250)^L)$ uniformly.
Sections 1 and 3 give the stated result.

### Path, Path certificate

For a fixed word, give each side's first coordinate digit weight $1/3$
on its three possible symbols. Subsequent weights are transitions
$d_X(p,g,h,a,b)$ from previous input symbol $a$ to current symbol $b$,
where $p,g,h$ are the previous, current and next output digits. All
rows are positive and sum to at most one. For the last digit append
any legal next edge. The next output digit can be fixed in advance,
since either digit has outgoing edges from either state. The product
distribution $D_X$ has trace at most one. For a path $\pi$ write

$$
R_X(\pi)=\sum_{i\in S_X(\pi)}1/D_X(i).
$$

For consecutive edges $e,q$ with digits $g,h$ and any previous digit
$p$, define

$$
r_X(p,e,q)=\max_a
\frac{\sum_{b\in S_X(e)}\phi_X(g,q,b)/d_X(p,g,h,a,b)}
{\phi_X(p,e,a)} .
$$

The maximum is over symbols on some edge of digit $p$ ending at the
start of $e$. Potentials $\phi_X$ lie in $[0.4,1.6]$ there. The
[integer table](signing.json) satisfies all 144 inequalities

$$
r_U(p,e,q)\,r_V(p,e,q)<(1241/250)^2 .
$$

To see the consequence, insert the terminal potential divided by
$0.4$ into the sum defining $R_X$, increasing it. Sum out the last
symbol first, replacing its weighted potential by at most $r_X$ times
the preceding potential. Continue backwards up to the first symbol.
Its initial reciprocal weight is three and there are at most two
choices. Hence $R_X\le24\prod_{j=2}^n r_{X,j}$ and
$\sqrt{R_U R_V}\le24(1241/250)^{n-1}$. Use
$\lambda_\pi=\sqrt{R_V/R_U}$ and multiply both diagonals by the latter
bound to pass the two Path tests.

## Exact replay

Run from this directory with Python 3.11 or later and assertions enabled.

```sh
python3 -B signing.py
```

[The verifier](signing.py) regenerates the 16 local signed formulas,
checks all their coefficient identities, averaging and complement
properties, checks the state masses, and evaluates the potential
ratios using fractions. Transitions in [the table](signing.json) are
millionths, ordered lexicographically by $(p,g,h,a)$, then by $b$.
Potentials are in millionths ordered by $(p,e)$, then by $a$. Edges
are sorted by start, digit and term. Symbol lists are in increasing
order on the union of supports for the digit. A zero potential marks
an unreachable predecessor. The proof only needs the rounded table.
It was found by imposing the row constraints and the ratio bounds
in logarithmic variables, splitting each joint bound into two side
bounds with a free reciprocal scale per triple.

The replay checks the finite inequalities. The concentration and
all-depth arguments are mathematical proofs. A [separate deterministic construction](DETERMINISTIC.md) gives
an explicit algorithm for choosing the signs by integer comparisons.
