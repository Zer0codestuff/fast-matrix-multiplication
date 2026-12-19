# A uniform deterministic signing algorithm

[The signing theorem](SIGNING.md) used random signs to prove existence.
Here we construct the signs using integer comparisons. No random bits,
eigensolver, semidefinite solver or matrix exponential are needed. We
give two versions with the same first-order exponential base bound
$B=1241/250$.

* For any $\eta>0$, a deterministic family for side $N=2^L$ uses
  $O(N^\eta)$ bit operations and storage to **prepare** its signs.
  Its error coefficient is $O_\eta(B^L\operatorname{poly}(L))$.
* A single infinite deterministic tree uses only $\operatorname{poly}(L)$
  preparation through level $L$. Its coefficient is $B^L\exp(o(L))$
  as an upper bound.

Both preserve the counts of scalar products and additions in the
matrix arithmetic. The preparation bounds exclude traversing the tree
during the multiplication. The construction is intended to settle
uniformity, with large constants and no speed claim.

## 1. Integer score

Prepare a block of $n$ levels with the permutation rule in Section 5
of [the signing theorem](SIGNING.md), starting in state zero. For each
of its $4^n$ output words and both sides prepare diagonal and path
weights as in Section 3 below. They satisfy all the cut tests (2) there.
Denote by $H_j$ the scaled Gram with the first $j$ levels signed and
all later coordinates diagonalized. As in that proof, $H_0\preceq I$
and $H_j=\sum_p Z_p$ over the current parents. Revealing the sign code
at one parent would replace $Z_p$ by one of eight $Y_p$, with

$$
0\preceq Z_p\preceq I,\qquad
0\preceq Y_p\preceq 2 Z_p,\qquad
\operatorname{avg} Y_p=Z_p .
$$

All averages below are over the eight options at one node. No sampler
is involved. Use $k$ the least power of two at least $n$, and set
$t_j=1/(2k(j+1))$. Maintain for each word and side a matrix $M$,
initially $I+t_0 H_0$. During the sweep from level $j$ to $j+1$, process
parents in lexicographic order, updating each matrix by

$$
M\gets M+\Delta,\qquad
\Delta=t_{j+1}Y_p-t_j Z_p .
$$

Inactive parents have both contributions zero. Throughout the sweep
$M$ is the identity plus a sum of positive semidefinite contributions.
The final matrix of the sweep is $I+t_{j+1} H_{j+1}$.

Choose the first of the eight sign codes minimizing the **sum** of
$\operatorname{tr}(M+\Delta)^k$ over all the words and both sides.
We show this score never increases.

### A trace inequality

For positive semidefinite $A,C$ and a power of two $k$,

$$
\operatorname{tr}((AC)^k)\le\operatorname{tr}(A^k C^k).
$$

For $k=2h$, take a unitary Schur triangularization of $T=AC$. The
sum of $2h$-th powers of the absolute diagonal entries is at most
$\operatorname{tr}((T^*T)^h)$. Indeed each squared diagonal entry
is bounded by the squared column norm, then convexity in a spectral
basis bounds the sum of the $h$-th powers of those norms squared.
The diagonal entries are the eigenvalues and the trace of $T^{2h}$
is their power sum. Cyclicity gives
$\operatorname{tr}((T^*T)^h)=\operatorname{tr}((A^2 C^2)^h)$.
Iterate to prove the inequality, including singular matrices.

### One parent

Put $t=t_{j+1}$, $s=t_j$, and drop the parent subscripts.
Since $t\le s\le2t$,

$$
-s I\preceq\Delta\preceq s I,\qquad
\operatorname{avg}\Delta=-(s-t)Z,\qquad
\operatorname{avg}\Delta^2
=t^2\operatorname{avg}Y^2+(s^2-2st) Z^2\preceq 2t^2 Z .
$$

Write $R=M^{-1/2}\Delta M^{-1/2}$ and $F=M^{-1/2} Z M^{-1/2}$.
Then $\|R\|\le1/(2k)$, and $\operatorname{avg} R^2\preceq2t^2 F$
because $M^{-1}\preceq I$. For $|x|\le1/(2k)$ the binomial theorem gives
$(1+x)^k\le1+kx+k^2 x^2$. The terms of degree at least two are bounded
in absolute sum by $k^2 x^2\sum_{a\ge2}2^{2-a}/a!\le k^2 x^2$.
Apply the inequality to each eigenvalue. As $2kt^2\le s-t$,

$$
\operatorname{avg}(I+R)^k\preceq I-k(s-t)F+2k^2t^2 F\preceq I .
$$

By cyclicity and the trace inequality,

$$
\operatorname{avg}\operatorname{tr}((M+\Delta)^k)
\le\operatorname{tr}\left(M^k\operatorname{avg}(I+R)^k\right)
\le\operatorname{tr}(M^k).
$$

Sum over tests. A minimizing code is at least as good as the average.

### Final size

There are $2\cdot4^n$ tests of dimension at most $4^n$. The initial
score is at most $2\cdot16^n(1+1/(2k))^k$. For each final matrix,
the largest eigenvalue to the power $k$ is bounded by the entire score.
Since $k\ge n$ this gives $\|I+t_n H_n\|\le48$. Thus $\|H_n\|=O(n^2)$
uniformly. Section 3 bounds the trace cost before this inflation by
$O((n+1)^2 B^n)$. The block therefore has a full signed Gram bound of
$O((n+1)^4 B^n)$ for every output.

## 2. Uniformity and storage

Section 3 and the reference code use $2^{O(n)}$ bit operations. There
are only exponentially many words, nodes, paths, coordinates, matrix
entries and summands. Products of local rational weights before sums
have polynomial bit length. Even adding exponentially many of these
by multiplying their denominators needs only exponentially many bits.
The rounded dyadic weights have exponents $O(n+\log(n+1))$ by the
fixed positive transition bounds. A common integer denominator per
test and sweep suffices for the trace powers. Matrix dimension is
exponential in $n$ and $k<2n$, so ordinary integer arithmetic gives
the stated single-exponential bound.

For an input of depth $L$ split the levels into a fixed number $b$ of
nearly equal blocks. Start each in state zero and reuse its prepared
table at every subtree at the same boundary. Full Gram bounds tensor
with reset. The result is $O_b((L+1)^{4b}B^L)$ by the leaf comparison.
Taking $b$ sufficiently large in terms of $\eta$ makes preparation
$O(2^{\eta L})$. This schedule can depend on the input **size**.

Alternatively concatenate blocks of lengths $n_i=\lceil\log_2(i+1)\rceil$
for $i=1,2,\ldots$. To reach level $L$ requires only polynomial
preparation in $L$, including the last block. Full blocks have cumulative
overhead $\exp(o(L))$ because $\log(n_i+1)/n_i\to0$. For an incomplete
final block use the elementary absolute mass bound $12^{n_i}$, polynomial
in $L$. These choices define a single infinite tree. In both constructions
the schedule is specified by a table of codes for the current block.
A scalar product path needs only its within-block prefix to look up
the next code.

## 3. Rational preparation of the cut witnesses

Here are the details needed to reproduce the dyadic version. For cuts
$j,k'$ on the two sides let $a=\min(j,k')$, $b=\max(j,k')$.
Split a path into three segments of lengths $a,b-a,n-b$. For the
unrounded left path weight take the product of the following factors,
omitting empty segments. The right weight is its reciprocal.

1. Path on both sides. Use $\sqrt{R_V/R_U}$ for the first segment with
   the Markov weights of [the certificate](SIGNING.md#path-path-certificate).
   Use next digit zero at the end of the segment.
2. Sum on the left and Path on the right, length $l=b-a$.
   Use $m_V\sqrt{3^l/(2\cdot8^l)}$ with support sizes for that segment.
   The scalar equalizes the two trace bounds. If the Path side is
   instead the left, use the reciprocal of the same expression with $m_U$.
3. Sum on both sides. Use $\sqrt{m_V/m_U}$ for the last segment.

Each side's trace bound is at most $96 B^n$ by the three segment
estimates in [Section 5](SIGNING.md#5-a-two-state-support-rule-for-strassen).
Round each full left weight up to a power of two by comparing squares.
This costs less than a factor two on the left and cannot hurt the right.
Combine all weight families by the minimum of row maxima as before.

For clarity, the code computes diagonals separately for each pair of
cuts **before** combining the weights. For cut $c$ on side $X$, take
prefix shape $d(i)$ given by the Markov weights for length $a$ followed
by uniform weights $1/3$ for the remaining $c-a$ digits. For each suffix
$z$, multiply this shape by

$$
\max_p\left[\left(\sum_{i\in S_X(p)}1/d(i)\right)
\sum_{q:z\in S_X(q|p)}w_{pq}\right].
$$

This is exactly the least multiplier that passes cut (2) for the given
shape. The segment proof uses that same shape on the Path parts and
an unrestricted suffix diagonal on the Sum parts, so the trace
estimate applies. Coordinates never used can be omitted. Add all
the diagonals on each side and round each entry up to a power of
four. Both resulting traces are at most $8\cdot96(n+1)^2 B^n$.
Square roots are now dyadic, and the score comparisons are exact.

## Reproduction

Run [the reference implementation](deterministic.py) from this directory
with assertions enabled and Python 3.11 or later.

```sh
python3 -B signing.py
python3 -B deterministic.py --depth 3 --replay
```

The program checks both sides of every cut, all score averages and
the accumulated score at each sweep. The optional replay uses the
earlier independent recursive interpreter, which also runs its own
examples at import time. For depth three the breadth-first sign codes
are

```text
000252640202277442227703513330751777517727711775664466566
```

Codes index triples in lexicographic order with $+1$ before $-1$,
applied before the possible transpose. The tree multiplies the test
matrices of side eight exactly in 343 products and 1,674 additions.
This small replay exercises the construction. Repeating this particular
three-level block does not establish the asymptotic estimate, which
uses increasing block sizes.
