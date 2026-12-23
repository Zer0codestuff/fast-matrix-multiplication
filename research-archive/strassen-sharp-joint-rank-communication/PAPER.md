# Sharp rank expansion and word communication for recursive Strassen multiplication

**Abstract.** For any one subset of the native scalar product labels
of recursive Strassen multiplication, its cardinality is at most
the geometric mean of the ranks in **any two** factor matrices raised
to $\log_4 7$. This exponent is sharp. The inequality holds over every
field, even when each recursive node independently chooses its exact
rank-seven base formula. It closes the rank-expansion gap between the
algebraic communication bound of Ju, Zhang and Solomonik and the
known fixed-computation-graph bound. In particular, the optimal
two-level word communication for this native product family is
$\Theta(n^{\log_2 7}/M^{\log_4 7-1}+n^2)$ even if arbitrary linear
re-encoding, interleaving, spilling and repeated evaluation of native
products are allowed. The sequential lower bound already holds for
reads. We also obtain parallel receive-volume bounds. The result is
for prescribed recursive bilinear products, not unrestricted
matrix multiplication.

## 1. Statement

Let $F$ be any field, let $n=2^k$, and fix a complete depth-$k$
recursive matrix multiplication formula. At each internal node
substitute any exact rank-seven formula for $2\times2$ matrix
multiplication on the current four subblocks of each operand. Choices
may depend on the node, but are fixed before the input is given.
Write $T$ for a subset of the $7^k$ native scalar product labels.
Let $r_A(T)$ and $r_B(T)$ be the column ranks of the corresponding
two collections of input linear forms. Let $r_C(T)$ be the rank of
the corresponding output vectors. Set $g=\log_4 7$.

**Theorem 1 (joint rank expansion).** For every such $T$ and every
distinct pair $i,j$ of modes,
$$
 |T|\le [r_i(T)r_j(T)]^{g/2}.
 \tag{1}
$$
In particular, $|T|\le [r_A(T)r_B(T)r_C(T)]^{g/3}$. With a
sum-rank budget of $2m$ for any pair, or $3m$ for all three,
the maximum cardinality is exactly $m^g$ at every $m=4^j$ with
$0\le j\le k$. For arbitrary $1\le m\le 4^k$ it lies between
$m^g/7$ and $m^g$. Independent invertible changes of coordinates
on the three full legs preserve these statements.

We first prove a weighted inequality for the seven columns of the
base case, using their exact ranks over $F$. All weights and powers
used in the rank inequalities are real, regardless of $F$.

## 2. A weighted inequality for the seed

For one base factor matrix $D$, define
$$
 G_D(x)=\max_{I\text{ independent in }D}\ \sum_{i\in I}x_i,\qquad
 x\in\mathbb R_{\ge0}^7.
$$
For any two distinct matrices $D,E$ of the standard Strassen
triplet we claim that
$$
 \sum_{i=1}^{7}(x_i y_i)^{g/2}
 \le [G_D(x)G_E(y)]^{g/2}.
 \tag{2}
$$

Normalize both norms to one, since a zero norm forces every
coordinate to be zero. If $r_D(S)$ denotes the column rank of $S$,
the descending greedy independent-set algorithm gives
$G_D(x)=\int_0^\infty r_D(\{i:x_i\ge t\})\,dt$. Indeed, it attains
the rank of every prefix in an order of decreasing weight. The
indicator-vector layer cake now expresses normalized $x$ as a
convex combination of the vectors $\mathbf{1}_S/r_D(S)$ for
nonempty $S$: the mixing coefficients are the lengths of the
nonzero threshold intervals times the corresponding ranks. The
same holds for $y$ in its own matroid.

The product power is not separately convex. Write $q=g/2$ and
use the separately convex majorant
$$
 \psi(x,y)=(1-q)\max(x,y)^g+q\min(x,y)\max(x,y)^{g-1}.
$$
It is zero at $(0,0)$ and majorizes $(xy)^q$ by the tangent
inequality $t^q\le 1-q+qt$ for $0\le t\le1$. For fixed $y$ it
is affine in $0\le x<y$. For $x>y$ its second derivative is
$q(g-1)(2-g)x^{g-3}(x-y)\ge0$. At $x=y>0$ the two slopes
agree; if $y=0$ it is also convex. Symmetry gives convexity
in the other coordinate. Two applications of Jensen reduce (2)
to showing $\sum_i\psi(X_i,Y_i)\le1$ for every pair of
restricted-uniform vectors.

### A compact exact certificate

In the product order of Appendix A, the column matroid in each
mode consists of three triangles sharing central label 1, whose
peripheral pairs are:
$$
\begin{array}{c|ccc}
 A&(3,4)&(2,6)&(5,7)\\
 B&(2,5)&(3,6)&(4,7)\\
 C&(2,4)&(3,5)&(6,7)
\end{array}
$$
The three endpoint choices $(3,6,7)$, $(2,3,4)$, and $(2,5,6)$,
respectively, together with label 1, give determinants $1,-1,1$.
In each pair, the sum or difference of its two columns is label 1
up to sign. Thus the quotient by the central line has three
independent pair directions. If a subset touches $h$ pairs, its
rank is $h+1$ when it contains label 1 or a full pair, and is
$h$ otherwise. This also proves the rank claims in characteristic
two.

Rank $r$ permits at most $2r-1$ labels. At rank 2 or 3 the
maximum requires the central label and respectively one or
two full pairs. Two different modes have no peripheral pair in
common, so their maximizers of the same rank 2 (one included
pair) or 3 (one omitted pair) cannot coincide. For any two
subsets of ranks $r,s$, their maximum sizes are $S=2r-1$,
$U=2s-1$ and their overlap is at most
$H=\min(S,U)-\mathbf{1}_{r=s\in\{2,3\}}$.

Suppose $r\le s$. For support lengths $a,b$ and overlap $h$,
the sum of the seven majorants is
$$
 h r^{-g}(1-q+qr/s)+(a-h)(1-q)r^{-g}
                +(b-h)(1-q)s^{-g}.
 \tag{3}
$$
After regrouping, the coefficient of $h$ is nonnegative:
$q(r/s)r^{-g}\ge(1-q)s^{-g}$ follows from $q>1/2$,
$s\ge r$ and $g>1$. The coefficients of $a,b$ are also
nonnegative. Replace $a,b,h$ by $S,U,H$. All coefficients
in the displayed, unregrouped form are now nonnegative
and nonincreasing in $q$ when the rank powers are held fixed.
Use $q\ge1403/2000$ and the rational upper bounds
$1,189/500,43/200,1/7$ for $r^{-g}$, $r=1,2,3,4$.
These follow from
$4^{1403}<7^{1000}$,
$7\cdot189^2>500^2$ and
$3^{1403}\cdot43^{1000}>200^{1000}$.
The ten resulting exact bounds are:
$$
\begin{array}{c|rrrr}
 r\backslash s &1&2&3&4\\ \hline
 1&1&218729/250000&236713/300000&8173/11200\\
 2& &490833/500000&249297/250000&12695493/14000000\\
 3& & &197671/200000&2176737/2240000\\
 4& & & &1
\end{array}
$$
Every entry is at most one. This proves (2). The companion
program exhaustively checks the same base inequality using
a separate integer upper-power test, without the rank-class
shortcut, and verifies all minors and exact equality cases.

## 3. Tensorization with independent node choices

Let the factor vectors in mode $i$ at a root be
$a_1,\ldots,a_7$. In child $t$ every leaf factor in this mode
is $a_t$ tensored with its child suffix factor. Thus for each
independent set $I$ in the root factor matrix, the spaces
$a_t\otimes\operatorname{span}(T_t)$, $t\in I$, are in direct sum,
where the span is taken in mode $i$ and $T_t$ denotes the labels
of $T$ in child $t$. To see this, apply dual covectors isolating
the individual independent outer factors. There is no assumption
that two child suffix spans are equal, or that different modes
use the same independent root set.

Put $x_t=r_i(T_t)$ and $y_t=r_j(T_t)$. The direct-sum argument
gives $r_i(T)\ge G_D(x)$ and $r_j(T)\ge G_E(y)$ for the two
root matrices. By induction on depth and then (2),
$$
 |T|\le\sum_t (x_t y_t)^{g/2}
      \le [G_D(x)G_E(y)]^{g/2}
      \le [r_i(T)r_j(T)]^{g/2}.
$$
At depth zero there is at most one scalar label, and empty child
pieces contribute zero. By de Groote's equivalence theorem
[5, 6], an exact rank-seven base formula is transported from
standard Strassen by invertible mode changes, nonzero factor
rescalings, and simultaneous term relabeling, with any tensor
mode permutation handled by its coordinate identification.
The matched rank functions and (2) are invariant under these
operations. Thus this argument applies separately at every node.
For the explicit orbit of the standard formula, it also stands
without invoking a classification theorem.

Multiplying the three pair inequalities and taking cube roots
gives the three-mode assertion. A full depth-$j$ subtree has
$7^j$ labels and ranks $4^j$ in each mode: the upper bound is
the available dimension, and the rank lower bound follows
inductively from full root rank four and the direct-sum
argument. Multiplying by fixed nonzero prefix factors does
not change rank. AM--GM gives the upper sum-rank envelope,
and the largest $4^j\le m$ yields the lower within factor 7.
All ranks are unchanged by invertible full-leg coordinate
changes. This proves Theorem 1.

## 4. Communication when native products can be recomputed

**Model.** An exact fixed straight-line execution uses field
words and arbitrary field-linear operations between data-data
multiplications. The permitted data-data multiplications are
evaluations of the prescribed native products of an $A$-linear
form and a $B$-linear form, up to nonzero scale. They can occur
in any order and be repeated without restriction. Partial
linear combinations can mix the inputs with computed bilinear
terms, and may be spilled, reloaded, or recomputed. Operands
must be available as field words where used. No data-dependent
branching, multiword packing or alternate paired products are
included. In the two-level machine the inputs begin in slow
memory, computations use the $M$-word fast memory, and outputs
are written to slow memory.

**Theorem 2 (sharp communication).** In this model, with the
usual nontrivial minimum cache size, the optimum sequential
word communication for an unrebased tree is
$$
 \Theta\!\left(\frac{n^{\log_2 7}}{M^{\log_4 7-1}}+n^2\right).
$$
The lower bound already applies to reads and survives any
invertible global physical rebasing that preserves the matrix
multiplication tensor. Parallel bounds are given below.

The two-input native dyads are independent. At the root the
seven tensor products of the two base encoder columns have a
unit $7\times7$ minor (checked in Appendix A's replay).
Regrouping the raw leg axes, the full native span is the
direct sum of each root dyad tensored with its corresponding
child dyad span. Thus independence follows at every depth.
All decoder columns are nonzero. Independence, and equality
of the final physical output polynomial to the specified
decomposition, therefore force the execution to evaluate
each of the $R=7^k$ labels at least once. This is a statement
about formal coefficients, not about arbitrary independent
assignments of numerical values to products.

**Sequential lower bound.** Partition the execution after
each $M$ reads from slow memory, regardless of writes. In
any epoch the degree-one projections of at most $M$ resident
words and at most $M$ incoming words span the degree-one
projection of every accessible operand. A linear operation
preserves this assertion; a permitted data-data product
adds only a mixed-degree term and hence has zero degree-one
projection. The $A$- and $B$-operand forms lie in disjoint
degree-one coordinate spaces. For the set $T$ of distinct
native labels evaluated in the epoch,
$$
 r_A(T)+r_B(T)\le M+\#\{\text{epoch reads}\}\le2M.
$$
By Theorem 1, $|T|\le M^g$. Assign each of the $R$ required
labels only to its first evaluation. For total reads $Q$,
$$
 R\le (Q/M+1)M^g.
$$
If $M\le n^2/2$, this yields the first term of Theorem 2.
In every regime each original coordinate influences the
matrix product, so all $2n^2$ input words must be read.
These compulsory reads also cover the first term when
$M>n^2/2$. This argument does not constrain output
contributions to a single epoch. In particular partial
contributions from multiple evaluations of the same label
do not affect the count.

**Matching upper bound.** Use a power-of-two resident tile
size $b=\Theta(\min(n,\sqrt M))$ with a small fixed constant.
The resident depth-first recursion uses $O(b^2)$ total
workspace since concurrently live sizes sum geometrically.
At above-cache nodes stream the input combinations of each
child and the child output contributions, paying $O(n^2)$
word transfers per visited node of size $n$. The recurrence
$Q(n)\le7Q(n/2)+O(n^2)$ with $Q(b)=O(b^2)$ yields the
claimed upper bound. Every local map has constant dimensions,
irrespective of gauge. An arbitrary whole-tree physical
rebasing may cost additional communication to implement;
the per-tree matching upper here is for the unrebased
recursive formulas.

**Parallel bandwidth.** Assign each label to a processor
that evaluates it first, breaking ties arbitrarily. Some
processor is assigned at least $R/P$ labels. If it initially
holds at most $N_0$ input words, all its further input-dependent
data must arrive in charged words. The same degree-one argument
over its entire history gives receive volume at least
$2(R/P)^{1/g}-N_0$. With balanced inputs
$N_0=O(n^2/P)$ this is $\Omega(n^2/P^{1/g})$ for growing
$P$. With $M$ local words, divide each local history after
every $M$ receives; if $Q_{\max}$ is largest receive
volume, then
$R\le P(Q_{\max}/M+1)M^g$ and
$Q_{\max}\ge R/(P M^{g-1})-M$.
All newly accessible input-dependent words beyond initially
held or resident words are charged, including reads from
any shared or backing store. These are bandwidth statements,
not latency or arithmetic-work claims.

### Equivalent orientation of the native restriction

The lower bound also holds when the rule is that each nonzero
oriented paired gate belongs to the fixed linear span of the
native dyads. Indeed the only rank-one lines in that span are
the native lines. In each base encoder pair the 21 vectors
$(a_s\wedge a_t)\otimes(b_s\wedge b_t)$, $s<t$, have a unit
minor, as checked by the portable replay. They are the
coefficients of $\lambda_s\lambda_t$ in the $2\times2$
minors of $\sum_t\lambda_t a_t\otimes b_t$. Rank one implies
all $\lambda_s\lambda_t=0$, hence at most one nonzero
coefficient. The unit-minor fact transports through all
allowed equivalences. For a tree dyad, separately contracting
its two inner legs gives outer images $U,V$ with
$U\otimes V$ in the root pair span. Over the algebraic
closure, a projective line times a point cannot map into
finitely many native projective points. Thus both outer
images are one-dimensional and their outer dyad is one
of the root rays. The root dyad projection now selects its
unique child span, and induction gives a native leaf ray.
This also holds after whole-leg invertible rebasing.
This paragraph is unnecessary when products are specified
by label rather than by their span.

## 5. Relation to prior results

Ju, Zhang and Solomonik [1, Lemma 33, Corollaries 34–35]
analyze arbitrary linear evaluation graphs of the Strassen
bilinear formula in their no-recomputation communication
model. Their expansion function
$\min(r_A,r_B,r_C)^{\log_2 3}$ gives sequential
denominator $M^{\log_2 3-1}$. Remark 1 following Corollary
34 compares the known sharp graph-based exponent and
identifies the loss from separate low-rank subset estimates.
The three-mode consequence of Theorem 1 gives
$E(r_A,r_B,r_C)=(r_A r_B r_C)^{g/3}$ in their framework,
with $E_{\max}(M)=M^g$ by AM--GM. The two-input part is
stronger for this purpose: it proves the same exponent
without charging an output dimension to an epoch, and
so admits recomputation by a first-evaluation charge.

The sharp exponent for the fixed recursive computation graph
was established by Ballard et al. [2]; Bilardi and De Stefani
[3] allow recomputation of that graph. De Stefani [4] permits
nonuniform recursive hybrid graphs and recomputation. Those
models use the encoder/child/decoder connections of the
recursive computation graph, even if its schedules are
arbitrary. Theorem 2 permits cross-child linear synthesis
of the same native products without these prescribed
connections. It does not subsume the hybrid cutoff
statements of [4], nor prove a bound for unrestricted
matrix multiplication or a new arithmetic exponent.
The general rank-expansion communication method is due to
Solomonik, Demmel and Hoefler [7].

### References

1. C. Ju, Y. Zhang and E. Solomonik, *Communication Lower Bounds
   for Nested Bilinear Algorithms via Rank Expansion of Kronecker
   Products*, Foundations of Computational Mathematics 25
   (2025), 55–101. [DOI](https://doi.org/10.1007/s10208-023-09633-8);
   [accepted arXiv manuscript](https://arxiv.org/abs/2107.09834v4).
2. G. Ballard, J. Demmel, O. Holtz and O. Schwartz, *Graph
   Expansion and Communication Costs of Fast Matrix Multiplication*,
   Journal of the ACM 59(6), article 32 (2012).
   [DOI](https://doi.org/10.1145/2395116.2395121).
3. G. Bilardi and L. De Stefani, *The I/O Complexity of Strassen's
   Matrix Multiplication with Recomputation*.
   [Manuscript](https://arxiv.org/abs/1605.02224).
4. L. De Stefani, *The I/O Complexity of Hybrid Algorithms for
   Square Matrix Multiplication*, ISAAC 2019, article 33.
   [DOI](https://doi.org/10.4230/LIPIcs.ISAAC.2019.33).
5. H. F. de Groote, *On Varieties of Optimal Algorithms for the
   Computation of Bilinear Mappings I. The Isotropy Group of a
   Bilinear Mapping*, Theoretical Computer Science 7 (1978),
   1–24, especially (4)–(8).
   [DOI](https://doi.org/10.1016/0304-3975(78)90038-5).
6. H. F. de Groote, *On Varieties of Optimal Algorithms for the
   Computation of Bilinear Mappings II. Optimal Algorithms for
   $2\times2$-Matrix Multiplication*, Theoretical Computer Science
   7 (1978), 127–148, Theorem 0.1(i).
   [DOI](https://doi.org/10.1016/0304-3975(78)90045-2).
7. E. Solomonik, J. Demmel and T. Hoefler, *Communication Lower
   Bounds of Bilinear Algorithms for Symmetric Tensor Contractions*,
   SIAM Journal on Scientific Computing 43 (2021).
   [DOI](https://doi.org/10.1137/20M1338599);
   [manuscript](https://arxiv.org/abs/1707.04618).

## Appendix A. Seed and reproducibility

Use row-major order on the four coordinates and let the third
leg be the trace-paired dual, so it encodes the transpose of
the usual physical output-vector arrangement. The seven triplets
of coefficient vectors are:

| Label | A coefficients | B coefficients | Trace-output coefficients |
|---|---|---|---|
| 1 | (1,0,0,1) | (1,0,0,1) | (1,0,0,1) |
| 2 | (0,0,1,1) | (1,0,0,0) | (0,1,0,-1) |
| 3 | (1,0,0,0) | (0,1,0,-1) | (0,0,1,1) |
| 4 | (0,0,0,1) | (-1,0,1,0) | (1,1,0,0) |
| 5 | (1,1,0,0) | (0,0,0,1) | (-1,0,1,0) |
| 6 | (-1,0,1,0) | (1,1,0,0) | (0,0,0,1) |
| 7 | (0,1,0,-1) | (0,0,1,1) | (1,0,0,0) |

The independent finite replay [verify.py](verify.py) needs
only Python 3 and exact integers. It checks all 64 coefficients
of the seed tensor, 987 base minors, 48,387 normalized vertex
pairs, and unit dyad and second-compound minors in each
factor pair. For the normalized vertex test, on each coordinate
put $u=12\min(X_i,Y_i)$ and $v=12\max(X_i,Y_i)$. With
$a=1403$, $b=1000$ and $L=2^{30}$, it finds the least
integer $P_v$ such that $P_v^b12^a\ge L^b v^a$.
For $v>0$ the numerator
$P_v[2bv-a(v-u)](12/v)$ on denominator $24bL$ bounds the
majorant from above. The replay verifies strict total slack
except when the two supports are the same singleton or both
full, where exact equality follows from $1^g=1$ or
$7(1/4)^g=1$. The reference output is
[certificate.json](certificate.json).
