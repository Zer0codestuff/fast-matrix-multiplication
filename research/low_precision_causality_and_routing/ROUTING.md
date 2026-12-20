# How many programs does accurate matrix multiplication need?

Research draft. The cost measures below are scalar products and bits of
program selection. The selection can be arbitrarily expensive. No running
time bound, hardware lower bound or claim of priority follows.

Consider positive $m\times k$ and $k\times n$ matrices and set $d=mn$.
Every scalar output must have relative error at most a fixed $\delta<1$.
The bound must be uniform over inputs. The arguments below also work with
any fixed two-sided multiplicative guarantee $0<c\le\widehat C_{ij}/C_{ij}
\le C'<\infty$.

* A single straight-line program with separately rounded operations needs
  at least $mkn$ nonscalar multiplications. Even positive rank-one inputs
  suffice to force this. No exact-arithmetic correctness is assumed.
* With a free choice among programs using $N^2$ products each, the number
  of selection bits for square positive inputs is $\Theta(N^2)$ at
  relative error $1/2$. The upper construction has prefix-invariant
  outputs. The lower bound needs no prefix assumption.
* At half the classical product count a menu still needs
  $\Omega(N^{3/2})$ bits. This is a lower bound, not a matching rate.
* Fused multiply-add can transmit a decision through a rounding midpoint.
  Counting each FMA as one operation, a single program needs at least
  $(3-o(1))N^2$ products including FMAs. This last bound is weaker than
  cubic. It does not give a quadratic algorithm.

The difference from [the earlier grid argument](CAUSAL.md) is the input
range. Here exponents are unbounded and the significand is fixed.
Arbitrary shared subexpressions, cancellation, nonlinear decoding and
intermediate products that mix both matrices are allowed.

## 1. Model and a fixed order of the input scales

A program is a finite directed acyclic graph on floating-point inputs
and fixed floating-point constants. It uses binary $+,-,\times$, each
rounded separately to nearest, ties to even, with a common finite
significand width $p\ge 2$, including the leading bit. Exponents are
unbounded. Zero has no sign. Multiplication by a prescribed constant
is free. Count the other multiplication slots. The program may depend
on the dimensions and $p$, not on the input. No division, casts to a
narrower width, comparisons, input-dependent shifts or indexing within
a program. Section 6 treats fused operations separately.

A menu contains $C$ fixed programs. The selector sees the entire input
and returns one index. Only the selected program's numerical outputs
are returned. Its inputs are the original matrices. The selector cannot
pass scalars or permute the inputs for free. A binary decision tree of
depth $b$ with at most $R$ products per path is a special case with
$C\le 2^b$, after unrolling each path and charging its arithmetic.

Write $t=2^{-D}$ for integer $D$ tending to infinity. A test specifies
an integer exponent $e_x$ for each input coordinate $x$, with value
$t^{e_x}$. Use finitely many tests. On all of them require

1. $Q\le e_x<3Q/2$ with the same positive $Q$;
2. all coordinates have distinct exponents, in the same order on every test;
3. each sum of an A exponent and a B exponent identifies that pair
   uniquely, and cannot be a sum of two A or two B exponents.

**Fixed pair lemma.** Each multiplication slot can be assigned at most
one input pair across all the tests. If an output has the scale of a
specific A times B pair, some slot has that pair. This applies
simultaneously for all sufficiently large $D$.

To prove it, call $q$ the tag of a wire equal to $c t^q$, where $c$ is
a fixed nonzero dyadic float on this test. A zero wire has tag infinity.
Every wire eventually has this form. Multiplication adds finite tags.
At addition or subtraction of equal tags, round the signed coefficient
sum. It can vanish exactly. For unequal tags the larger magnitude wins
unchanged, with the appropriate sign. The dominant operand is already
representable and has a neighborhood rounding back to it. These rules
follow from equivariance under powers of two. A single threshold works
for the finite set of gates, tests and programs.

Every finite tag is a sum of input exponents, with repetition allowed.
The empty sum is zero. Classify a wire as a nonzero constant, a single
input label with nonzero coefficient, or deep, meaning zero or tag at
least $2Q$. Its class and, for a non-deep wire, its label and
coefficient are fixed across tests. Induct through the graph. Two
different single labels have a fixed order. Equal labels have fixed
coefficients, including when they cancel. Deep wires cannot affect a
non-deep addend or become non-deep through multiplication. Zero is
included in the deep class for exactly this reason.

A target tag is in $[2Q,3Q)$. At its first appearance it cannot come
from addition, subtraction or constant scaling. A product of three
or more inputs has tag at least $3Q$. The first appearance must
therefore multiply two single labels. Both labels are fixed by the
preceding induction, and condition 3 identifies them. This argument
does not assume that computed wires are polynomials in the inputs.

If the positive dot product has a unique leading term $t^q$, its ratio
to $t^q$ tends to 1. Any output of a different tag, including zero,
fails the stipulated guarantee for all sufficiently large $D$. This
is why a wrong exponent suffices even with a weak error tolerance.

## 2. Realizing all strict minimum patterns in the same order

Let $\mathcal W_{m,k,n}$ consist of the tables

$$
w_{ij}=\operatorname*{argmin}_{0\le l<k}(a_{il}+b_{lj})
$$

with a unique minimizer at every cell, for arbitrary real arrays $a,b$.
Use zero-based indices. Choose one witness for each table. Strict
inequalities permit rational approximation and then integer scaling.
Take a common integer $H$ bounding the absolute values of all witnesses.

Here is an explicit construction for the fixed pair lemma. Set
$K=kn$, $M=2mkK$, $L=2H+2$. First replace the witnesses by

$$
u_{il}=a_{il}+L(ik+l),\qquad
v_{lj}=b_{lj}+L(mk+jk+k-1-l).
$$

All input offsets are distinct, and $u_{il}+v_{lj}$ differs
from $a_{il}+b_{lj}$ by a number independent of $l$.

Use exponents

$$
e^A_{il}=Q+M(u_{il}+H)+2(ik+l)K,\qquad
e^B_{lj}=Q+M(v_{lj}+H)+2(ln+j)+1.
$$

Take $Q$ even and greater than twice every non-offset part $e-Q$.
The residues of mixed sums modulo $M$ give an odd, carry-free index
of the pair. Same-side sums are even. All strict minima survive since
the perturbation of a mixed sum is in $[1,M-1]$. All exponents within
one input array have a fixed order across witnesses. This proves all
three conditions.

The construction preserves additive separability of either witness
array. In particular take $a_{il}=0$ and $b_{lj}=[l\ne h]$ for each
of the $k$ tests $h$. Both resulting positive matrices have rank one,
and **the same A is used on every test**. Across all tests the $mkn$
required pairs are distinct. A fixed program with $R$ slots thus fails
at least $mkn-R$ scalar tests for large $D$. For any prescribed
$\delta<1$ these failures exceed $\delta$ in relative error. This also
shows that a randomized choice independent of the input, with a finite
menu and at most $R$ products per program, has a test and cell with
success probability at most $R/(mkn)$.

## 3. The exact covering problem for separated tests

For each cell $(i,j)$ give a program a list $S_{ij}$ of inner indices.
Its cost is $\sum_{ij}|S_{ij}|$. It covers a table $w$ if
$w_{ij}\in S_{ij}$ for all cells. Write $\mathcal L(R)$ for the least
number of lists of cost at most $R$ needed to cover $\mathcal W$.

**Theorem.** On the separated tests of Section 2, for any fixed
$0<\delta<1$ and all sufficiently large $D$, the asymptotic menu
complexity is exactly $\mathcal L(R)$. The lower bound holds for all
positive inputs. Programs are fixed before $D$ grows.

For necessity include in the lists all matching pairs available by
the fixed pair lemma. Each slot adds at most one entry in the entire
collection. For sufficiency, form the listed products and sum them
at each cell. On the tests the products are powers of two. Every sum
eventually keeps only its largest summand, so the relative error tends
to zero if the winner is listed. This proves equality for this test
domain, not for all positive inputs.

At $R=d$, each useful program must use exactly one index in each cell.
The minimum is therefore $|\mathcal W|$. More generally

$$
C\ge |\mathcal W|(d/R)^d,\qquad R\ge d,
$$

since a list collection covers at most $\prod_{ij}|S_{ij}|\le(R/d)^d$
tables. For $R<d$ no finite menu suffices.

The following bounds give the leading order of the logarithm:

$$
\max\left\{\binom{m+k-1}{m}^{n},\binom{n+k-1}{n}^{m}\right\}
\le |\mathcal W|
\le \binom{m+k-1}{m}^{n}\binom{n+k-1}{n}^{m}.
$$

For the lower bound choose any weakly increasing sequence of labels
down each column, independently. Put $a_{il}=2i(k-1-l)$, $b_{0j}=0$,
and $b_{l+1,j}-b_{lj}=2\#\{i:w_{ij}\le l\}-1$. In row $i$ the
successive score differences are negative until the prescribed label
and positive afterwards. Transposition gives the second bound.

For the upper bound record the label counts in each row and in each
column. Two different tables with the same counts would have the same
total score on the witnesses of the first, contradicting its strict
pointwise optimality. Count weak compositions on the two sides. In
particular, for square sizes,

$$
2N^2-O(N\log N)\le\log_2|\mathcal W|\le 4N^2 .
$$

With $R=r mn$, restrict to the $s$ rows whose lists have smallest
total sizes. Their total is at most $rsn$. Every increasing table
on these rows extends to a full increasing table. Hence

$$
\log_2 C\ge n\max_{1\le s\le m}
\left(\log_2\binom{s+k-1}{s}-s\log_2 r\right).
$$

For square sizes and $1\le r\le N/2$ take $s=\lfloor N/(2r)\rfloor$.
The binomial is at least $(N/s)^s$, giving $\Omega(N^2/r)$ bits.
Section 5 improves the estimate when $r$ is large.

## 4. An upper bound for arbitrary positive matrices

This construction returns a deterministic power of two for every
positive dot product $S$. Use $T(S)=2^{\lfloor\log_2(4S/3)\rfloor}$,
so $2/3<T(S)/S\le 4/3$. The relative error is at most $1/3$.
It is prefix invariant since each exact $S$ depends only on its own
row and column. The selector may need the exact dot products to choose
the program. This is an existence proof about information, not a fast
way to obtain those dot products.

Draw independent $Z_l$ with $\Pr(Z_l\le z)=\exp(-1/z)$ for $z>0$.
Use the same $k$ samples for all cells. For one cell let
$x_l=A_{il}B_{lj}$ and $S=\sum_l x_l$. By multiplication of the CDFs,
$Y=\max_l Z_l x_l/S$ has the same law as $Z_0$. This is the usual
[max-stable sketch](https://arxiv.org/abs/1005.4344). Take
$q_l=\lfloor\log_2 Z_l\rfloor$ and $M_{ij}=\max_l 2^{q_l}x_l$.
Then $YS/2\le M_{ij}\le YS$. Choose the smallest maximizing label.
The resulting table belongs to $\mathcal W$ by taking negative logs
and breaking ties by a sufficiently small common label penalty.

The program computes just the selected product at each cell, rounded
to $p$ bits and shifted by $q_l$. Call the result $x$. For any positive
floating-point $x$ compute

$$
U(x)=\operatorname{RN}_p\left(
 \operatorname{RN}_p(2^{p-1}x+x)-2^{p-1}x\right).
$$

If $2^e\le x<2^{e+1}$ the spacing above $2^{p-1}x$ is $2^e$ up
to the next binade. The increment rounds to one or two spacings,
including at that boundary. When the base is one spacing below the
boundary the exact sum is less than one old spacing past it, so still
rounds to the boundary. The subtraction is exact. Thus $U(x)$ is a
power of two between $x/2$ and $2x$. It requires only fixed shifts
and two rounded additions or subtractions.

The selector specifies one more integer $h_{ij}$ per cell with
$2^{h_{ij}} U(x)=T(S)$. For $p\ge 2$, $3M_{ij}/4\le x\le5M_{ij}/4$,
so $|h_{ij}|\le 4+|\log_2 Y|$. Also $|q_l|\le 1+|\log_2 Z_l|$.
For $u\ge0$ both tails of $\log_2 Z_l$ are bounded by $2^{-u}$,
so $\mathbb E|\log_2 Z_l|\le 2/\ln 2<3$. By linearity of expectation
some choice satisfies

$$
\sum_l |q_l|+\sum_{ij}|h_{ij}|\le 4k+7mn .
$$

One sign bit and unary magnitude with a terminator per integer cost
at most $6k+9mn$ bits in total. Together with a table index this gives
a fixed finite menu with $mn$ products and at most
$\lceil\log_2|\mathcal W|\rceil+6k+9mn$ selection bits. All shifts
are fixed in each program. The bound holds uniformly in $p$.
For any smaller fixed tolerance, one may replace $T$ by rounding the
exact sum to $s\le p$ bits, record its normalized significand in
$s-1$ extra bits per cell and multiply the extracted power by that
fixed significand exactly. The same estimate on $h$ holds for the
leading power, with one extra bit of slack per cell if necessary.
In particular $s=p$ yields correctly rounded exact dot products for
fixed $p$ and still costs $O(N^2)$ selection bits for square inputs.

## 5. A constant fraction of classical work

Take $m=k=n=N$, $s=\lceil\sqrt N\rceil$ and $g=\lceil N/s\rceil$.
Pad the rows and columns to $g$ groups of size $s$, retaining the
original $N\times N$ output cells. For every label $l$, independently
choose one row in every row group and one column in every column
group, uniformly, including padding. Give chosen rows score $a_{il}=0$
and others score 2. Likewise give chosen columns $b_{lj}=0$ and
others 2. Break all ties by a common label penalty in $[0,1)$.
This gives a distribution of strict minimum tables.

At any real cell, label $l$ is double chosen with probability $1/s^2$,
independently over labels. If exactly one label is double chosen,
it must win. For fixed lists of total size at most $\alpha N^3$,
let $X$ count such cells where the unique double choice is absent
from the list. Then

$$
\mathbb EX\ge(1-\alpha)N^2\beta,\qquad
\beta=(N/s^2)(1-1/s^2)^{N-1}.
$$

Changing one of the $2Ng$ independent choices changes $X$ by at most
$2g$, since only the old and new positions paired with the opposite
choices of that same label can change. The bounded differences
inequality gives

$$
\Pr(\text{covered})\le\Pr(X=0)
\le\exp\left(-\frac{(1-\alpha)^2\beta^2 N^3}{4g^3}\right).
$$

The union bound forces $\log_2 C\ge
(1-\alpha)^2\beta^2 N^3/(4g^3\ln 2)$. Here $\beta\to e^{-1}$ and
$g\sim\sqrt N$. With fixed $\alpha<1$ this gives the claimed
$\Omega(N^{3/2})$. The argument still works if the selector may miss
up to $\eta N^2$ cells, replacing $(1-\alpha)\beta$ by
$(1-\alpha)\beta-\eta$ when that is positive. The conclusion concerns
the worst case, not the distribution of real neural network activations.

## 6. Fused multiply-add and narrowing

Count each $\operatorname{RN}_p(xy+z)$ as one slot, even when a
multiplicand is constant. Ordinary fixed scalings stay free. FMA
can change the low classes in Section 1: the exact product may be a
midpoint and a tiny signed addend can decide the rounding direction.

For a fixed program split the tests as needed in topological order
to keep the non-deep labels and coefficients fixed within each group.
An FMA of two single labels has a deep product. Its low class is
determined by $z$, without splitting. Call this a pair slot. Otherwise
the only ambiguity for the low class occurs when the exact product
is non-deep and the addend is deep. If the product is at a midpoint,
there are at most two possible rounded neighbors, including a possible
zero addend selecting the ties-to-even neighbor. If both terms are
non-deep their relative order and coefficients are fixed. If the
addend dominates, it is already representable. These cases exhaust
the possibilities. Thus each split is binary and spends a non-pair slot.

On a leaf with $u$ pair slots, the first creation of a target still
requires the product of its two single labels. In a fused sum the
result tag is that of one of the summands or the result is zero.
A nonzero output at the target cannot first appear through the
addend, which is an earlier wire. The leaf therefore covers at most
$\prod_{ij}|S_{ij}|\le 2^{u-d}$ tables if useful, by $z\le 2^{z-1}$
for positive integer list sizes $z$. Its binary depth $b$ satisfies
$b+u\le R$. Summing the bound $2^{R-d-b}$ over leaves and using
$\sum 2^{-b}\le1$ gives

$$
\boxed{\log_2 C+R-d\ \ge\ \log_2|\mathcal W|.}
$$

For a single square program this is $R\ge 3N^2-O(N\log N)$.
One cannot simply assert the cubic bound for FMA by treating it as
two separately rounded operations. A mixed-width binary addition
that can narrow its dominant operand has the same two-way ambiguity.
Allowing at most $J$ such additions per path adds $J$ to the left
side of the box. Separate casts and multiplies of known non-deep
values introduce no choice. With only non-narrowing additions and
no FMA the original fixed pair lemma holds at mixed fixed widths.

## 7. Scope and checks

The comparison with [Miller](https://doi.org/10.1137/0204009) is about
the error model. There is no independent perturbation of a product here.
The input scales force the actual round-to-nearest computation.
[Kerr's tropical lower bound, as presented by Jukna](https://web.vu.lt/mif/s.jukna/tropical/kerr.pdf)
concerns min and plus circuits. Here signed cancellation is allowed, and
the order construction freezes only the first layer of scales.
[Demmel et al.](https://arxiv.org/abs/math/0508350) discuss accurate
polynomial evaluation in rounded arithmetic. The guarantees, arithmetic
and cost model must be compared before inferring overlap. This is a
targeted literature check, not a novelty assessment.

Run `python3 -B routing.py` in this directory. The checker uses integer
witnesses for strict comparisons, verifies the separated construction
and tests the power extraction and selector. Finite tests do not prove
the asymptotic theorems. In particular no test establishes a lower bound
for BF16 or FP16 with bounded exponents, or for an M4 kernel.
