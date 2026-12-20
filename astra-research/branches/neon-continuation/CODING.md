# Removing the loss of two symbols by coding the active indices

The exact [signed aggregation](AGGREGATION.md) uses two special
directions in each alphabet to cancel unwanted products. We now allow
**all** the letters, subject to a frequency cutoff on long words.
A binary linear map on the task labels ensures that an unwanted product
has too many defective coordinates to survive the cutoff.

## Result

For $0<\delta\le0.26$ there are exact formulas of growing side $m$
and length $m^{3-\delta+o(1)}$ in which **every** term has three
matrix legs of rank at most $m^{\delta+o(1)}$ and operator norm at
most $m^{o(1)}$. If desired each operator norm can be made at most one
by splitting terms with only a subpower factor in the length. The
construction works on a slightly larger open interval at the upper end.
This result is about term norms. Its consequences for actual derivative
bounds are given in [the norm tradeoff](TRADEOFF.md).

## 1. Keeping well-separated labels

Set $d=512$ and $\rho=1/500$. Use $3\ell$ coordinates and only the
three types 011, 101, 110, each occurring $\ell$ times in every
selected edge. The [progression argument](AGGREGATION.md#2-selecting-independent-contractions)
applies with $y=0$. It gives an induced matching of size

$$
\exp((\log(27/4)-o(1))\ell).
$$

For a binary vertex word take its **mask**, the indicator of its zero
positions. The three masks of an edge sum over the integers to the
all-ones word. Over the binary field choose a linear map $L$ on the
$3\ell$ positions, with no nonzero vector of Hamming weight
$\le12\rho\ell$ in its kernel. It suffices to use $s$ rows where

$$
s\log 2\le 3\ell\,H_2(4\rho)+o(\ell),\qquad
H_2(x)=-x\log x-(1-x)\log(1-x).
$$

Indeed choose $s$ with $2^s$ just larger than the number of such
nonzero vectors. Each hits zero with probability $2^{-s}$ under a
uniform binary matrix. A union bound and the binomial estimate prove
the assertion. Keep a largest class of edges with the same pair of
images of their first two masks. Their third image is fixed as well.
At least

$$
\exp\big((\log(27/4)-6H_2(4\rho)-o(1))\ell\big) \tag{1}
$$

edges remain. By the [exact parameter check](coding.py) the rate in
parentheses before the vanishing term is greater than $0.261\log d$.

Within any part distinct retained words have distance $>12\rho\ell$.
For any mixed triple of retained vertices with masks $x,y,z$, the
binary residual $x+y+z+\mathbf1$ is in the kernel of $L$. If some
coordinate has three zero symbols, keep that case separate. Otherwise
each coordinate has zero, one or two zero symbols. There are exactly
as many with zero as with two since the masks have total weight
$3\ell$. For a triple of vertices that is not an edge, the residual
is nonzero under this assumption, and its weight is twice the number
of coordinates with two zero symbols. There are thus **more than
$6\rho\ell$ coordinates with precisely one active symbol**. This
conclusion holds for every unintended triple without a 000 coordinate
because the matching is induced.

## 2. Enlarging the data alphabet

Take the $d$ real characters of the nine-dimensional binary vector
space, as columns of the normalized Walsh matrix $E$. Use a fixed
nonconstant character $w$ with values $\pm1$ as weight, and put
$J=\operatorname{diag}(w)$. The two special letters are the column
labels of the constant character and of $w$.

A task has three matrix indices, each using the $\ell$ positions
shared by its two incident legs. For each index use only strings of
length $\ell$ in which **each** special letter occurs at most
$\rho\ell$ times. The number of strings is

$$
s_\ell=d^\ell(1-o(1)).
$$

Indeed under uniform independent letters each special frequency tends
in probability to $1/d<\rho$. The slack is small, so this is strictly
an asymptotic statement.

Use the constant vector $\mathbf1$ for each zero symbol. In each
active pair one leg uses $E$, the other $JE$, always according to
the roles of the two legs. The trilinear sum at that coordinate
has weight $w$. For a selected edge the weighted sum on a pair is
exactly the identity, even with both special letters present. Hence
summing over the evaluation coordinates gives the trace of the
three matrices of side $s_\ell$.

Consider a mixed triple, expanded on individual data strings. A
coordinate 000 kills it because $w$ sums to zero. At a coordinate
with a single active symbol, the weighted sum vanishes unless that
symbol uses **one specified** special letter. For $E$ that letter
is the label of $w$, for $JE$ it is the constant label. For a given
leg and one of its two matrix indices this choice is fixed on the
whole string. Thus at most $6\rho\ell$ singleton positions could
survive, by counting two strings per leg. Section 1 excludes the
unintended triples.

We also need the orthogonality of the maps from distinct tasks in
the same leg. At every differing mask position a nonzero inner
product requires the active column to be constant. That again
requires a specified special letter per string. The two legs in
this comparison have four strings in total, so at most $4\rho\ell$
differing positions are possible, contrary to the distance bound.
Within a task the columns remain orthogonal and have equal norms,
since we kept a subset of columns of a tensor product of orthogonal
matrices, inserting constant vectors on omitted coordinates.

There are $d^{3\ell}$ evaluation points. At each one, the leg of
a task is an outer product of two vectors with entries of magnitude
$d^{-\ell/2}$. Its Frobenius and operator norms are both
$\gamma=s_\ell/d^\ell$. Thus formula (3) of
[the promotion argument](AGGREGATION.md#3-one-exact-signed-embedding)
holds with $D'=d^{3\ell}$ and $s=s_\ell$. The argument needs neither
a tensor product basis on the restricted index set nor orthogonality
at every individual coordinate.

## 3. Iterating

Apply [the promotion and concentration proof](AGGREGATION.md#4-promoting-a-square-formula)
verbatim with these tasks. For successive lengths choose the ratio
$\ell_{j-1}/\ell_j\to\delta/3$. The number of tasks needed at step
$j>1$ is $d^{3\ell_{j-1}}$, within (1). The logarithms of the side,
number of products and rank parameter after step $j$ are

$$
\sum_{i\le j}\log s_{\ell_i},\qquad 3\ell_j\log d,\qquad
3\log d\sum_{i<j}\ell_i .
$$

At every fixed step for sufficiently large lengths the rank parameter
is at most the side, since $\delta<1$. After taking the large length
limit at fixed step count and then letting the number of steps grow,
the length exponent tends to $3-\delta$ and the rank exponent tends
to $\delta$. The common scale is $\prod_i(s_{\ell_i}/d^{\ell_i})$,
whose logarithm divided by the log side tends to zero. The same
holds for the logarithmic losses from matrix Bernstein. This proves
the result by a diagonal choice of lengths. Splitting each term into
$\lceil\max(1,\|U\|,\|V\|,\|W\|)^3\rceil$ equal copies and dividing
each leg by the cube root of the multiplicity enforces the literal
norm bound.

The [finite checks](coding.py) include a two-task instance with a
nonzero allowance for the special letters. They verify the support,
orthogonality and cancellation counts symbolically. The large-size
conclusion uses (1) and concentration, beyond that finite check.
