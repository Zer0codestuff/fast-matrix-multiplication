# Product count versus selection bits

This note continues [ROUTING.md](ROUTING.md). It treats the entire
interval between one product per cell and half the classical count.
The main step is a covering bound for strict min-plus witness tables.
The numerical construction needs a selector that can inspect the whole
input. In particular, its decisions can be much more expensive to find
than the multiplications it saves.

Use the separately rounded model of Section 1 of that note with square
size $N$, common significand width $p\ge8$, unbounded exponents and
positive inputs. Fixed scalar multiplications are free. Write $B(N,r)$
for the least number of bits to select a program using at most $rN^2$
nonscalar products, with relative error at most $1/2$ in every cell.
All logarithms are base two except $\ln$.

**Theorem.** For integer $1\le r\le N/2$, with absolute constants,

$$
 c\,\frac{N^2}{\sqrt r}
 \ \le\ B(N,r)\ \le\
 C\,\frac{N^2}{\sqrt r}\log^{7/2}(2N).
 \tag{1}
$$

The upper bound for the separated tests alone needs only
$O((N^2/\sqrt r)\log^2(2N))$ bits. The lower bound holds for any
fixed relative error tolerance strictly below 1. In particular, at
half the classical count the exponent of the bit cost is $3/2$.
At $r=1$ the simpler upper bound in ROUTING.md removes all logarithms.
The upper bound here need not preserve the prefix of earlier outputs.

## 1. Lower bound by diagonal bands

By the fixed pair lemma it suffices to give a distribution of strict
minimum tables that any one collection of lists $S_{ij}$ of total
size at most $rN^2$ covers with probability at most
$\exp(-\Omega(N^2/\sqrt r))$. This distribution need not resemble
neural network inputs.

Take

$$
 G=\lfloor N/(2r)\rfloor,\quad b=\lfloor N/G\rfloor,\quad
 L=\lceil(2N-1)/G\rceil,\quad h=\lceil\sqrt b\rceil,\quad
 P=\lceil N/h\rceil .
$$

Use $G$ disjoint groups of $b$ labels. Any unused labels get a fixed
score above all other scores. Cell $(i,j)$ belongs to the band
$a=\lfloor(i+j)/L\rfloor$, starting with band zero. Only labels in
group $a$ may win there. This is feasible with additive scores:
for $u=i+j$ give group $a$ the score

$$
 (2u-((2a+1)L-1))^2-4u^2 .
$$

It is affine in $u$. The nearest center is the prescribed band and
the gap to another group is at least $4L$. Thus a perturbation in
$[0,3)$ preserves the band.

Pad the rows and columns into $P$ blocks of $h$ positions. Independently
for every label and every block, choose one position uniformly, once
for rows and separately for columns. Give a label a penalty of 1 for
a row not chosen and 1 for a column not chosen. Add a fixed distinct
fraction in $[0,1)$ for each label to eliminate ties. The resulting
score is still a sum of a row-label and a label-column term.

Let $X$ count cells with exactly one label in their band chosen on
both sides, where that label is absent from the cell list. It must
win. The probability of exactly one is
$\beta=(b/h^2)(1-1/h^2)^{b-1}$, with a uniform label conditional
on this event. Hence

$$
 \mathbb EX\ge\beta(N^2-rN^2/b)\ge \beta N^2/2.
$$

Here $2r\le b\le 4r$ and $\beta\ge 1/(4e)$ since $b\le h^2\le4b$
and $(1-1/h^2)^{h^2-1}\ge e^{-1}$. One random row choice, old or
new, can affect only columns in its label's band, an interval of
length at most $L$. At most $v=\lceil L/h\rceil+1$ chosen columns
of that label are in it. The same bound applies to column choices.
There are $2GbP$ independent variables with difference bounds $2v$.
Thus the bounded differences inequality gives

$$
 \Pr(\text{covered})\le\Pr(X=0)
 \le\exp\left(-\frac{(\beta N^2/2)^2}{4GbPv^2}\right).
$$

Since $Gb\le N$, $P=O(N/\sqrt r)$, $L=O(r)$ and $v=O(\sqrt r)$,
the denominator is $O(N^2\sqrt r)$. Take a union bound over programs.
This proves the lower half of (1). It tolerates up to $\eta N^2$
failures per input for fixed $\eta<1/(8e)$ by replacing $\beta/2$
with $\beta/2-\eta$ in the concentration estimate.

## 2. Lists for minimum tables

Let $\mathcal W$ be the strict minimum tables of ROUTING.md and
$d=N^2$. A partial table is a restriction to a subset $E$ of cells.
A box specifies at most $r$ allowed labels per cell. For any set
$F$ of partial tables on the same $E$, write $K(F)$ for the least
number of boxes covering $F$, with $K(\varnothing)=0$. Put

$$
 K_t=\max_{|E|\le t} K(\mathcal W|_E),\qquad K_0=1.
$$

The goal is to bound $\log K_d$. Two observations drive the proof.

**Counting on fixed cells.** On a prescribed set of $D$ cells, the
number of realizable restrictions is at most
$\binom{d+D-1}{D}^2$. Record the counts for each row-label pair
and each label-column pair on these cells. Equal counts would give
equal total cost on the witnesses of the first restriction. Strict
optimality on every prescribed cell excludes a distinct restriction
with this cost. Count the two weak compositions of $D$ into $d$ bins.

**Branching at many cells.** Suppose $|E|\le t$, $F\subseteq
\mathcal W|_E$, and $K=K(F)>2K_{\lfloor t/2\rfloor}$. Call a
label $l$ heavy at cell $x$ if the subclass specifying $l$ there
has cover number at least $K/(2tN)$. More than $t/2$ cells have
at least $r+1$ heavy labels.

Indeed, the union of all non-heavy subclasses costs at most $K/2$
boxes by subadditivity. On the remaining tables, all cells with at
most $r$ heavy labels can be covered by those fixed lists in every
box. If the other cells numbered at most $\lfloor t/2\rfloor$ they
would require at most $K_{\lfloor t/2\rfloor}$ additional boxes,
a contradiction. This proof also applies after conditioning on any
number of previous labels.

Start with a maximizing family at size at most $t$ and grow a tree.
At each node branch over **all** these cells and $r+1$ heavy labels
per such cell. Continue on the corresponding subclasses, retaining
the original domain $E$. A fixed cell cannot be used twice on a path.
At every level $j$ the cover number at a node is at least
$K_t/(2tN)^j$. Thus the tree has all paths through depth

$$
 D=\max\left(0,\left\lceil
 \frac{\log K_t-\log K_{\lfloor t/2\rfloor}-1}{\log(2tN)}
 \right\rceil\right).
$$

The strict threshold for branching holds for every integer $j<D$.
If $D>0$, counting ordered paths and then forgetting their order gives

$$
 \left(\frac{t(r+1)}{2}\right)^D
 \le D!\binom tD \binom{d+D-1}{D}^2
 \le t^D(2ed/D)^{2D}.
$$

The first factor on the right allows every order of the prescribed
cells. An ordered labeled sequence identifies at most one path, even
though different subtrees can overlap as sets of full tables. It is
essential to branch over many different cells. Using a single query
per node would lose the cancelling factor $t^D$.

Consequently $D\le 2\sqrt 2\,ed/\sqrt{r+1}$. Substituting in the
definition and summing over $t=d,\lfloor d/2\rfloor,\ldots,1$ gives

$$
 \log K_d=O\left(\frac{N^2}{\sqrt r}\log^2(2N)\right). \tag{2}
$$

The argument proves existence of a finite menu. It does not require
that finding a smallest box cover be efficient. Section 3 of ROUTING.md
converts (2) to an upper bound on the separated tests.

## 3. Two rounded operations for extracting powers

For the extension to all positive inputs use a **subtraction** version
of power extraction. Set $V(0)=0$. For a positive float $x$ define

$$
 V(x)=\operatorname{RN}_p(B-\operatorname{RN}_p(B-x)),\qquad
 B=2^{p-1}x .
$$

It returns the nearest power of two in absolute distance, breaking a
midpoint upwards. To verify it, put $u=2^{\lfloor\log_2 x\rfloor}$.
The spacing in the binade containing $B$ is $u$. For $x=u$ the
subtraction is exact. At one spacing above the binade boundary, $B-x$
is $2^{1-p}u$ below that boundary, so rounds to the boundary for
$p\ge 4$. Otherwise the operation subtracts one or two spacings,
with a tie at $x=3u/2$ subtracting two since $B/u$ is then even.
The outer subtraction is exact. In particular $2x/3\le V(x)\le4x/3$.
The addition version in ROUTING.md gives a power but need not be
nearest at the top of a binade.

For positive powers of two $x,y$, put

$$
 H(x,y)=V(\operatorname{RN}_p(\operatorname{RN}_p(x+2^p y)-2^p y)).
$$

If $x\le y$ the inner sum rounds back to $2^p y$ even at equality.
If $x>y$ and the exponents of $x,2^p y$ differ by less than $p$,
the sum is exact. Otherwise $x$ is the larger power and the inner
sum rounds to $x$. The subtraction returns $x$ or the predecessor
of $x$ at the borderline, and $V$ restores $x$. Hence $H$ returns
$x$ precisely for $x>y$, zero otherwise. The maximum is
$H(x,y)+H(y,x/2)$, the minimum is
$(x-H(x,y))+(y-H(y,x/2))$. All four subtractions or additions in
these returned expressions are exact. A fixed comparison network
on powers now costs no nonscalar products. It can still cost many
addition and scaling instructions.

## 4. Turning lists into a uniform relative approximation

The challenge is a dot product with many similar terms. Its largest
term can be only $1/N$ of the sum. We use the max-stable identity
in ROUTING.md separately on $T=O(\log(2N))$ independent trials.

For each trial $a$, draw $N$ independent positive weights $Z_{al}$
with distribution $F(z)=\exp(-1/z)$. Share them across cells.
For a cell with terms $x_l$ and sum $S$, the random variable
$Y_a=\max_l Z_{al}x_l/S$ has distribution $F$. Let $j=\lceil T/e\rceil$
and

$$
 \gamma=\min\{e^{-1}-F(0.92), F(1.08)-e^{-1}\}>0,\qquad
 T=\left\lceil\frac{\ln(16N^2)}{2\gamma^2}\right\rceil .
$$

By the bounded differences inequality for independent Bernoulli
trials, the $j$-th smallest $Y_a$ lies in $[0.92,1.08]$ except with
probability at most $2\exp(-2T\gamma^2)$. For the upper tail there
are at most $j-1<T/e$ samples below the upper threshold. For the
lower tail there are at least $j\ge T/e$ below the lower threshold.
Take a union bound over all cells. With $L=\lceil\log(16NT)\rceil$,
the chance of any weight outside $[2^{-L},2^L]$ is at most $1/8$
by the two tail bounds in ROUTING.md. Thus a common choice exists
with both properties. The maximizing labels are unique almost surely.

For $r\ge T$, use (2) once per trial with list size
$a_0=\lfloor r/T\rfloor$. The labels of the **unrounded** maxima
form a strict minimum table by taking negative logarithms. Pick a
box covering that table. Store the trial weights rounded to eight
significand bits. At each cell form just the listed products, round
each and multiply by the corresponding stored weight with rounding.
Apply $V$ to each and take the maximum of the resulting powers. Empty
lists are not needed. The unrounded winning label is present, and
no unrounded listed value exceeds its score. Hence the power returned
for this trial lies between

$$
 \tfrac23(1-2^{-8})^3 S Y_a
 \quad\text{and}\quad
 \tfrac43(1+2^{-8})^3 S Y_a .
$$

These three relative rounding factors account for the stored weight,
the input product and the scalar product by the weight. No assumption
about which label wins after rounding is needed. Return the $j$-th
smallest trial power. Order statistics preserve these componentwise
bounds. The two resulting factors are greater than $0.60$ and less
than $1.46$, respectively. This proves the claimed error tolerance.

There are at most $Ta_0N^2\le rN^2$ nonscalar products. The weight
descriptions cost $O(NT\log(2L))$ bits. The $T$ box indices cost
$O(TN^2\log^2(2N)/\sqrt{a_0})$, which proves (1). For $r<T$ use
the $O(N^2)$-bit construction of ROUTING.md. The constants from this
proof are large. In particular, the upper bound should not be used
as an estimate for a specific accelerator or model size.

## Checks and references

Run `python3 -B routing.py` and `python3 -B tradeoff.py` in this
directory. The latter checks the band construction, small box covers,
the branching inequality, binade boundaries, the sorting gates and
the weighted-list estimator. The estimator check uses smaller trial
counts and reports only instances where the prescribed order statistic
is in range. Its role is to test the arithmetic implication.

The distribution identity is the index-one case of
[Stoev and Taqqu's max-stable sketches](https://arxiv.org/abs/1005.4344).
The concentration step uses the standard
[bounded differences inequality](https://doi.org/10.1017/CBO9781107359949.008).
The proof of (2) uses only subadditivity and counting. A comparison
with prior work on multiclass list prediction and witness tables is
still needed before assessing novelty.
