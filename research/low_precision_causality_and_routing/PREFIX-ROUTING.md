# A prefix-invariant menu at working precision

This strengthens the upper bound in [TRADEOFF.md](TRADEOFF.md).
The lower bound there already holds without a prefix requirement.

Fix $p\ge8$, $u=2^{-p}$ and $1\le r\le N/2$. In the separately
rounded, unbounded-exponent model of [ROUTING.md](ROUTING.md), there
is a finite menu for positive square matrices with

* at most $rN^2$ nonscalar products per selected program,
* bit-identical earlier rows when only later rows of A are changed,
* componentwise relative error at most $(1+u)^4-1<4.025u$,
* $O_p((N^2/\sqrt r)\log^{7/2}(2N))$ bits to select the program.

The subscript matters. The proof uses $O(4^p\log N)$ trials. The
selector may use the exact outputs to decide which program to run.
This is a counting theorem, not a practical approximation algorithm.
Prefix invariance is a property of the returned numbers. It does not
require the choice of the entire program to be made online.

## 1. An exact comparator with no variable products

All arithmetic here uses only separately rounded additions, subtractions
and fixed scalings. Write $\mathrm{fl}$ for round to nearest, ties to
even. For positive $x,y$ let $M=\max(x,y)$ and first compute

$$
 U=\max(V(x),V(y))
$$

using the power gates of Section 3 in TRADEOFF.md. Then
$3U/4\le M<3U/2$. We can recover $M$ exactly on this scale.

For a representable threshold $3U/4\le t\le3U/2$, and either input
$a$, compute

$$
 C_o=(2^{p-1}+1)2U,\quad
 s=\mathrm{fl}(a+\mathrm{fl}(U-t)),\quad
 I(a,t)=\mathrm{fl}(\mathrm{fl}(C_o+s)-C_o).
$$

The subtraction $U-t$ is exact by Sterbenz's lemma. At $a=t$ the
inner shifted value is $U$. Every float below $t$ is at least
$2^{-p}U$ below it, at least one spacing immediately below $U$.
By monotonicity, $s\ge U$ if and only if $a\ge t$. Also
$-U/2\le s\le7U/4$. The spacing on both sides of $C_o$ is $2U$,
and its significand is odd. Hence $I$ is $2U$ for true and zero
otherwise. This works even when the smaller input is arbitrarily tiny.

OR of two flags $a,b$ is $\mathrm{fl}(\mathrm{fl}(C_o+(a+b)/2)-C_o)$.
AND uses $C_e=(2^{p-1}+2)2U$ instead. The half-spacing tie goes to
the odd base's upper neighbor and the even base itself, respectively.
Thus $J(t)=I(x,t)\lor I(y,t)$ tests $M\ge t$.

For an $O(p)$ gate search let $F=J(U)$, $z=3U/4+F/8$, and
$h=2^{-p}(U+F/2)$. If $F=0$, the interval is $[3U/4,U)$ with
spacing $h=2^{-p}U$. Otherwise it is $[U,3U/2)$ with twice that
spacing. Each interval contains $2^{p-2}$ consecutive floats.
For $v=p-3,p-4,\ldots,0$ form $G=J(z+2^v h)$ and update

$$
 z\ \gets\ z+2^{v-p-1}(G+(F\land G)).
$$

This adds exactly $2^v h$ if $G$ is true and zero otherwise.
The thresholds and partial answers are representable in their
interval. Induction on the binary digits of the index gives $z=M$.
The loop bounds and scales are prescribed, with no control-flow test.

Recover the smaller input with

$$
 d=\mathrm{fl}(M-x),\quad q=\mathrm{fl}(M-d),\quad
 \mathrm{fl}(\mathrm{fl}(x-q)+\mathrm{fl}(y-d)).
$$

If $M=x$ the result is $y$. If $M=y$ and $x\ge M/2$, Sterbenz gives
$d=M-x$, $q=x$. Otherwise $M/2\le d\le M$, so $q=M-d$ exactly.
If $q=0$ the answer is $x$. If $q>0$, rounding $M-x$ cannot err
by more than $x$ since $M$ is an available neighbor, so $q\le2x$.
The spacing below $d$ is at most $M-d=q$ because $M$ is a strictly
larger float and spacings do not decrease with magnitude. Thus
$x\le q+q/2$. Sterbenz now gives $x-q$ exactly. Since $y-d=q$,
the result is $x$. This proves an exact compare-exchange gate for
arbitrary positive floats, including disparate exponents.

The comparator needs no multiplication of two data-dependent wires.
It does not contradict the fixed pair lemma: the order of the input
scales in that lemma is the same on every test.

## 2. A finite family of seeds for individual rows

For one row normalize the $N$ dot products to $N$ probability vectors
$v^{(j)}_l=A_{il}B_{lj}/S_{ij}$, where $S=AB$. One seed consists of
$T$ trials of $N$ independent index-one Fréchet weights. Put

$$
 F(z)=\exp(-1/z),\quad j_*=\lceil T/e\rceil,\quad
 \gamma=\min\{1/e-F(1-u/2), F(1+u/2)-1/e\},\quad
 T=\left\lceil\frac{\ln(16N)}{2\gamma^2}\right\rceil .
$$

The derivative of $F$ is bounded below by a positive constant in this
interval, so $T=O(u^{-2}\log(2N))$. For any fixed array of probability
vectors, the $j_*$-th smallest of the trial maxima
$\max_l Z_{al}v_l^{(j)}$ lies in $[1-u/2,1+u/2]$ for every $j$
except with probability at most $1/8$. This is the same binomial
argument as Section 4 of TRADEOFF.md, now with a union over one row.
With $L=\lceil\log_2(16NT)\rceil$ the probability of any weight
outside $[2^{-L},2^L]$ is also at most $1/8$.

Let $q=\lceil 2^{L+1}/u\rceil$. Every probability vector is within
$1/q$ in sup norm of a probability vector with entries multiples of
$1/q$: round down and distribute the missing units among the largest
fractional parts. There are at most $(q+1)^{N^2}$ arrays of these
grid vectors for a row. For

$$
 H=\lceil N^2\log_2(q+1)\rceil+1
$$

independent seeds the probability that some grid array has no good
seed is at most $(q+1)^{N^2}4^{-H}<1$. Fix one successful family
and discard seeds with weights outside the permitted interval.
For a nearby grid array, each trial maximum changes by at most
$2^L/q\le u/2$, and so does any order statistic. Thus every real
array has a seed whose raw order statistics are in $[1-u,1+u]$.
The finite family is shared by all rows.

## 3. Why later rows cannot change the answer

Store each seed weight rounded to $p$ bits. For each row and seed
define the full computation with all labels:

$$
 X_{ial}=\mathrm{fl}(A_{il}\,\mathrm{fl}(Z_{al})),\qquad
 D_{iaj}=\max_l \mathrm{fl}(X_{ial}B_{lj}).
$$

The returned entry is the $j_*$-th smallest $D_{iaj}$ over trials.
For a good seed, each trial maximum differs from its raw value by
factors between $(1-u)^3$ and $(1+u)^3$, from the three roundings.
Taking the order statistic preserves these inequalities, giving
$[(1-u)^4,(1+u)^4]$ times the true result. For each row choose the
first seed whose **full rounded computation** satisfies that interval
on every column. This choice exists and depends only on that row and B.
The selector needs no real-valued random constants at run time.

The menu uses a box cover to avoid forming the full computation.
For a fixed trial, the selected seeds may be different for every
row. Nevertheless $X_{ial}$ is one positive left matrix, independent
of the output column. The smallest maximizing label of
$X_{ial}B_{lj}$ before the last rounding gives a strict minimum table
by taking negative logs and an infinitesimal common label penalty.
Choose any covering box from Section 2 of TRADEOFF.md. By monotonicity
of rounding, the computed maximum over its list is **exactly** the
full $D_{iaj}$, including in a tie. The box may change when later
rows change. The returned values for earlier rows cannot change.

If $r\ge T$, use $\lfloor r/T\rfloor$ labels per cell and trial, and
the exact comparators of Section 1. The rows' seed indices take
$N\lceil\log_2 H\rceil=O_p(N\log(2N))$ bits. The trial box costs
give the stated bound as in TRADEOFF.md. If $r<T$, use the
correctly rounded $O_p(N^2)$-bit menu of ROUTING.md, which is already
prefix invariant. All numerical constants are fixed per program.

## Reproduction

Run `python3 -B prefix_routing.py` in this directory. The integer
emulation checks threshold ties and exact ordering, then verifies that
changing lists while retaining the pre-rounding maximizer leaves every
rounded output unchanged. It does not construct the entire finite
family of seeds or enumerate large minimum covers.
