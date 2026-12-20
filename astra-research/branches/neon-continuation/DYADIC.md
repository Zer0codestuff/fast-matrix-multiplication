# A uniform deterministic algorithm at the Strassen product budget

Let $\tau=\log_2 7$ or any fixed rational in $[2.74,3)$, and
$\delta=3-\tau$. There is one deterministic algorithm for all $N$
that uses only dyadic coefficients, with

$$
\text{total scalar arithmetic}\le \lfloor N^\tau\rfloor,\qquad
D_{2,2\to\infty}=N^{\delta+o(1)}
$$

for all sufficiently large $N$. The unit balls and independent
relative perturbations are those of [the product theorem](FRONTIER.md).
All coefficient multiplications are counted. The kernel selection
can run in a polynomial in $\log N$ bit operations, and the dyadic
coefficients of the linear forms can have $O(\log\log N)$ bits.
This is a uniformity statement. The construction involves exhaustive
finite searches, and the size from which it is competitive can be
enormous.

The method first proves the existence of finite **certificates** at
arbitrarily small exponent tolerances. An input-size dependent search
then eliminates nonuniform advice. A different argument in
[the product theorem](UNIFORM.md) covers a larger interval of work
exponents with random orientations.

## 1. Checkable kernel certificates

Consider an exact formula of side $m$ and length $R$. Delete zero
terms. For the output leg $W_i$ let $P_i,Q_i$ project onto the column
and row spaces. Write $u_i,v_i$ for the unit Frobenius normalizations
of the vectorized input legs. A certificate consists of rational
numbers $C,H\ge1$ with

$$
\begin{aligned}
\|U_i\|_F\|V_i\|_F\|W_i\|_{\rm op}&\le C \quad\text{for all }i,\\
\sum_i u_i u_i^T\otimes P_i &\preceq H I_{m^3},\\
\sum_i v_i v_i^T\otimes Q_i &\preceq H I_{m^3}.
\end{aligned} \tag{1}
$$

For rational data all these are rational positive semidefinite tests,
after squaring the first inequality. For instance $P_i$ can be formed
from an independent column submatrix $X$ as $X(X^T X)^{-1}X^T$.
No square roots are needed to form $u_i u_i^T$. Exactness is checked
by all coefficient equations.

The crossed-index argument of [the Schatten theorem](SCHATTEN.md#why-these-sums-control-a-common-pair-of-inputs)
works without assuming equal nonzero singular values. Indeed
$W_i=P_i W_i Q_i$ gives the same bilinear bound on a rank-one test.
When the **same** kernel is used for $L$ levels the two sums in (1)
tensor exactly. The absolute prefix trilinear sum at depth $h$ on
the Frobenius, Frobenius and nuclear balls is at most $(CH)^h$.

Execute each local linear combination directly with at most one
coefficient multiplication per contribution. Let $M\ge1$ bound all
coefficient magnitudes. The level argument of
[the uniform orientation lemma](UNIFORM.md#5-all-internal-operations)
gives

$$
D\le (L+1)(CH)^L\,\operatorname{poly}(m,R,M). \tag{2}
$$

Here the polynomial is absolute. For example, each of the $m^6$
local digit triples has at most $R$ contributing products of three
coefficients of magnitude at most $M$. A coefficient path has at
most $2m^2+R+3$ local perturbed linear operations. The slice sum
costs no size factor. The corresponding arithmetic work for padded
side $m^L$ is at most $(1+6m^2 L)R^L$ by counting the two input maps
and the output map and using $R\ge m^2$.

## 2. A finite orientation bound for general ranks

Suppose each output rank is at most $r$. Put
$\mu=\max(1,Rr/m^3)$. Independently permute and sign the three matrix
indices at a node. Each local projection $F$ from either of the
two families in (1) is conjugated by the resulting signed tensor
permutation in its own coordinate order. The sum of ranks is at most
$Rr$. Averaging therefore gives $\mathbb E\sum_i F_i\preceq\mu I$.
Use the normalized factors $F_i/\mu$.

For a block of $n$ levels there are orientations for which the sums
of products of these normalized factors have norm $O_{m,R}((n+1)^2)$.
We give details for the inequality in the mean and for contractions
instead of projections. Take $k$ the least power of two at least $n$,
$B=2R+8$ and $t_j=1/(Bk(j+1))$. At a parent with old contribution
$Z$ (including the identity on the next digit) the oriented new
contribution is $Y$, where

$$
0\preceq Z\preceq I,\qquad 0\preceq Y\preceq R Z,\qquad
\mathbb E Y\preceq Z .
$$

Write $s=t_j,t=t_{j+1}$ and $\Delta=tY-sZ$. Then
$\|\Delta\|\le\max(s,Rt)\le 1/(2k)$ and

$$
\mathbb E\Delta\preceq-(s-t)Z,\qquad
\mathbb E\Delta^2\preceq (2Rt^2+2s^2)Z\preceq B t^2 Z,\qquad
kB t^2\le s-t .
$$

For the second inequality use $Y^2\preceq RY$ and $Z^2\preceq Z$.
Thus the [one-parent trace power proof](DETERMINISTIC.md#one-parent)
applies. Starting the working matrix at identity plus $s$ times the
old sum and changing one parent at a time, choose the orientation
minimizing the sum of the two trace powers. The sum does not increase.
Going up one level in dimension multiplies it by $m^3$. If $H_n$ is
the larger norm of the two normalized sums, this gives

$$
(1+t_n H_n)^k\le2m^{3n}(1+t_0)^k .
$$

In particular $H_n=O_{m,R}((n+1)^2)$. After removing normalizations
the two bounds in (1) for the resulting **single flat formula** of
side $m^n$ are at most $\mu^n O_{m,R}((n+1)^2)$. Its maximum term
cost is at most $C^n$, with $C$ from the original kernel. Signed
permutations and tensor products preserve dyadic coefficients.

## 3. Existence of certificates

By [coded aggregation](CODING.md), for any fixed $0<e<0.261$ there
are kernels with length exponent $3-e$, output rank exponent at most
$e$ and operator norms of every leg at most $m^{o(1)}$. In particular
$C\le m^{e+o(1)}$ and $\mu\le m^{o(1)}$.
Use the construction **before** any splitting into rescaled copies.
Its coefficients are dyadic. Each of the two index vectors in a task
leg uses $\ell$ entries of magnitude $1/\sqrt{512}$ in its product,
so a coefficient of the outer product is $\pm512^{-\ell}$. The
common weights are signs. Combining with the previous stage uses
only signed permutations, products and sums. The scale parameters
of the norm proof need not be implemented.

Given any tolerance $\eta>0$, choose $e$ slightly above $\delta$
and below $\min(0.261,\delta+\eta/3)$. Take a sufficiently large
coded kernel, then a sufficiently large finite block from Section 2.
Absorb the polynomial in block length and round the bounds upwards
to rational numbers. Renaming the flat side and length $m,R$, we get

$$
\log_m R <\tau,\qquad \log_m(CH)<\delta+\eta. \tag{3}
$$

This proves existence without any efficiency assumption on solving
the previous finite selection problems.

## 4. One uniform rule

Enumerate all finite records containing $m,R$, dyadic formulas,
rational certificate bounds and a positive integer $j$. For each
record test exactness, (1) and the strict inequalities

$$
\log_m R<\tau-1/(3j),\qquad \log_m(CH)<\delta+1/j . \tag{4}
$$

By Section 3 with $e=\delta+2/(3j)$ there are successful records
for arbitrarily large $j$. For any fixed record strict inequalities
can be certified by refining rational enclosures of logarithms.
Dovetail these tests, so an equality or a long verification cannot
block another record.

Let $n=\lceil\log_2(N+2)\rceil$. Run the enumeration and verification
for $n^2$ bit steps from scratch. Retain only successful records of
total length at most $\lfloor\log_2 n\rfloor$ bits with
$j\le\lfloor\sqrt n\rfloor$. Use the largest $j$ found, resolving ties
in enumeration order. If none have appeared yet, use the classical
algorithm. Every fixed successful record eventually qualifies, so
the selected $j$ tends to infinity. The finite prefix of fallback
sizes has no effect on the conclusion.

Use the selected record with $L=\lceil\log_m N\rceil$ levels and pad.
In a usual explicit binary encoding of dyadic rationals as numerator
and denominator, $m,R,M$ and the coefficient denominators are at most
$n$. The work bound from Section 1 is at most
$N^{\tau-1/(3j)}\operatorname{poly}(n)$, strictly within budget
eventually since $j\le\sqrt n$. The same margin even absorbs a
polynomial in $n$ per operation for addressing or generating the
circuit. Equation (2) gives $D\le N^{\delta+1/j}\operatorname{poly}(n)$,
which matches the universal lower exponent. The search requires
neither numerical trials on the inputs nor a random seed.

The very slow convergence of this rule is deliberate. It proves
uniformity with a bounded coefficient description, and makes no
practical claim. The [finite verifier](dyadic.py) checks (1) on two
small kernels and rejects stricter failing certificates. Those
examples illustrate the tests, independently of the asymptotic
existence argument.
