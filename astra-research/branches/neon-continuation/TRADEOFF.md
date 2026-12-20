# Sharp error exponents for a range of input and output norms

Use the [independent first-order model](SCHATTEN.md#model) for
real bilinear matrix multiplication. Test the trilinear error on
the three Schatten unit balls $S_{p_i}$ with $1\le p_i\le2$. Thus
the output norm is $S_{p_3'}$. Put

$$
s=\sum_{i=1}^3 1/p_i'=3-\sum_{i=1}^3 1/p_i .
$$

At side $N$ allow at most $\lfloor N^{3-\delta}\rfloor$ bilinear
products. The optimal exponent is the limit of $\log_N$ of the
infimum of the first-order coefficient. We prove two statements.

**Unrestricted bilinear circuits.** For $0\le\delta\le0.26$ and
$1/2\le s\le1$ the optimal exponent is exactly

$$
\boxed{d(\delta,s)=\frac{\delta}{3-2s}.} \tag{1}
$$

For $s=1$ the same conclusion holds all the way to
$0\le\delta<3-\tau_0$ with $\tau_0$ from [the product theorem](FRONTIER.md).
At Strassen's budget examples of (1) are

| Inputs | Output | $s$ | Optimal exponent |
| --- | --- | ---: | ---: |
| nuclear, Frobenius | spectral | $1/2$ | $(3-\log_2 7)/2$ |
| $S_{4/3},S_{4/3}$ | $S_4$ | $3/4$ | $2(3-\log_2 7)/3$ |
| Frobenius, Frobenius | spectral | $1$ | $3-\log_2 7$ |

**An additional constraint on individual products.** Suppose each
product has sensitivity at most one on rank-one unit inputs with
spectral output, equivalently

$$
\|U_i\|_{\rm op}\|V_i\|_{\rm op}\|W_i\|_{\rm op}\le1. \tag{2}
$$

For $0\le\delta\le0.26$ and **all** $0\le s\le3/2$, the optimal
exponent in this class is exactly

$$
\boxed{d_{\rm bounded}(\delta,s)=\delta
\begin{cases}
1/2,&0\le s\le1/2,\\
1/(3-2s),&1/2\le s\le1,\\
s,&1\le s\le3/2 .
\end{cases}} \tag{3}
$$

The same exponent holds for any subpower relaxation of (2). In
particular, under (2) Frobenius output on Frobenius inputs has
sharp exponent $3\delta/2$, also in the limit of fixed small
roundoff as defined in [the finite-roundoff theorem](ROUNDING.md).
We do not infer the unrestricted Frobenius lower bound from (3).

## 1. Two simultaneous lower bounds

Let $a_i$ be the product of the three $S_{p_j'}$ norms of the term,
$g_i$ the product of its Frobenius norms and $\Gamma=\sum_i g_i$.
By perturbing one product and by independent rank-one tests as in
[the rotation theorem](ROTATIONS.md#1-lower-bound), any circuit
with $R$ products satisfies

$$
D\ge \max_i a_i,\qquad 27N^3 D\ge\Gamma . \tag{4}
$$

For $s\le1$ choose $z=1/(3-2s)$, so $zs+(1-z)3/2=1$.
Interpolate each leg between $S_{p_j'}$ and Frobenius norm with
weights $z,1-z$. The reciprocals of the resulting three norm
indices sum to one. Schatten Hölder and log convexity of the singular
value norms yield $|\operatorname{tr}(U_iV_iW_i)|\le a_i^z g_i^{1-z}$.
Summing gives

$$
N^3\le(RD)^z(27N^3D)^{1-z},
\qquad D\ge 27^{z-1}(N^3/R)^z .
$$

This proves the unrestricted lower bound. It also applies for
$s<1/2$ but is not claimed sharp there.

Under (2), interpolate instead with operator norm. In particular
$|\operatorname{tr}(U_iV_iW_i)|\le g_i^{2/3}$, so

$$
N^3\le R^{1/3}\Gamma^{2/3}.
$$

Equation (4) now gives exponent at least $\delta/2$ for every $s$.
For $s\ge1$, interpolation of the given norms with
operator norms with weight $1/s$ on the former gives
$|\operatorname{tr}(U_iV_iW_i)|\le a_i^{1/s}$, proving exponent
at least $s\delta$.

For $1/2<s<1$ use the unrestricted lower bound. If a subpower
factor is allowed in (2), its powers have no effect on any of these
exponents.

## 2. Interpolating the ranks of terms

For any $0<\delta\le0.26$ and $\delta\le t\le2\delta$ we construct
kernels of side $m\to\infty$ and length $m^{3-\delta+o(1)}$ with
every leg satisfying

$$
\operatorname{rank}(F)\le m^{t+o(1)},\qquad
\|F\|_{\rm op}\le m^{(\delta-t)/3+o(1)} . \tag{5}
$$

The first endpoint $t=\delta$ is [the coding argument](CODING.md).
For the other one take the [original aggregation](AGGREGATION.md)
with $q=6,d=8,y=0$. Define

$$
e=3\log(4/3)/\log 6 .
$$

In Section 5 of that proof take the ratio of successive lengths to
be $\rho=2\log(4/3)/\log8$. Here $H=\log(27/4)/3$ and
$A=\log6/3$. We have $\rho\log8<\min(H,A)$ and $0.26<e<1/2$,
as verified by [the checker](coding.py). The limiting length
exponent is $3-e$ and the rank exponent is $2e$. The condition
needed there is $\rho B<\min(H,A)$, regardless of the ordering
of $H$ and $A$. The formula for the scale $\lambda^3 r=m^3/R$
then gives the claimed operator norm. Tensoring with an appropriately
sized classical kernel dilutes $e$ to $\delta$ and $2e$ to $2\delta$.

To get an intermediate $t$, tensor powers of these two endpoint
kernels in the required proportions of log side. These proportions
can be approximated arbitrarily closely by integers. Ranks and
norms multiply and log lengths add, giving (5). Since $t\ge\delta$,
any excess of the product of the three spectral norms over one is
subpower. Split terms into equal copies to enforce (2), as in
[the coding proof](CODING.md#3-iterating). This changes the length
by at most a subpower factor.

## 3. Upper exponents

From (5) the product of the three dual test norms and the normalized
Frobenius sum satisfy

$$
\max_i a_i\le m^{\delta+(s-1)t+o(1)},\qquad
\Gamma/m^3\le m^{t/2+o(1)}.
$$

By [the block rotation theorem](ROTATIONS.md), we can attain the
larger exponent, up to arbitrary tolerance, with all linear operations
included. Condition (2) is preserved under tensor products and all
the rotations in that theorem. Choose

$$
t=\begin{cases}
\delta,&0\le s\le1/2,\\
2\delta/(3-2s),&1/2\le s\le1,\\
\delta,&1\le s\le3/2 .
\end{cases}
$$

In the middle range the two upper exponents agree. In the first
range the normalized sum dominates, in the last the individual
products dominate. This proves both formulas. For $s=1$ the original
construction at $\tau_0$ and its interpolation with classical
multiplication already have first exponent $\delta$ and second
exponent at most $\delta$ since $\theta_0/2<3-\tau_0$.

For literal budgets approach the target $\delta$ from above, using
the strict margin in (1) of [the coding proof](CODING.md#1-keeping-well-separated-labels).
Pad to powers of the chosen fixed base and take a diagonal sequence
of tolerances. Restricting the input and output to a submatrix does
not increase a leg's operator norm. At $\delta=0$, classical balanced
summation suffices by Frobenius contractivity on the test balls.

Finally, in the Frobenius case the fixed-block argument of
[the finite-roundoff theorem](ROUNDING.md#3-fixed-formulas-and-optimization-over-formulas)
applies directly at $t=\delta$ with strict work slack. It preserves
(2). Perturbing one product still gives the lower bound without
higher-order terms. Thus the limiting fixed-roundoff statement follows.

## 4. A consequence for nonzero perturbations

At any of the budgets $0<\delta\le0.26$ use the coded construction
with $t=\delta$. By the simultaneous blocking argument of
[the finite-roundoff theorem](ROUNDING.md#5-a-joint-bound-at-the-strassen-budget),
for every $\eta>0$ one family gives

$$
\mathcal E_\infty(u)\le C_\eta
\left(uN^{\delta+\eta}+u^2 N^{3\delta/2+\eta}\right)
$$

on Frobenius inputs for all sufficiently large $N$ and sufficiently
small fixed $0<u\le u_\eta$. The exponents used in that argument
are now $\delta$ for the spectral derivative and $3\delta/2$ for the
Frobenius absolute sum. Consequently at every
$0<u_N\le N^{-\delta/2}$ the sharp exponent of
$\mathcal E_\infty(u_N)/u_N$ is $\delta$, by the one-product
lower bound. This includes the Strassen budget.

Run [the coding checker](coding.py) with assertions enabled for the
parameter margins and the finite sign and label tests.
