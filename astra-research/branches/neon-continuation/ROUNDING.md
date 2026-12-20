# Finite roundoff, Frobenius growth and the higher-order terms

We use the same [independent relative perturbations](SCHATTEN.md#model)
as in the [product and error theorem](FRONTIER.md). Write
$\mathcal E_p(u)$ for the supremum of the **actual** output error in
$S_p$ on Frobenius unit inputs, at perturbations of magnitude at most
$u$. In particular $p=2$ means Frobenius output and $p=\infty$
means spectral output. All linear operations of the upper circuits
are subject to the model. There is no assumption of random errors.

## Results

* For any fixed formula of length at most the cubic count, the optimal
  Frobenius first-order exponent under [block rotations](ROTATIONS.md)
  is also the limiting optimal exponent of $\mathcal E_2(u)/u$ as
  $u\downarrow0$, **taking large size first**. A fixed finite block
  repeated deterministically attains any prescribed exponent tolerance
  at all sufficiently small $u$.
* For unrestricted bilinear circuits at work exponents strictly
  above the real multiplication exponent and at most three, the Frobenius first-order and limiting
  finite-roundoff exponents agree. Both are given by a regularized
  sum of products of Frobenius norms. This is a characterization,
  not an evaluation of that regularized quantity for all budgets.
* With at most $\lfloor N^{\log_2 7}\rfloor$ bilinear products, put
  $\alpha=3-\log_2 7$. For every $\eta>0$ there is a family satisfying

$$
\begin{aligned}
\mathcal E_2(u)&\le C_\eta u N^{0.289+\eta},\\
\mathcal E_\infty(u)&\le C_\eta\big(u N^{\alpha+\eta}
                            +u^2 N^{0.289+\eta}\big)
\end{aligned} \tag{1}
$$

  for all sufficiently large $N$ and all $0<u\le u_\eta$, with
  $u_\eta>0$ independent of $N$. In particular, if
  $0<u_N\le N^{-0.097}$, the optimal exponent of
  $\mathcal E_\infty(u_N)/u_N$ is exactly $\alpha$. The upper bound
  controls the complete polynomial in the perturbations. It does
  not determine the sharp spectral exponent at fixed $u>0$.

## 1. Local Frobenius control, including vector-valued slices

For a fixed kernel $\Phi$ of side $m$ put

$$
S(\Phi)=\sup_{\|A\|_F,\|B\|_F,\|C\|_F\le1}
 \sum_i|\langle U_i,A\rangle\langle V_i,B\rangle\langle W_i,C\rangle| .
$$

Suppose these three local maps are instead applied to arrays of
blocks with arbitrary inner dimensions. The first map is an input
encoder, the second is the other input encoder, and the third is
the adjoint of the output decoder applied to the test. Write
$A_i,B_i,C_i$ for the resulting blocks. Then

$$
\sum_i\|A_i\|_F\|B_i\|_F\|C_i\|_F
\le 9 S(\Phi)\|A\|_F\|B\|_F\|C\|_F . \tag{2}
$$

Take independent signed sums over all inner entries in each of the
three arrays. Each new test has root mean square Frobenius norm
equal to the original norm. The expected absolute value of each
signed scalar contraction is at least $1/\sqrt3$ times the corresponding
block norm by the one-group sign estimate of
[the orientation argument](UNIFORM.md#2-expected-contraction-for-fixed-tests).
Independence gives (2) even with $3\sqrt3$ in place of nine.
The value $S(\Phi)$ is invariant under any orthogonal change of
the three matrix indices.

## 2. A positive polynomial majorant

At every node use this fixed kernel up to orthogonal changes. The
local maps are executed by fixed linear circuits, applied independently
at each inner coordinate. The real coefficients and circuit lengths
are bounded uniformly over the allowed changes. For instance we can
use the direct linear forms at each node, or surround the maps by
explicit orthogonal factors.

Fix all error directions with magnitudes at most one. For each of
the three local maps, including the transposed perturbed decoder,
write the output on branch $i$ as a polynomial of the perturbation
size. Its degree-zero coefficient is its exact action. For each
positive degree the Frobenius norm of the coefficient is bounded by
a constant times the input Frobenius norm, independent of the inner
dimensions. To see this, expand the finitely many local paths at a
single coordinate and use a common bound for their absolute coefficient
sums. Then square and sum over inner coordinates.

For depth $L$ consider the trilinear evaluation of the perturbed
product. The absolute value of its coefficient in degree $j$ on the
three Frobenius balls is bounded by the coefficient of $z^j$ in

$$
P_L(z)=(K+Q(z))^L(1+z),\qquad K=9 S(\Phi), \tag{3}
$$

where $Q$ is a fixed polynomial with nonnegative coefficients and
no constant term. Indeed at each node the evaluation is a sum over
children of their trilinear evaluations on the corresponding encoded
blocks. Each child coefficient is trilinear, so the multiplication
of the three input power series and the child majorant is valid.
For the three constant input coefficients summed over all branches
use (2). For any combination with a positive input degree use the
uniform coefficient bounds above and sum the fixed number of branches.
Collect these latter bounds into $Q$. The scalar product at a leaf
contributes $1+z$. This proves (3) by induction for arbitrary and
possibly different perturbations at all inner coordinates and nodes.

Because the coefficients of $P_L$ are nonnegative, the sum of degrees
at least $j$ for $0<u\le v$ is bounded by $(u/v)^jP_L(v)$.
Choose $0<v\le1$ so $Q(v)\le K$. Thus

$$
\mathcal E_2(u)\le 2(u/v)(2K)^L,\qquad
\mathcal E_\infty(u)\le uD_{2,2\to\infty}+2(u/v)^2(2K)^L. \tag{4}
$$

In the second estimate, bound the entire remainder in Frobenius norm.
The leading derivative can exploit a much smaller spectral bound.
The scale $v$ depends on the fixed kernel and its implementation.

## 3. Fixed formulas and optimization over formulas

Let $\Psi$ be a fixed formula of side $b$ with $R\le b^3$,
$g_i=\|U_i\|_F\|V_i\|_F\|W_i\|_F$ and $g=\max_i g_i$.
Then $g\ge1$ by the trace inequality. At side $b^L$ any blocking
and rotations of these levels satisfy
$\mathcal E_2(u)\ge u g^L$ by perturbing just one scalar leaf.
There are no higher-degree terms in this special perturbation.

Conversely, for any $\eta>0$ the [rotation theorem](ROTATIONS.md)
gives arbitrarily long fixed blocks of $k$ levels with
$S(\Phi)\le g^k b^{k\eta/2}$. To see this use a smaller tolerance
in that theorem and note that $S$ is exactly the derivative norm
when only scalar product gates are perturbed. Fix one such $k$ large
enough that $18\le b^{k\eta/2}$. Repeating this single block in (4)
gives

$$
\mathcal E_2(u)/u\le C_{\eta,\Psi} g^L b^{\eta L}
\quad (0<u\le u_{\eta,\Psi}).
$$

A bounded remainder at the bottom changes only the constant by (3).
Hence there is no need to take $u$ to zero before taking large size
to recover the optimal Frobenius exponent. The finite block can be
fixed once, though finding it efficiently is a separate question.

More generally, let $\omega_{\mathbb R}<\tau\le3$ where $\omega_{\mathbb R}$
is the infimum of real bilinear work exponents. Define

$$
\gamma(\tau)=\inf\limsup_{N\to\infty}\log_N \Gamma(\Psi_N),
\qquad \Gamma(\Psi)=\sum_i g_i ,
$$

where the infimum is over sequences of exact formulas of length
at most $N^{\tau+o(1)}$. No linear circuit complexity is imposed in
this definition. Then

$$
\boxed{d_1(\tau)=\lim_{u\downarrow0} d_{\rm fin}(\tau,u)
         =\gamma(\tau)-\tau .} \tag{5}
$$

Here $d_1$ and $d_{\rm fin}$ take the infimum of the limsup exponents
of the Frobenius derivative and of $\mathcal E_2(u)/u$, respectively,
over bilinear circuits of **total** arithmetic work at most
$N^{\tau+o(1)}$. The lower bound follows by perturbing one product
of largest $g_i$ in any circuit, giving at least $\Gamma/R$ for both
quantities.

For the converse when $\tau<3$, take a large base $b$ from a sequence
near the infimum with length $R$. Split term $i$ into
$\lceil R g_i/\Gamma\rceil$ identical copies dividing one leg by
that multiplicity. There are at most $2R$ products and every cost
is at most $\Gamma/R$. If $R<b^\tau$, first use
$\lceil b^\tau\rceil$ in place of $R$ in the splitting rule. Thus
the maximum cost is at most $\Gamma/b^\tau$ with work exponent
at most $\tau+o(1)$ as the base grows. Apply Section 3 to the fixed
split formula. This proves the claimed upper derivative exponent by
diagonalizing over bases, as in [the interpolation argument](FRONTIER.md#3-interpolation-and-literal-budgets).

For fixed positive $u$, diagonalization requires additional care,
since $u_{\eta,\Psi}$ may tend to zero. The observation needed for
(5) is given in Section 4.

## 4. Fixing the work exponent before fixing the roundoff

Fix an auxiliary finite formula on side $a$ of exponent
$\tau_f=\log_a R_f<\tau$, possible by the strict inequality in the
hypothesis. Denote its maximum Frobenius cost by $g_f$. For a given
tolerance take the split formula of Section 3 on a sufficiently large
base $b$ with actual work exponent at most $\tau+\delta$ and cost
at most $b^{\gamma(\tau)-\tau+\delta}$ for arbitrarily small
$\delta>0$. Tensor it with $j$ copies of the auxiliary formula where

$$
j=\left\lceil\frac{2\delta\log b}{(\tau-\tau_f)\log a}\right\rceil .
$$

The resulting exponent is strictly below $\tau$. The exponent of
its maximum cost increases by at most
$(2\delta/(\tau-\tau_f)+\log a/\log b)\log_a g_f$.
Choose $\delta$ small and $b$ large to stay within the desired
tolerance. Now apply the **fixed** formula result of Section 3,
using padding for arbitrary sizes. The total work fits the exponent
$\tau$ with strict slack, and the same block works for all sufficiently
small fixed $u$. This proves the remaining upper bound in (5).
For $\tau=3$, $\gamma(3)=3$ by the trace inequality and classical
multiplication. The fixed classical formula already suffices with
$g=1$. At the infimum work exponent itself the strict-slack step
is unavailable. We make no fixed-roundoff assertion there.

## 5. A joint bound at the Strassen budget

We specify the parameters for (1). In [the aggregation construction](AGGREGATION.md)
use the even integer $q=20140$, $d=q+2$ and $y=0$. All arguments
apply unchanged, taking equal sign classes of size $d/2$ and
lengths divisible by three. There are only the 011 types. Put

$$
w=\frac{3\log(q+2)-\log(27/4)}{\log q},\qquad
t=\frac{\log(27/4)}{\log q}.
$$

The formulas have length exponent tending to $w$, rank parameter
exponent tending to $t$ and maximum Frobenius product exponent at
most $3-w+t/2+o(1)$. The last bound is
$r^{3/2}\lambda^3 T^3=\sqrt r\,(m^3/R)T^3$ in the notation of
[the aggregation proof](AGGREGATION.md#1-statement). The
[rational checks](frontier.py) give

$$
w<\log_2 7,\qquad t<1,\qquad 3-w+t/2<0.289,\qquad w+t/2<3 .
$$

Tensor with classical kernels as in [the interpolation argument](FRONTIER.md#3-interpolation-and-literal-budgets)
to approach $\log_2 7$ strictly from below. This only reduces the
Frobenius cost exponent. The largest product of two Frobenius norms
and one spectral norm has exponent at most $\alpha+o(1)$ as this
target is approached. Also $\Gamma/m^3$ has exponent at most
$t/2+o(1)<\alpha$ before interpolation, and interpolation can only
reduce it.

For clarity fix a sufficiently accurate kernel of side $m$ and
length $R$ strictly below the target work exponent. Choose a large
finite block of $k$ levels whose exact absolute Frobenius sum is at
most $m^{k(0.289+\eta/3)}$ by Section 3. Its Frobenius mass, length
and individual norm products are unchanged by its internal rotations.
Treat the block as a kernel and use [the rotation theorem](ROTATIONS.md)
for spectral output, with exponent tolerance smaller than $\eta/3$.
That theorem can group several consecutive blocks. In that case
**before** its top-level rotations take a group of $j$ copies of the
fixed good block. Its exact absolute Frobenius sum is at most
$(9S(\Phi))^j$ by (2). The bound remains true after those rotations.
Take $k$ large enough to absorb both the factor nine here and the
factor eighteen in (4) into the exponent tolerance.

We have thus obtained a single fixed size of local circuit, with
orthogonal choices at its nodes, controlling both the spectral
derivative and the full Frobenius majorant. Apply (4) and pad.
Constants and the positive cutoff depend on $\eta$. Strict work slack
ensures the product budget for every sufficiently large size.
For the matching lower bound at $u_N\le N^{-0.097}$, use
$\mathcal E_\infty(u_N)/u_N\ge N^3/R$ by perturbing just one product,
and note $0.289-0.097<\alpha$. This proves (1) and the claim about
the sharp exponent in that regime.

The proof concerns exact real circuits with independent relative
perturbations. It does not impose rounding to a floating-point
format, and the existential cutoff $u_\eta$ need not be a practical
precision.
