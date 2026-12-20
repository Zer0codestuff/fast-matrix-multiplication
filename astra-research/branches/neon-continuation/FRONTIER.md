# The product count and first-order stability of bilinear matrix multiplication

## Theorem

Let $D$ be the worst first-order **spectral norm** of the absolute
output error on two **Frobenius unit balls**, with independent relative
perturbations of scalar arithmetic. Let $R$ be the number of bilinear
products of a real circuit for multiplying two $N$ by $N$ matrices.

1. Every such circuit satisfies $RD\ge N^3$.
2. For every fixed $\tau_0\le\tau\le3$ there are exact bilinear
   circuits with $N^{\tau+o(1)}$ total arithmetic operations and
   $D=N^{3-\tau+o(1)}$, where

$$
2.391117680724<\tau_0<2.391117680725 .
$$

3. For every $\tau_0<\tau\le3$, with the **literal** budget
   $R\le\lfloor N^\tau\rfloor$, the infimum of $D$ is
   $N^{3-\tau+o(1)}$. This includes the literal Strassen budget
   $7^L$ at side $2^L$.

Consequently, at Strassen's product budget the sharp exponent in this
model is

$$
\boxed{3-\log_2 7=0.192645077942\ldots}.
$$

For comparison the [pure rank-seven theorem](SCHATTEN.md) gives
exponent one when **every two-by-two node** is constrained to use
seven products. The [hybrid theorem](HYBRID.md) gives exponent
$0.678224648377\ldots$ with a vanishing extra fraction of products
in another restricted tree class. The upper bound here uses large
nonstationary kernels and changes the class of algorithms.

The upper bound is an arithmetic circuit existence result. For a fixed
exponent tolerance the proof gives a fixed finite kernel and random
orientations independent of the inputs. With high probability one
choice works uniformly, even against perturbations chosen after the
orientations are known. One may fix good choices nonuniformly. The
kernel sizes, constants and offline search can be enormous. The result
does not give a new bound on the matrix multiplication exponent, a
practical implementation, or measured floating-point accuracy. This is
a research proof with finite replay checks and no priority claim.

At the Strassen budget and for rational work exponents from 2.74 to
three, [a uniform deterministic version](DYADIC.md) is available.
The [finite-roundoff extension](ROUNDING.md) also controls the higher
orders and gives a regime where the spectral exponent stays sharp for
actual perturbations.

## 1. Model and lower bound

A bilinear circuit forms linear functions of each input, multiplies
$R$ pairs of these functions, and uses a linear output circuit.
Linear operations, including multiplications by constants, may be
shared. A scalar operation on its current operands can return its exact
value multiplied by $1+\epsilon t$, with $|t|\le1$ independently for
each operation. Signs, copies and permutations are exact. The inputs
are exact and there are no range restrictions. Take the derivative
at $\epsilon=0$ at fixed $N$, as in [the model definition](SCHATTEN.md#model).
We do not take a joint limit with fixed nonzero unit roundoff.

Use the trace tensor and entrywise pairing, so the exact circuit gives

$$
\operatorname{tr}(ABC)=\sum_{s=1}^R
 \langle U_s,A\rangle\langle V_s,B\rangle\langle W_s,C\rangle .
$$

Here $W_s$ is the transpose of the output response to product $s$.
Perturb only that product. Maximizing over the two input balls gives

$$
D\ge \|U_s\|_F\|V_s\|_F\|W_s\|_{\rm op}\ge|\operatorname{tr}(U_s V_s W_s)|.
$$

The second inequality follows from Frobenius Cauchy-Schwarz and
submultiplication with the spectral norm. Pairing the decomposition
with the trace tensor itself gives $\sum_s\operatorname{tr}(U_sV_sW_s)=N^3$.
This proves the finite lower bound. It permits shared linear circuits
and arbitrary bilinear decompositions, with no restriction to a
recursive formula. The independently perturbable product gates are
essential to this argument.

## 2. Two ingredients for the upper bound

[Exact aggregation](AGGREGATION.md) constructs a sequence of kernels
with sides $m\to\infty$, lengths $R=m^{\tau_0+o(1)}$ and an integer
$r=m^{\theta_0+o(1)}$ where

$$
\theta_0<1,\qquad \tau_0+\theta_0/2<3 .
$$

Every term has three matrix legs, each of rank at most $r$ and
operator norm at most $\lambda T$, where $T\ge1$, $T=m^{o(1)}$
and $\lambda^3 r=m^3/R$. The construction uses a progression-free
matching, complementary orthogonal embeddings and matrix concentration
to control the spectral norms during repeated aggregation.

[Uniform orientation](UNIFORM.md) bounds the error of deep recursion
by controlling absolute trilinear sums on common inputs. To apply it,
divide the first two legs by $\sqrt r\,\lambda T$ and the third by
$\lambda T$. The first two normalized Frobenius norms are at most
one, the third operator norm is at most one, and its Frobenius norm
is at most $\sqrt r$. The common prefactor is

$$
G=r\lambda^3 T^3=(m^3/R)T^3 .
$$

For all large kernels, $G\ge1$, $r\le m$ and $10^4R\sqrt r\le m^3$.
These are exactly the hypotheses of the orientation lemma. At fixed
kernel and arbitrary depth $L$ it gives

$$
\text{side }m^L,\quad R^L\text{ bilinear products},\quad
O_m(R^L)\text{ total work},\quad
D\le O_m((L+1)^7)G^L. \tag{1}
$$

The proof includes the coefficients and internal linear circuits.
It is insufficient just to check the norms of the individual leaves,
since the perturbations of all products can align.

## 3. Interpolation and literal budgets

To interpolate, tensor the base kernel with the classical formula on
side $b=\lceil m^x\rceil$ for fixed $x\ge0$. This replaces
$(m,R)$ by $(mb,Rb^3)$ while keeping $r,\lambda,T$ unchanged since
the classical factors are matrix units. The two inequalities of the
orientation lemma still hold, and $G$ is unchanged. The limiting
work exponent and upper error exponent become respectively

$$
\tau=\frac{\tau_0+3x}{1+x},\qquad
\frac{3-\tau_0}{1+x}=3-\tau .
$$

At each fixed base use (1) with this new kernel, padding to the next
power of $mb$ for arbitrary target sizes. Zero extension and output
restriction are contractive in the specified norms, and padding costs
only a constant factor at a fixed base. Choose increasingly accurate
bases, moving to each one only at sizes large enough to absorb all
base-dependent constants and logarithmic factors into an exponent
tolerance tending to zero. This proves part 2 for $\tau<3$. The
endpoint $\tau=3$ also follows from classical multiplication with
balanced sums, since each coefficient of each dot product accumulates
at most $1+\lceil\log_2 N\rceil$ unit derivatives and
$\||A||B|\|_F\le\|A\|_F\|B\|_F$ for entrywise absolute values.

For part 3 at an interior exponent take a sequence of limiting
exponents strictly below $\tau$ converging to it from above $\tau_0$.
At each stage fix a sufficiently accurate kernel so that its actual
work exponent is still strictly below the budget exponent. For all
large sizes even the padded work then fits the budget, and its error
exponent is at most $3-\tau$ plus a tolerance tending to zero.
Use the same diagonal selection and apply the finite lower bound.
At three the classical formula fits directly. At the left endpoint
we only claim the exponent with subpower slack in the work.

## Reproduction and context

Run the standard-library checker from this directory with assertions
enabled.

~~~sh
python3 -B frontier.py
~~~

[The checker](frontier.py) bounds the constants by rational series,
checks the actual $q=8$ embedding over $\mathbb Q(\sqrt5)$ and
verifies a complete small promotion with $q=2$ using integer arithmetic.
It tests all 512 possible mixed triples of the chosen eight tasks, all
three task Gram matrices, six covariance identities and all 4,096
coefficients of the resulting four-by-four product. This example tests
the algebra. It is far too small to instantiate the asymptotic norm
estimates. The probability, entropy and limit arguments are mathematical
proofs, not outcomes of numerical tests.

[Demmel, Dumitriu, Holtz and Kleinberg](https://arxiv.org/abs/math/0603207)
establish polynomial stability at the optimal arithmetic exponent.
Here the question is the smallest possible power in a specified
first-order error norm at a given work exponent. The result leaves
open the full frontier below $\tau_0$, practical deterministic
selection, and sharp behavior in other perturbation models.
