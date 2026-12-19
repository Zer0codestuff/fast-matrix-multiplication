# How much error can an adversary force in Strassen multiplication?

For stationary Strassen with balanced output sums, the exact exponential
base at unit roundoff $\varepsilon$ is

$$
R(f)=4f^3\left(f+\sqrt{1+f^2}\right),\qquad f=1+\varepsilon.
$$

This is a statement about **independent relative perturbations**, not
round-to-nearest arithmetic. In particular the adversary may perturb a sum
even when a machine would compute it exactly. The result concerns the
maximum absolute entry error for inputs bounded by one. It changes neither
the rank nor the arithmetic circuit.

| Per-level base | First order | At $\varepsilon=2^{-11}$ |
| --- | ---: | ---: |
| Stationary, exact | $4+4\sqrt2$ | $R(2049/2048)\approx 9.67434619$ |
| [Six-level controller](README.md), either start | $(6.286228,6.444402)$ | $(6.296306,6.473303)$ |
| Any fixed tree of signed permutations and transposes, lower limit | $\ge 2+2\sqrt2$ | $\ge \mu(2049/2048)$ |

The first-order stationary value was already the optimum of a
[diagonal Gram bound](../../../research/strassen_signed_roundoff/ultra4-signed-roundoff/STRASSEN-OPTIMAL-DIAGONAL.md).
Below, real inputs and allowable perturbations attain its exponential rate.
For the switched rule the old number **6.44342** is a lower bound on a
restricted *proof method*. It is not used for the lower endpoints here.

## Model and order of limits

Take $n=2^L$, exact real inputs with entries in $[-1,1]$, and scalar
leaves. At each internal node use the standard seven terms in
[`strassen_2x2`](../neon-stability-theorem/verify_all.py). Allow signed
permutations of the three indices and the transpose symmetry, chosen in
advance at each node. No data-dependent routing. A two-entry input form
costs one signed sum. Each output combines two or four signed terms in a
balanced tree. Copies, signs and permutations are exact. Every addition,
subtraction or leaf multiplication may independently multiply its exact
result on its current operands by any factor in
$[1-\varepsilon,1+\varepsilon]$, with $0<\varepsilon<1$. No range limits.

Let $D_L(\varepsilon)$ be the maximum over inputs, perturbations and
outputs of the absolute difference from the exact product, **divided by**
$\varepsilon$. Set $D_L(0)=\lim_{\varepsilon\downarrow0}D_L(\varepsilon)$.
This exists: for fixed depth, write each error parameter as
$\varepsilon t$ with $|t|\le1$. The normalized error polynomial extends
continuously to zero, uniformly on a compact box. We take the $L$-th
root and let $L$ grow **after** fixing the argument of $D_L$.

## Reducing the error to a sum over leaves

Fix a depth-$L$ tree. For its first $j$ levels, pick an output word and
follow the active product paths $\pi$. Let $A_\pi,B_\pi$ be the two
encoded scalars when this prefix runs on inputs of side $2^j$, allowing
all input sum perturbations. Let $q_\pi$ count output additions along
that path. Define

$$
E_j(f)=\max\sum_\pi f^{q_\pi}|A_\pi B_\pi|,\qquad E_0(f)=1,
$$

maximizing over the word, inputs and allowed encoder perturbations.
At $f=1$ this is exactly the sensitivity to leaf multiplication errors
alone. For any of the trees above, put

$$
\mu(f)=2f^4+\sqrt2(f^3+f^2).
$$

We claim the depth-independent comparison

$$
E_L(f)\le D_L(\varepsilon)
\le E_L(f)+4\sum_{j=1}^L 2^{L-j}E_j(f)
\le \left(5+\frac{16}{\mu(f)-2}\right)E_L(f). \tag{1}
$$

**Lower bound.** Use maximizing encoders and set every output factor to
$f$. Choose the leaf errors $\pm\varepsilon$ so their contributions to
the selected output have the same sign, then reverse all leaf errors.
The two answers differ by $2\varepsilon E_L(f)$. At least one is at
distance $\varepsilon E_L(f)$ from the exact answer.

**Upper bound.** Compare runs with just the top $j$ internal levels
perturbed, for $j=0,\ldots,L$, keeping the same frozen parameters.
Below the cut, the exact suffix is ordinary matrix multiplication. At
level $j$ each term in one such dot product picks up $d\le4$ factors:
at most one sum on each input and two output sums. Their product differs
from one by at most $f^d-1\le4\varepsilon f^d$. Earlier output factors
are bounded by their corresponding powers of $f$. For each fixed inner
index of the suffix dot product, the earlier encoders operate on slices
of the original inputs with exactly the allowed prefix perturbations.
Bounding the new input factors by $f$ is realized by setting just the
level-$j$ input factors to $f$ in $E_j$. Thus the difference costs at
most $4\varepsilon E_j(f)$ per inner index. There are $2^{L-j}$ of them.
Finally perturbing the leaves costs at most $\varepsilon E_L(f)$.

**Extension of a prefix.** For $k=L-j>0$,

$$
E_L(f)\ \ge\ \tfrac12 \mu(f)^k E_j(f). \tag{2}
$$

Tensor the maximizing prefix inputs with independent random sign arrays
on the two suffixes. Repeat each prefix perturbation identically across
the new coordinates. On the suffix take all encoder factors equal to
$f$ and choose a uniform output word, shared by every prefix path.
Each suffix form is a sum of $N$ distinct signed entries times a power
of $f$. Its expected absolute value before scaling is at least
$\sqrt{N/2}$. For $N=2m$ the expectation is
$2m\binom{2m}{m}/4^m$, by counting signs. It equals the bound at $m=1$,
and the consecutive ratio $(2m+1)/(2m)$ exceeds $\sqrt{(m+1)/m}$.
The remaining case here is $N=1$.

Multiply the two expectations using independence of the inputs. The
loss is $1/2$ **once**, not per level. The support sizes multiply along
each path. Averaging the remaining mass over one digit gives

$$
\frac14\sum_g\sum_{r:\,w_r(g)\ne0}
 f^{q(g)+a_r+b_r}\|u_r\|_2\|v_r\|_2=\mu(f),
$$

where $a_r,b_r$ indicate a two-entry form and $q(g)$ is the balanced
output depth. This value is independent of the orientation. Induction
over the suffix gives (2) even if every child uses a different tree.
Linearity of expectation needs no independence between paths. Summing
the geometric series for $k\ge1$ proves (1). Continuity gives the same
inequalities at zero. Taking $j=0$ proves the uniform lower limit.

## Exact stationary rate

We prove $\frac{4}{\pi^2}R(f)^L\le E_L(f)\le R(f)^L$.

For the upper bound fix an output digit. Use positive weights $\lambda_r$
on active terms on the left and their reciprocals on the right. The
one-level left Gram is

$$
H_U=\sum_r \lambda_r f^{2a_r}u_ru_r^T,
$$

and $H_V$ uses $\lambda_r^{-1},b_r,v_r$. Each input error scales a
**whole** two-entry sum. Thus these Grams dominate the rounded squared
norm on every suffix slice, even if the factors depend on the slice.
If diagonal $D_U,D_V$ dominate the Grams, the one-digit cost is
$f^{q(g)}\sqrt{\operatorname{tr}D_U\operatorname{tr}D_V}$.
Indeed use the tensor product of the remaining diagonal weights on
unencoded coordinates. Applying the slice inequality successively bounds
each weighted sum of squared leaf values by the product of the traces.
The path weights cancel in Cauchy-Schwarz. Stationarity matters: every
child sees the same suffix diagonals.

On a light digit each of two terms has one singleton and one pair.
Use $\lambda_r=(2f)^{b_r-a_r}$ and diagonal row sums of the absolute
outer products. They dominate by $2|x_i x_j|\le x_i^2+x_j^2$.
Each term contributes $2f$ to each trace, so the cost is $4f^2$.

For the top-left digit write the active forms in order:

| Term | Left | Right |
| --- | --- | --- |
| 0 | $a+d$ | $e+h$ |
| 3 | $d$ | $g-e$ |
| 4 | $a+b$ | $h$ |
| 6 | $b-d$ | $g+h$ |

Set $z=f/\sqrt{1+f^2}$ and $y=1/(2z)$. Take weights $(1,1/y,y,1)$.
In row-major order, adding $f^2 y\,pp^T$ to each Gram makes it diagonal,
using $p_U=(1,-1,0,-1/y)^T$ on the left and $p_V=(1,0,1,-1/y)^T$
on the right. Each trace is $4f^2(1+1/z)$. The two output sums supply
$f^2$, giving $R(f)$. Complementing both index bits handles the other
heavy digit.

For the lower bound take the top-left digit at every level. Use complex
numbers only to construct **real** inputs. Put $s=\sqrt{1-z^2}$ and take

$$
(a,b,c,d)=(z+is,-z+is,0,1),\qquad
(e,\ell,g,h)=(z+is,0,z-is,1).
$$

Use factor $f$ at every input sum. The weighted left and right squared
magnitudes agree term by term and sum on each side to $4f^2(1+1/z)$.
Equivalently the two slack vectors annihilate the inputs and equality
holds in Cauchy-Schwarz. Tensor these inputs $L$ times. The sum of the
products of magnitudes with output weights is exactly $R(f)^L$.
Rotate each entire input by an independent uniform phase, then keep
its real part. These real entries have magnitude at most one. The
encoders have real coefficients, so each path retains on average
$(2/\pi)^2$ of its product of magnitudes. Some pair of phases attains
at least this average. Together with (1) this proves the claimed rate
at every fixed precision and at first order. It does not predict the
finite-depth peak: the [exact leaf test](../../../research/strassen_signed_roundoff/ultra4-signed-roundoff/strassen_sharp.py)
gives 8 and 80 at depths one and two.

## Turning vector witnesses into real inputs

For any finite list of path forms and nonnegative weights $c_r$, let
$S$ maximize $\sum_r c_r|u_r^Tx||v_r^Ty|$ on real unit boxes. Let $G$
be the same maximum with each input entry replaced by a real vector
of norm at most one and absolute values replaced by Euclidean norms.
With the real Grothendieck constant $K_G$,

$$
S\le G\le K_G^2 S. \tag{3}
$$

Fix the right vectors $Y$ and write $d_r=c_r\|\sum_j v_{rj}Y_j\|$.
Pair each left vector sum with its own unit direction. Apply
[Grothendieck's inequality, equation (1)](https://arxiv.org/html/1711.10595v3#S1.E1)
to the real matrix $(d_r u_{ri})_{ri}$. The row signs take absolute
values, giving an upper bound $K_G\max_x\sum_r d_r|u_r^Tx|$.
For that scalar $x$ repeat on the right with weights $c_r|u_r^Tx|$.
Vectors of norm below one are allowed by convexity. This proves (3)
with a constant independent of the number of levels.

## What finite-state analysis can recover at first order

At $f=1$ the unrestricted vector value $G$ for one output word equals
the infimum of $\sqrt{\operatorname{tr}D_U\operatorname{tr}D_V}$ over
all reciprocal path weights and diagonal Gram bounds for that whole
word, **without** splitting by terminal state. Moreover $G$ multiplies
exactly under tensor products of lists of terms.

To see this, write $a_r=u_r^TXu_r$ and $b_r=v_r^TYv_r$ for input
correlation matrices $X,Y$ with diagonal at most one. These are the
squared vector norms in (3). Cauchy-Schwarz gives the upper bound on
$G$ for any feasible diagonals, with Grams formed using weights
$c_r\lambda_r$ and $c_r/\lambda_r$. In the other direction maximize

$$
G_\delta=\max_{X,Y}\sum_r c_r\sqrt{(a_r+\delta)(b_r+\delta)}
$$

over the same compact convex sets, with $\delta>0$. At a maximizer
choose $\lambda_r=\sqrt{(b_r+\delta)/(a_r+\delta)}$. The one-sided
derivative towards any other feasible $X'$ is nonpositive. Hence
$X$ maximizes the linear objective $\sum_r c_r\lambda_r a_r$, with
value at most $G_\delta$. The right side works with reciprocal weights.
For any positive semidefinite $H$,

$$
\max_{X\succeq0,\ \operatorname{diag}X\le\mathbf1}\operatorname{tr}(HX)
=\min_{D\ \mathrm{diagonal},\ D\succeq H}\operatorname{tr}D.
$$

This is semidefinite duality with strictly feasible points $I/2$ and
a sufficiently large multiple of $I$. Thus both diagonal traces can
be at most $G_\delta$. Let $\delta$ decrease to zero, using uniform
convergence. Tensoring these diagonal bounds gives submultiplicativity.
Tensoring maximizing vectors gives the reverse inequality.

Now consider a fixed controller with $h$ reachable states. Fix a block
length $k$. Give the edge $s\to t$ weight $B_{st}$ equal to the maximum
of $G$ over $k$-digit words, restricted to paths from $s$ to $t$.
Ignore zero edges. Use only states reachable from the initial state at
a multiple of $k$. Let $b_k$ be the maximum geometric mean of the edge
weights on a directed cycle. Then the first-order rate $\beta$ exists
and satisfies

$$
b_k^{1/k}\le\beta\le (h b_k)^{1/k}. \tag{4}
$$

For the upper bound split a word of $m$ blocks by its boundary states.
For each state sequence the path list is a tensor product, with vector
value at most the product of the edge weights. Sum over at most $h^m$
sequences. Removing cycles leaves only a bounded-length simple path,
so each product is at most a constant times $b_k^m$. For the lower
bound follow a path to a maximizing cycle and repeat it, choosing the
best word on each edge. Keep just those boundary states. Tensor the
corresponding witnesses, then use (3) once. Equation (2) fills gaps
between whole cycles and also bounds partial blocks by extension to
the next multiple of $k$. By (1) the same root bounds hold for $D_L(0)$.
The ratio of upper to lower limit is at most $h^{1/k}$ for every $k$,
so it is one. This explains why a fixed small block can overestimate
the error rate even with optimal per-edge certificates.

There is also a characterization without a state budget. Let $g_k$
minimize the maximum whole-word $G$ over all depth-$k$ trees. Concatenating
trees with the same second tree at every frontier node gives
$g_{k+l}\le g_kg_l$. Hence $g_k^{1/k}$ tends to its infimum. By (1)
and (3) every sequence of trees has first-order lower limit at least
this infimum. Conversely, repeating a minimizing depth-$k$ tree with
reset gives a finite-state rule with rate $g_k^{1/k}$ by multiplicativity.
So finite-state rules approach the unrestricted first-order infimum.
This does not compute its value or show that any one rule attains it.

## A lower bound for the six-level controller itself

Repeat output word `100110`. The [witness](shared6.json.gz) contains
**one** array of vectors per input, shared across both starting parities
and both terminal parities. Unlisted input coordinates are zero. All
vectors have 24 integer components and norm at most $2^{24}$ before
division by $2^{24}$. For each active six-level path $\pi$ let $x_\pi$
and $y_\pi$ be the two unscaled integer vector sums. Form the matrix

$$
T_{st}(f)=2^{-48}\sum_{\pi:s\to t}
f^{d_\pi}\left\lfloor\sqrt{\|x_\pi\|^2\|y_\pi\|^2}\right\rfloor,
$$

where $d_\pi$ counts both input sum depths and the output depth, not
the leaf multiplication. At $f=1$ the numerator is

```text
 3766088151080493885   4409575986854015816
11603766802175125266  13607772402221619089
```

Tensor the same vector arrays across $m$ periods. Norms multiply, so
the vector value from start $s$ is at least $e_s^TT(f)^m\mathbf1$.
This step would fail for separately optimized inputs chosen after
learning the ending parity. Use (3) **once on the entire tree**, taking
all input factors equal to $f$. It follows that

$$
D_{6m}(\varepsilon)\ge E_{6m}(f)
\ge K_G^{-2}e_s^TT(f)^m\mathbf1.
$$

The matrix is positive. Its characteristic polynomial is negative at
$6.286228^6$ for $f=1$, and at $6.296306^6$ for $f=2049/2048$.
Thus its Perron root exceeds each respective threshold. Equation (2)
extends the lower bounds to partial periods. The upper endpoints come
from the [separate six-level certificate](README.md#upper-bound).

The limit exists for either start, even for fixed nonzero
$\varepsilon$. At depth $6m$ keep only contributions ending in the
better of two terminal states, losing at most a factor two in $E_{6m}$.
Append one period returning to the start, retaining just one active path
with value at least one. Such a path exists for every pair since $T(1)$
is positive. Select a unit coordinate on each input in its support and
set all return encoder errors to zero. Repeat this closed block with
tensor inputs, copying each chosen encoder error across all suffix
coordinates. Along the
retained paths the sums of absolute products multiply. Other paths
cannot decrease them. Thus the lower limit is at least
$(E_{6m}(f)/2)^{1/(6m+6)}$ for every $m$, using (2) to fill remainders.
Taking a subsequence realizing the upper limit proves equality, since
(2) also extends any partial period to the next boundary at bounded cost.

## Replay and context

From this directory with the [same dependencies](README.md#replay):

```sh
shasum -a 256 -c ADVERSARIAL.sha256
python3 -B adversarial.py
python3 -B period6.py
```

The first Python check uses symbolic identities for the stationary
formula, checks 128 orientation codes, then evaluates 1,458 active paths
by recursive integer sums on the full input coordinates. It checks the
two characteristic polynomial signs over the rationals. The second
replays the upper bounds. These finite checks do not replace the
all-depth arguments above.

`python3 -B build_shared.py --scan` ranks 64 candidate words numerically.
`python3 -B build_shared.py --word 100110` fits the selected witness by
normalizing rows of the Perron root gradient. Add `--write` only in a
scratch copy without `shared6.json.gz`. The search uses floating point.
Only the integer witness matters for verification.

[Numaro's growth result](https://numaro.tech/research/strassen-stability-2026/)
uses products of input $\ell_1$ norms. Its stationary 12 and switched
optimum 8 concern absolute coefficient mass, where each term can choose
its own input signs. Here all paths share the same two inputs.
[Dumas, Pernet and Sedoglavic](https://arxiv.org/abs/2506.19405) study
norm bounds and changes of basis. [Liu's precision model](https://arxiv.org/abs/2612.21447)
allows changing a fixed-size formula with the requested accuracy. Here
the recursion grows, and the tree is fixed before the adversary acts.
No priority claim or optimality claim over switched rules is implied.
