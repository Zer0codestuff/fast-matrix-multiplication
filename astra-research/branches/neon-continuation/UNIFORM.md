# A uniform orientation bound for bilinear recursion

This is the analytic part of [the product and error theorem](FRONTIER.md).
All matrices are real. Use the independent relative error model of
[the Schatten bounds](SCHATTEN.md#model), with Frobenius inputs and
spectral output. A norm without a subscript on an operator means its
spectral norm. Write $\|\cdot\|_*$ for nuclear norm. Logarithms are natural.

## Lemma

Fix a side $m\ge2$ and an exact bilinear formula of length $R$ in trace
order $(ij,jk,ki)$. Suppose the formula can be written as

$$
\operatorname{tr}(ABC)=G\sum_{s=1}^R
\langle u_s,A\rangle\langle v_s,B\rangle\langle w_s,C\rangle
$$

using the entrywise pairing, with $G\ge1$ and

$$
\|u_s\|_F,\|v_s\|_F,\|w_s\|\le1,\quad \|w_s\|_F\le\sqrt r,
\qquad 1\le r\le m,\quad 10^4 R\sqrt r\le m^3. \tag{1}
$$

There are recursive circuits on $N=m^L$ with $R^L$ bilinear products,
$O_m(R^L)$ scalar operations and first-order coefficient

$$
D\le G^L\operatorname{poly}_m(L+1).
$$

Here constants can depend on the whole fixed formula. In fact one can
orient an infinite tree once and use its prefixes for all $L$. Independent
finite random choices at each node work almost surely, with a random
finite constant. The conclusion is simultaneous over all inputs and
allowed perturbations, including those selected after seeing the tree.

The proof needs three features. Orthogonal changes randomize the next
digit. Small coverings control the supremum over inputs. Auxiliary
sums of **squares of pairs** control the fluctuations of both themselves
and the main sum. No independence of siblings is required.

## 1. Quantities on a prefix

At each internal node choose independent orthogonal $P,Q,T$ and use
$Pu_sQ^T,Qv_sT^T,Tw_sP^T$. This preserves the trace tensor. Choose
independently across nodes. For a path $p$ of length $h$ use $u_p,v_p,w_p$
for the tensor products of the oriented normalized legs. Group the digits
by matrix index. Define the three responses

$$
f_p=\langle u_p,A\rangle,\qquad
g_p=\langle v_p,B\rangle,\qquad e_p=\langle w_p,C\rangle
$$

on the three unit balls for Frobenius, Frobenius and nuclear norms.
All have magnitude at most one by multiplicativity of the respective
dual norms. Put

$$
S_h=\sup\sum_{|p|=h}|f_pg_pe_p|,\qquad
J_h=\max_{(a,b)}\sup\sum_{|p|=h} a_p^2 b_p^2, \tag{2}
$$

where the pairs are $(f,g),(f,e),(g,e)$ and each supremum uses the
same test matrices across all paths. The two quantities start at one.
For any of these suprema one can restrict $C$ to rank one, by convexity
in that argument and the singular value decomposition. We will use the
whole ball for coverings.

## 2. Expected contraction for fixed tests

For each of $P,Q,T$ take $D_1 H D_2$ with fresh diagonal matrices of
independent uniform signs. Here $H$ is a fixed real orthogonal matrix
with entries of magnitude at most $\sqrt{2/m}$, for instance the
orthonormal discrete cosine transform. For fixed $X,Y$,

$$
\left(\mathbb E|\langle P X Q^T,Y\rangle|^4\right)^{1/4}
 \le (6/m)\|X\|_F\|Y\|_F. \tag{3}
$$

Each monomial has one sign from each of four independent groups, with
a different monomial for each quadruple of indices. Thus the second
moment is at most $4\|X\|_F^2\|Y\|_F^2/m^2$. A form multilinear with
one sign per group in $b$ independent groups has $L_4$ norm at most
$3^{b/4}$ times its $L_2$ norm. For one group expand the fourth power.
For the induction condition on all but one group, then use the triangle
inequality in $L_2$ for the sum of the squared coefficients. This gives
(3). We also use the resulting $L_1$ lower bound $3^{-b/2}\|Z\|_2$,
from $\|Z\|_2^3\le\|Z\|_1\|Z\|_4^2$ for a random variable $Z$.

Condition on the orientations through depth $h-1$. Given side-$m^h$
tests, for each parent $p$ contract their first $h-1$ digits with the
corresponding legs to obtain three side-$m$ matrices $A_p,B_p,C_p$.
Write $a_p,b_p,c_p$ for the three Frobenius norms. Hölder's inequality
and (3) bound the conditional mean of the sum of absolute triple
products over this parent's children by

$$
6^3 R\sqrt r\, a_p b_p c_p/m^3 .
$$

For the squared pair on the first two legs the bound is
$6^4 R a_p^2 b_p^2/m^4$. For a pair including the third leg use the
corresponding norms and multiply by $r$. The shared orthogonal factors
across the three legs cause no issue for Hölder's inequality.

We justify the transition from contracted Frobenius norms back to
(2). For $A$ take a random signed sum of its $m^2$ slices at the last
digit pair. Call the resulting matrix $\widehat A$. Its expected
squared Frobenius norm is at most one, and
$\langle u_p,\widehat A\rangle$ has second moment $a_p^2$. Use
independent signs for $B$. For $C=xy^T$ of nuclear norm one, take
independent random signed sums $\widehat x,\widehat y$ of the $m$
slices of its two unit vectors. Use $\widehat C=\widehat x\widehat y^T$.
Its expected squared nuclear norm is one. The second moment of
$\langle w_p,\widehat C\rangle$ is $c_p^2$, even though $C_p$ itself
need not have rank one. The signs in this last response come from two
groups.

For a squared pair this argument gives, for example,
$\sum_p a_p^2 c_p^2\le J_{h-1}$ by independence of the tests and
homogeneity. For triples use the $L_1$ lower bounds for one, one and
two groups, then apply (2) to the sampled tests. This gives
$\sum_p a_p b_p c_p\le9 S_{h-1}$. These bounds on the sum of conditional
means extend to all nuclear tests by convexity. Consequently

$$
\begin{aligned}
\sup\mathbb E_{h-1}\sum_{|p|=h}|f_pg_pe_p|
  &\le (9\cdot6^3 R\sqrt r/m^3) S_{h-1}\le S_{h-1}/4,\\
\max_{(a,b)}\sup\mathbb E_{h-1}\sum_{|p|=h}a_p^2 b_p^2
  &\le (6^4 Rr/m^4)J_{h-1}\le J_{h-1}/4 .
\end{aligned} \tag{4}
$$

The supremum is still **outside** the expectation in (4). The next
two sections pay for reversing that order.

## 3. Coverings of all responses in maximum norm

For $M$ matrices $X_i$ of operator norm at most one, all of the same
rectangular size with row plus column count $d$, consider the class
of vectors $(\langle X_i,Y\rangle)_{i=1}^M$ with $\|Y\|_*\le1$.
For $0<\delta\le1$ this class has an internal maximum-norm
$\delta$-net with

$$
\log |\mathcal N_\delta|\le C\delta^{-2}\log(2d)\log(2M) . \tag{5}
$$

Here and below $C$ in an estimate denotes an absolute constant unless
marked otherwise. A column vector has nuclear norm equal to its
Euclidean length. Thus flattening the first two legs gives (5) for
them as well.

For a proof put $F_i=\left(\begin{smallmatrix}0&X_i\\ X_i^T&0\end{smallmatrix}\right)$.
Each response vector has coordinates $\operatorname{tr}(\rho F_i)$
for one positive semidefinite trace-one $\rho$. For a unit rank-one
$Y=xy^T$ take the pure state of $(x,y)/\sqrt2$. Mix these representations
using the singular values and fill any remaining weight with $I/d$.

Start with $Z=0$ and use $\rho_Z=\exp(Z)/\operatorname{tr}\exp(Z)$
to predict the coordinates. If some prediction differs from its target
by more than $\eta=\delta/2$, record the coordinate and sign, then add
$\eta F$ to $Z$, where $F=\pm F_i$ satisfies
$\operatorname{tr}((\rho-\rho_Z)F)>\eta$. The nonnegative potential

$$
\log\operatorname{tr}\exp(Z)-\operatorname{tr}(\rho Z)
$$

starts at $\log d$ and drops by at least $\eta^2/2$ each time.
Indeed the first derivative of the first term along $F$ is
$\operatorname{tr}(\rho_Z F)$ and its second derivative is at most one.
To see the latter, diagonalize the current matrix with eigenvalues
$\mu_i$. The second derivative of the unlogged trace is

$$
\sum_{i,j}|F_{ij}|^2\int_0^1 e^{(1-t)\mu_i+t\mu_j}\,dt
\le \operatorname{tr}(e^Z F^2)\le\operatorname{tr}(e^Z)
$$

by convexity. The integral formula follows by differentiating the
power series for the exponential, equivalently integrating its two
factors on either side of the derivative. The logarithm also subtracts
a nonnegative square. This proves the claimed drop.

There are at most $2\log d/\eta^2$ updates. Targets with the same
record are within $2\eta$ of each other. Choose one actual target
for each realized record to obtain (5). In (2) use $M=R^h$ and
$d\le 2m^{2h}$. Taking a product of the three nets gives log size
$O_m((h+1)^2/\delta^2)$ even if the responses are chosen after seeing
all orientations through depth $h$.

## 4. Fluctuations and simultaneous control

Use one of the four functions on paths

$$
z_i=|f_i g_i e_i|,\quad f_i^2 g_i^2,\quad f_i^2 e_i^2,\quad g_i^2 e_i^2 .
$$

Write $Z_p=\sum_{i\text{ child of }p} z_i$. Fix the realized tree to
depth $h$. If two test triples have responses within $\delta$ in
maximum norm, then

$$
\|(Z_p-Z'_p)_p\|_2\le4\sqrt R\,\delta \sqrt{J_h}. \tag{6}
$$

For the absolute triple, telescope one factor at a time. Each change
has pathwise magnitude bounded by $\delta$ times the absolute product
of the other two responses. Their squared sum is at most $J_h$, even
if the two tests come from different triples. For a squared pair,
use $|f_i^2-(f_i')^2|\le\delta(|f_i|+|f_i'|)$, with the other squared
factor at most its absolute value. Finally, grouping children into
parents costs at most $\sqrt R$ in Euclidean norm.

For independent signs $\sigma_p$ at the parents this yields

$$
\mathbb E_\sigma\sup\left|\sum_p \sigma_p Z_p\right|
 \le C_m\left(1+(h+1)^2\sqrt{J_h}\right). \tag{7}
$$

Here are details. Use the zero response as the radius-one net and nets
of radii $2^{-j}$ from (5), through $j=\lceil\log_2 M\rceil$. For each
test telescope its approximations at consecutive radii. Each increment
at scale $j$ has Euclidean norm $O(\sqrt{R J_h}\,2^{-j})$ by (6).
The log number of choices of consecutive pairs is
$O_m((h+1)^2 2^{2j})$. The expected maximum absolute signed sum for
$B$ vectors of norms at most $a$ is at most
$a\sqrt{2\log(2B)}$, by the sign exponential moment bound. Thus
each scale costs $O_m((h+1)\sqrt{J_h})$, and there are $O_m(h+1)$
scales. The residual is at most $4M2^{-\lceil\log_2 M\rceil}$ by
the pointwise bounds.

Still conditioning on all preceding levels, the random functions
$Z_p$ are independent across parents. Symmetrization gives

$$
\mathbb E_{h-1}\sup\left|\sum_p(Z_p-\mathbb E_{h-1}Z_p)\right|
 \le 2\mathbb E_{h-1}\mathbb E_\sigma\sup\left|\sum_p\sigma_p Z_p\right|.
$$

Indeed insert an independent copy inside the supremum by Jensen's
inequality, swap the two copies independently at each parent, then
use the triangle inequality. This step precedes (7), so its use of
nets adapted to the realized responses is legitimate.

Let $j_h=\mathbb E J_h$ and $s_h=\mathbb E S_h$. Combining (4) and
(7), summing the three pair deviations and applying Jensen gives

$$
\begin{aligned}
j_h&\le j_{h-1}/4+C_m(1+(h+1)^2\sqrt{j_h}),\\
s_h&\le s_{h-1}/4+C_m(1+(h+1)^2\sqrt{j_h}).
\end{aligned}
$$

Absorb half of $j_h$ on the first line by the arithmetic-geometric
mean inequality. Both expectations are $O_m((h+1)^4)$ by geometric
summation. Markov's inequality and summability now give almost surely
$S_h=O_m((h+1)^6)$ at all depths with a finite random constant. One
may also fix a deterministic constant large enough for simultaneous
success probability at least $0.99$ by a union bound.

## 5. All internal operations

At depth $h$, independent unit perturbations of prefix products have
absolute trilinear sum bounded by $G^h S_h$ on the three balls. This
directly controls the scalar leaves. For an internal level keep the
first $h$ levels above it exact and use exact descendants below it.
Implement the local formula by fixed linear combinations and scalar
coefficient multiplications. Its dimensions and orientation set are
fixed, so all local linear maps and first derivatives have bounded
entries, uniformly over the allowed perturbations.

For clarity fix the three suffix indices below that level and one
local digit pair on each of the three legs. The derivative at each
parent now contributes a product of the three prefix forms on slices
of the original tests, multiplied by a bounded scalar. This follows by
expanding the local linear encoders and decoders, with the suffix
product an exact dot product. Different parents and suffix entries may
use different perturbations. Taking absolute values before summing the
parents costs at most $O_m(G^h S_h)$ times the three slice norms.
Sum the bounded number of local digit choices. The remaining sum over
suffix indices is a trace product of three nonnegative arrays of slice
norms, at most the product of their Frobenius norms. The square sum of
the Frobenius slice norms is at most the original squared Frobenius
norm. For nuclear slices the analogous inequality follows first for
$xy^T$ by splitting its two vectors, then by the triangle inequality
in Euclidean norm and a singular value decomposition. This is the
[same slicing argument](SCHATTEN.md#4-the-internal-additions) with
a general fixed linear circuit.

Summing levels proves $D=O_m(G^L(L+1)^7)$. The operation recurrence is
$T_L=R T_{L-1}+O_m(m^{2(L-1)})$ with $R>m^2$ for the applications
below. In general (1) and exactness of matrix multiplication also
imply $R>m^2$. The output flattening has rank $m^2$. In case of
equality, its slice space would be spanned by rank-one bilinear
forms, whereas every nonzero output combination has matrix rank at
least $m$ as a bilinear form. This proves the claimed work bound.
The random choices require a constant number of bits per node for
each fixed kernel, independent of the inputs.
