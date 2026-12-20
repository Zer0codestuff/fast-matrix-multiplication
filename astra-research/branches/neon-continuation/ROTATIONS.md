# The best first-order exponent of any fixed formula under block rotations

## Main formula

Use the [independent relative error model](SCHATTEN.md#model).
Fix a real formula $\Phi=\{(U_i,V_i,W_i)\}_{i=1}^R$ for multiplying
matrices of side $b\ge2$ in trace order. Omit zero products. At side
$b^L$ use all $L$ levels of this formula. We allow grouping consecutive
levels into fixed finite blocks. Within a block we can use the tensor
power, or recursively use smaller such blocks. Each node may apply
orthogonal changes to the three matrix indices of its block, consistently
on the two legs sharing each index. There is no sharing of bilinear
products. The work is $O_\Phi(R^L)$ for any one fixed blocking, with
a constant that can also depend on the blocking.

For $1\le p_1,p_2,p_3\le 2$, test the derivative trilinearly on the
three Schatten unit balls $S_{p_j}$. Thus the output norm is
$S_{p_3'}$, where $1/p+1/p'=1$. Write

$$
\begin{aligned}
a_i&=\|U_i\|_{S_{p_1'}}\|V_i\|_{S_{p_2'}}\|W_i\|_{S_{p_3'}},\\
g_i&=\|U_i\|_F\|V_i\|_F\|W_i\|_F,\qquad \Gamma=\sum_i g_i,\\
\Lambda_{\bf p}(\Phi)&=\max\left\{\max_i a_i,\ \Gamma/b^3\right\}.
\end{aligned}
$$

**Theorem.** The infimum of first-order exponents in this class is
$\log_b\Lambda_{\bf p}(\Phi)$. More precisely,

* Every such circuit satisfies $D_{\bf p}\ge\Lambda_{\bf p}(\Phi)^L/27$,
  even from product gates alone.
* For every $\eta>0$ there is a fixed blocking and a choice of rotations
  with $D_{\bf p}\le C b^{\eta L}\Lambda_{\bf p}(\Phi)^L$ for every $L$.
  One family can handle any prescribed finite list of triples
  simultaneously.

The second term in the maximum is necessary even when all individual
products have small norm. It measures the average response to a common
random rank-one test. In the Frobenius case $\mathbf p=(2,2,2)$ and
$R\le b^3$, the maximum simplifies to $\max_i g_i$. See also the
[all-orders result](ROUNDING.md).

## 1. Lower bound

Each rotation preserves the Schatten norms of the local legs. Those
norms multiply on a tensor product. Consequently the multiset of
leaf costs is unchanged by any allowed blocking or rotations. This
also follows by induction when the choices of further blocks depend
on the path, since every remaining subtree uses all words of its
remaining length.

Perturb just a leaf of largest norm to obtain $D_{\bf p}\ge(\max_i a_i)^L$.
For the other lower bound let $N=b^L$ and take independent rank-one
tests $xy^T$ on the three legs with all six vectors independent and
uniform on $\{\pm1/\sqrt N\}^N$. They belong to every unit ball
under consideration. For a matrix $F$ of side $N$,

$$
\mathbb E |x^T F y|\ge\|F\|_F/(3N)
$$

by the two-group sign estimate of [the orientation lemma](UNIFORM.md#2-expected-contraction-for-fixed-tests).
Choose the leaf perturbations to align their trilinear responses.
Take expectations and use the exact sum $\Gamma^L$ of the leaf
Frobenius products. This gives the other term and its factor $1/27$.
Also $\Gamma\ge b^3$ by the trace argument of [the product lower bound](FRONTIER.md#1-model-and-lower-bound).

## 2. A weighted form of the orientation lemma

Suppose a local formula of side $m$ is written with positive weights
$G\alpha_i$ and normalized legs $F_{1i},F_{2i},F_{3i}$ of unit
$S_{p_j'}$ norm. Assume $G\ge1$, $0<\alpha_i\le1$ and put
$d_{ji}=\|F_{ji}\|_F$, so $1\le d_{ji}\le\sqrt m$. It suffices that

$$
\sum_i\alpha_i d_{1i} d_{2i} d_{3i}\le m^3/10^4 . \tag{1}
$$

Then the conclusion of [the uniform orientation lemma](UNIFORM.md)
holds in these three norms, allowing a different fixed polynomial in
the depth. We detail the modifications.

In the notation of that lemma let $\alpha_p$ be the product of path
weights, excluding $G$. Give the absolute triple sums $S_h$ weight
$\alpha_p$ and the squared pair sums $J_h$ weight $\alpha_p^2$.
All responses are still bounded by one. In the conditional estimate
for triples the prefactor is at most
$6^3 m^{-3}\sum_i\alpha_i d_{1i}d_{2i}d_{3i}$ before contracting
the tests. For a pair of legs $j,k$ the corresponding quantity is
$6^4 m^{-4}\sum_i\alpha_i^2d_{ji}^2d_{ki}^2$.
Each summand in the latter sum is at most
$m\alpha_i d_{1i}d_{2i}d_{3i}$.

For **each** test use independent row and column signs on the last
digit to form

$$
\widehat X=(I\otimes g^T)X(I\otimes h).
$$

The second moment of any prefix evaluation is exactly the squared
Frobenius norm of the matrix of contracted entries. We also have

$$
\mathbb E\|\widehat X\|_{S_p}^2\le\|X\|_{S_p}^2,\qquad 1\le p\le2. \tag{2}
$$

For $p=2$ this is equality by orthogonality of the sign products.
For $p=1$ it follows by a rank-one decomposition and the triangle
inequality in $L_2(S_1)$. Interpolation gives (2) for the other
indices, as detailed in Section 3. Thus each independent response
has an absolute first moment at least one third of its root mean
square. The triple contraction loses at most 27, so the two
conditional factors are bounded by $27\cdot6^3/10^4<0.6$ and
$6^4/10^4<1/4$. The proof only needs the former to be less than one.

The covering estimate is given in Section 4. In the fluctuations use
weighted triples and pairs. Telescoping differences of weighted
triples gives the square root of the weighted pair bound. The same
holds for weighted squared pairs because $\alpha_p^4\le\alpha_p^2$.
Consequently the nets and the argument of
[Section 4 of the orientation lemma](UNIFORM.md#4-fluctuations-and-simultaneous-control)
still give polynomial growth of the expected suprema. Apply the
summable tail bound to any finite list of norm choices. Internal
operations use the same slicing proof, since the map to the list of
slices with the square sum of their Schatten norms is contractive
at 1 and 2, hence in between. In particular the leaf absolute sum
bound holds without using cancellation between leaves.

## 3. The interpolation step

For clarity suppose a finite list of linear maps $T_i$ is contractive
from $S_p$ to the weighted Euclidean sum of $S_p$ spaces for both
$p=1$ and $p=2$. This applies over the complex numbers in the two
uses above, by the same rank-one and Euclidean proofs. Write
$1/p=1-\theta/2$, take a unit $S_p$ input, and dualize the list of
outputs against matrices of weighted square sum of $S_{p'}$ norms
one. Write the latter matrices as $c_iY_i$ with $Y_i$ of unit
$S_{p'}$ norm for $c_i>0$ and use a bilinear trace pairing.

In a singular value decomposition replace each positive input singular
value $s$ by $s^{p(1-z/2)}$. In each dual test replace a positive
singular value $t$ by $t^{p'z/2}$. Keep zero singular values zero and
the outer matrices and $c_i$ fixed. The resulting scalar pairing
is bounded and analytic on $0<\Re z<1$, continuous up to the boundary.
On the left boundary the input has nuclear norm one and each dual
test before its scalar has operator norm one. On the right both
are Frobenius unit tests. Thus the modulus is at most one on both
boundaries. It is at most one at $\theta$ by the three-lines
inequality, proving the claimed contraction by duality.

## 4. Covering intermediate Schatten balls

Let $X_i$ have unit $S_{p'}$ norm and let $Y$ range over the $S_p$
unit ball in side $D$, $1\le p\le2$. Group the singular values of $Y$
in ranges $t,\ldots,2t-1$ with $t$ a power of two, truncating at $D$.
The corresponding $Y_t$ has Frobenius norm at most $t^{1/2-1/p}$
and nuclear norm at most $t^{1-1/p}$.

For each $t$ split every $X_i$ into its top $t$ singular values and
the rest. The first part has Frobenius norm at most $t^{1/2-1/p'}$.
The rest has operator norm at most $t^{-1/p'}$. Pair the first part
with $Y_t$ in Frobenius duality and the rest in operator-nuclear
duality. In each case the two bounds multiply to one. The two
[endpoint coverings](UNIFORM.md#3-coverings-of-all-responses-in-maximum-norm)
therefore cover the responses at each scale. With $k=1+\lfloor\log_2 D\rfloor$
use accuracy $\delta/(4k)$ per piece. Sum the approximations and
select an actual test per realized record. The resulting internal
$\delta$-net on $M$ responses has log size

$$
O(k^3\delta^{-2}\log(2D)\log(2M)).
$$

This changes only polynomial factors in the depth.

## 5. Applying blocks

Take a tensor power of length $k$, side $m=b^k$, with no rotations
inside it. Set $G=10^4\Lambda_{\bf p}^k$ and normalize each leg
separately. For the word $w$, let $\alpha_w=\prod_{i\in w}a_i/G$,
where the division is applied once to the whole product. These
weights are at most one, and

$$
\sum_w\alpha_w d_{1w}d_{2w}d_{3w}=\Gamma^k/G\le m^3/10^4 .
$$

Apply Section 2 to the resulting block. The one-time factor per block
contributes $\log_b(10^4)/k$ to the exponent. Taking $k$ sufficiently
large and absorbing the polynomial in the depth proves the desired
bound. A remainder of fewer than $k$ levels may go at the bottom,
costing a constant by the slicing proof. The random choices in the
orientation lemma are independent of the normalizations.

The proof also permits fixed positive rescalings between legs of a
single product with product of the scalings equal to one. They do
not affect either invariant.
