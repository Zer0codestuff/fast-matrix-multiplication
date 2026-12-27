# Deterministic diagonal separation by a triangular two-particle certificate

## Result and provenance

Let $n\ge2$, let $A$ be Hermitian tridiagonal with $\|A\|_2\le1$, and let $\delta>0$. There is a deterministic algorithm returning a real dyadic diagonal $E$, $0\le E\le I$, such that

$$
\boxed{\quad \operatorname{gap}(A+\delta E)>
                   \frac{\delta}{256 n^4}.\quad}                         \tag{1}
$$

In particular $C=1/256,\ c=4$ work in the requested power form for $0<\delta\le1$. Write $L=1+\lceil\log_2(n\max(1,1/\delta))\rceil$.

* A short implementation uses $O(n^2 L\log n)$ arithmetic operations with integer division and $O(L)$-bit words.
* A second implementation uses $O(n L^5)$ such operations, $O(n L^7)$ bit operations with schoolbook arithmetic, and $O(L)$ bits per number. Both counts include all internal spectral queries. The second bound is conservative.
* For real inputs the precision statement uses access to scaled entries to prescribed absolute precision, specified below. Exact rational input conversion has an additional input-length cost. Working precision is measured per scalar.

The question is [Amsel et al., Problem 3.2, p. 23](https://arxiv.org/pdf/2602.05394#page=23). The primary existence and algorithmic question already has a November 2026 answer. [Zhu and Nie, arXiv:2611.21055](https://arxiv.org/abs/2611.21055) give a fixed diagonal ramp, a convex weighted eigenvalue sum and an adaptive selector with gap $2^{-34}\delta^2 n^{-12}$ for normalized inputs and $0<\delta<1/2$. We use their ramp and the same convex function up to scaling and an affine term. The differences here are the triangular restriction in Lemma 1, the trace norm compression in Lemma 2, the linear-in-budget bound (1), a discrete slope search, and explicit fixed-point implementations. No priority claim is made for solving the workshop problem or for nearly linear real-arithmetic complexity.

For algorithmic context see [Sobczyk, ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.131) and [the full version](https://arxiv.org/abs/2410.21550) on arrowhead merges and fast summation, and [Zhan et al.](https://arxiv.org/abs/2605.26599) on propagating boundary rows. Below we give the estimates needed here directly. The search for other published results is not a proof of novelty.

## 1. The certificate

For $X=\operatorname{diag}(1,\ldots,n)$, a Hermitian $H$, and the complex Hilbert space of matrices with Frobenius inner product, set
$$
K_H Z=HZ-ZH^T,\qquad F(H)=\|K_H\|_*.
$$
Here the transpose is ordinary transpose, and the star subscript denotes the sum of singular values of the **operator**. If $u_i$ are orthonormal eigenvectors with ordered eigenvalues $\lambda_i$, the $u_i u_j^T$ form an orthonormal basis with real eigenvalues $\lambda_i-\lambda_j$ for $K_H$. Thus it is self-adjoint and
$$
F(H)=\sum_{i,j}|\lambda_i-\lambda_j|
     =2\sum_{j=1}^n(2j-n-1)\lambda_j.                                  \tag{2}
$$
The coefficient counts smaller and larger indices, including ties in the sorted list. Only (2) is computed. No $n^2$-dimensional operator is stored.

For a self-adjoint operator $B$, $\|B\|_*=\max_{-I\le R\le I}\operatorname{tr}(RB)$, by diagonalizing $B$, bounding the diagonal entries of $R$ by one in modulus, and attaining equality with the signs of the eigenvalues. In particular this norm is convex and subadditive. Consequently $t\mapsto F(H+tX)$ is convex and Lipschitz with constant $\|K_X\|_*=\sum_{i,j}|i-j|<n^3$.

### Lemma 1. Triangular restriction

If $H$ is tridiagonal and has an eigenvalue pair at distance $g$, there is a unit vector $z$ in the matrix Hilbert space with
$$
\|K_H z\|_F\le g,\qquad \langle z,K_X z\rangle\le -1 .
$$

**Proof.** Choose orthonormal eigenvectors $u,v$ for the pair, also when the eigenvalues coincide. Put $W=uv^T-vu^T$ and take $z$ to be its strictly upper triangular part. Since $W=z-z^T$ and $\|W\|_F^2=2$, we have $\|z\|_F=1$. On each entry $i<j$, $K_X$ acts by $i-j\le-1$.

Write $B=K_H z$. A single nearest-neighbor multiplication on either index cannot move a strict upper entry below the diagonal. Thus $B$ is upper triangular, possibly with nonzero diagonal. Since $K_H(z^T)=-(K_H z)^T$,
$$
K_H W=B+B^T=(\lambda_u-\lambda_v)(uv^T+vu^T).
$$
Its squared Frobenius norm is $2g^2$, and is also $2\sum_{i<j}|B_{ij}|^2+4\sum_i|B_{ii}|^2\ge2\|B\|_F^2$. This proves the claim without any lower bound on off-diagonal entries or on components of eigenvectors. $\square$

### Lemma 2. Finite differences detect a small gap

For $h>0$ and tridiagonal $H$ of minimum gap $g$,
$$
F(H+hX)+F(H-hX)-2F(H)\ \ge\ 2h-4g.                                  \tag{3}
$$

**Proof.** Set $K=K_H,\ D=K_X,\ P=zz^*,\ Q=I-P$ for the vector in Lemma 1. The difference $K-QKQ=PK+QKP$ has trace norm at most $2\|Kz\|_F$. Indeed, each rank-one term has singular value equal to the product of its vector lengths, and the trace norm triangle inequality here follows also by testing against the maximizing self-adjoint contraction for the sum and applying Cauchy-Schwarz to each term.

Testing on the two orthogonal blocks separately gives
$$
\|K\pm hD\|_*\ge|\langle z,(K\pm hD)z\rangle|
                 +\|Q(K\pm hD)Q\|_* .
$$
Use the direct sum of the two maximizing signs in the variational formula. Adding the two inequalities gives at least $2h|\langle z,Dz\rangle|+2\|QKQ\|_*$ by the triangle inequality. Subtract $2\|K\|_*$ and apply Lemma 1. $\square$

## 2. Discrete selector

Set $s=\max(1,\delta),\ \tau=\delta/s,\ N=2^{\lceil\log_2 n\rceil},\ M=2^{\lceil\log_2(8n^3)\rceil}$ and $h=\tau/(2MN)$. Define $H_j=A/s+jhX$, $0\le j\le M+1$. All have norm at most 2. Obtain consistent cached estimates $V_j$ of $F(H_j)$ to absolute error $h/64$. Write $D_j=V_{j+1}-V_j$ for $0\le j\le M$.

1. Start with $(l,r)=(0,M)$.
2. While $r-l>1$, set $m=(l+r)/2$. If $D_m-D_{m-1}<h/2$, return index $m$. Otherwise if $2D_m\le D_l+D_r$, set $r=m$. Else set $l=m$.
3. Return index $r$. For returned index $j$, output $E=jX/(2MN)$.

**Proof.** The initial endpoint difference is at most $(2n^3+1/16)h$ by Lipschitz continuity and four evaluation errors. Each refinement keeps at most half the previous difference, since the two candidate differences add exactly to it. This argument even allows nonconvex noisy data. After $\log_2 M$ refinements the difference is at most $(2n^3+1/16)h/M<h/2$. Thus on either exit the true centered difference is less than $h/2+4h/64<h$. Equation (3) gives $g>h/4$. Since $j\le M,\ \|E\|_2\le1/2$ and $sH_j=A+\delta E$, the original gap exceeds $\delta/(8MN)>\delta/(256n^4)$. There are $O(\log n)$ evaluations. Comparisons in the implementation use a common grid. The optional shortcut can be skipped or use a lower approximation to $h$ at least $3h/4$, since the terminal difference is below $3h/8$. $\square$

## 3. Precision convention and a quadratic spectral oracle

Take $q=2^{-p}$ with $p=\lceil\log_2(2^{14}N^5/h)\rceil=O(L)$. Increasing $p$ by a constant is harmless. In particular $q\le 2^{-16}$, $n\le q^{-1}$, and $n^2q\le 2^{-14}$. For each query, use a real symmetric tridiagonal matrix $T$ with diagonal and off-diagonal magnitudes rounded to multiples of $q$, each with error at most $2q$. A diagonal unitary makes the off-diagonals real nonnegative by choosing phases successively, restarting at zero edges. This leaves $X$ invariant. The norm error is at most $6q$ by the maximum absolute row sum bound, so $\|T\|<3$.

The eigenvalue change in any norm error $e$ is at most $e$ in each ordered position. Indeed, the $k$-th eigenvalue in increasing order is the minimum over $k$-planes of the largest unit Rayleigh quotient on that plane. The first $k$ eigenvectors attain this value and every such plane meets the span of eigenvectors $k,\ldots,n$. Each quotient changes by at most $e$. The same argument bounds every principal submatrix norm by the full norm. Sorting estimates with individual errors at most $e$ preserves the bound, by counting how many estimates lie below or above each true value plus or minus $e$.

For scaled real input, one may take a dyadic lower bound for $\tau$ within a factor two for choosing $p$, and approximate the scaled components and $\tau$ to $q/16$. The ramp coefficient is at most 1, and the magnitude of an off-diagonal changes by at most the Euclidean error in its two components. Flooring the resulting entries on the $q$ grid therefore suffices. The scale of $\tau$ may be found by doubling precision until its size is resolved. For the shortcut use a downward estimate of $h$ as in Section 2. The script uses exact rational conversion and integer square roots. The complexity counts start from normalized input access, or add the cost of reading and scaling longer input. No exact equality test on arbitrary real data is needed.

It suffices for either oracle to estimate the ordered eigenvalues of $H_j$ within $100 n^2 q$, since (2) then has error at most $200n^4q<h/64$.

**Rounded inertia bisection.** For a query $x$ on the grid, form pivots starting with $a_1-x$, then
$$
p_i=a_i-x-q\left\lfloor b_{i-1}^2/(q p_{i-1})\right\rfloor .
$$
After every step, including the first, replace zero by $q$. Here $a_i,b_i$ denote the entries of $T$. These are the exact nonzero elimination pivots of $T-xI$ with a real diagonal error of size at most $2q$ per entry, as seen by inserting each local rounding error into the corresponding diagonal. Completing squares in successive coordinates gives an invertible congruence to the diagonal of pivots. The largest dimension of a negative definite subspace is invariant under invertible changes of variables and equals the number of negative eigenvalues by diagonalization. So the count is exact for a matrix within $2q$ of $T$.

For the $k$-th eigenvalue (one-based), bisect $[-4,4]$ until width $q$, moving the lower endpoint to $x$ if the count is below $k$, and the upper endpoint otherwise. The true eigenvalue of $T$ stays between the lower endpoint minus $2q$ and the upper endpoint plus $2q$ by the preceding perturbation bound, independently of any nonmonotonicity in the counts. Returning the lower endpoint gives error at most $3q$ for $T$, hence $9q$ overall. Each pivot has modulus at least $q$ and at most $8+9/q+2q$, so integer grid arithmetic takes $O(p)$ bits per operand. There are $O(n^2p)$ operations per evaluation and $O(n^2p^3\log n)$ bit operations in total with schoolbook division. On a real RAM, integer quotient on these bounded numbers can alternatively be found with $O(p)$ arithmetic comparisons and additions by binary expansion.

## 4. A nearly linear fixed-point oracle

The following construction trades large precision constants for a straightforward error proof. All returned poles and boundary rows use grid $q$. Intermediate root coordinates use $q^{16}$. No stability of individual eigenvectors across recursive calls is assumed.

### 4.1. Fast Cauchy sums

For at most $n$ distinct sorted sites $d_i\in[-4,4]$ on grid $q$, weights $w_i$ on grid $q^2$ of modulus at most 64, and $k=1,2$, we need
$$
R_k(x)=\sum_i w_i/(x-d_i)^k
$$
at non-site points $x\in[-8,8]$ on grid $q^{16}$. For $m$ sites, preprocessing uses $O(mp^2)$ operations and each query $O(p^2)$ operations on $O(p)$-bit integers, with error at most $q^{14}$.

**Construction and proof.** Bisect the half-open interval $[-8,8)$ into dyadic boxes, dropping empty children and stopping at boxes with at most $p$ sites. The depth is at most $p+4$ by spacing. A box with center $c$, radius $r$, and $|x-c|\ge3r$ can be treated as far. Use direct summation for leaves, far evaluation for other far boxes, and visit the children otherwise. Each level has at most four near centers because their spacing is $2r$. Thus at most eight children need examination on the next level. Iteration with an explicit stack also works.

For a far box use $P=64p$ terms
$$
\frac{1}{(x-c)^k}\sum_{\ell=0}^{P-1}
  a_{\ell,k}\left(\frac{r}{x-c}\right)^\ell
  \sum_{i\text{ in box}}w_i\left(\frac{d_i-c}{r}\right)^\ell,
 \qquad a_{\ell,1}=1,\quad a_{\ell,2}=\ell+1 .
$$
This follows from the geometric series and its square, by counting the $\ell+1$ pairs summing to $\ell$. The combined truncation error over all far boxes is at most
$64n q^{-32}\cdot 4(P+1)3^{-P}$, since $|x-c|\ge q^{16}$ and $\sum_{\ell\ge P}(\ell+1)3^{-\ell}\le4(P+1)3^{-P}$. Here every internal radius is at least $q/2$.

Let $u=q^{80}$. Starting from each weight, multiply successively by the exact ratio $(d_i-c)/r$, flooring after each multiplication to grid $u$. Integer sums and the factors $a_{\ell,k}$ are exact. Each power term before the factor incurs error at most $\ell u$, since the ratio has modulus at most one. Horner evaluation with the exact ratio $r/(x-c)$ rounds down after each multiplication to grid $u$. Finally divide by $(x-c)^k$ and floor again to grid $u$. A box of size $m'$ contributes at most
$$
(m' P^3+P)u q^{-32}+u
$$
of rounding error, by summing termwise errors and using $|r/(x-c)|\le1$. There are at most $n$ nonempty boxes used per query and their site sets are disjoint. Direct terms are floored individually to $q^{20}$, summed exactly together with the other box outputs, and the total is floored to $q^{16}$. The full error is bounded by
$$
256n q^{-32}(P+1)3^{-P}
 + n(P^3+P+1)q^{48}+nq^{20}+q^{16}<q^{14}.
$$
Indeed $n\le q^{-1}, P+1\le q^{-1}$ for $p\ge16$, and $3^{-P}\le q^{64}$. All multiplications and divisions above use integer numerators and denominators of $O(p)$ bits, since the grids are fixed powers of $q$, all sums have at most $n$ sites or $P$ terms, and each reciprocal is bounded by $q^{-16}$. The code forms moments lazily and caches them. Each site participates in $O(p)$ boxes of $O(p)$ terms each. A query visits $O(p)$ boxes, spending $O(p)$ operations per visited box, including leaves. This proves the bounds. For worst-case constant-time access one can store moments directly at the tree nodes.

### 4.2. One arrowhead

Suppose an exact real symmetric arrowhead in the order (center, poles) is
$$
B=\begin{pmatrix}a&v^T\\v&\operatorname{diag}(d_i)\end{pmatrix},
 \qquad \|B\|_2\le4,\quad d_{i+1}-d_i\ge q,\quad |v_i|\ge q ,
$$
with all entries on grid $q$. Its eigenvalues are the roots of
$$
f(x)=a-x+\sum_i v_i^2/(x-d_i),\qquad
 y(x)=\big(1,(v_i/(x-d_i))_i\big)^T .
$$
Direct multiplication proves $By(x)=xy(x)$ at a root. There is one root in each interval between consecutive poles, including the two outer intervals truncated at $-8,8$. Indeed $f'\le-1$, the pole limits have opposite signs across each interval, and at $-8,8$ the signs are positive and negative respectively from the displayed formula. There are as many roots as the dimension, so the normalized vectors give an orthogonal matrix $U$.

Every root $\lambda$ is at distance at least $q^4$ from every pole. If its nearest distance $t$ is below $q/2$ at pole $i$, then
$$
q^2/t\le |v_i|^2/t
 \le 8+2\|v\|^2/q\le40/q .
$$
Thus $t\ge q^3/40\ge q^4$. The case $t\ge q/2$ is immediate.

Bisect each interval on grid $q^{16}$, using the lower grid midpoint, until the width is at most $q^{14}$. Evaluate $f$ with Section 4.1 and stop at once if the computed modulus is at most $2q^{14}$. Otherwise its sign is correct. The final midpoint $x$ satisfies $|x-\lambda|\le3q^{14}$ by the mean value theorem or the bracket width. Every queried midpoint in the loop is strictly interior. A final midpoint is also away from every pole by the distance bound. The loop takes $O(p)$ steps. Return the root floored to grid $q$, within $2q$ of the exact root.

For each of at most two supplied real rows $b^T$ on grid $q$ of Euclidean norm at most 2, approximate
$$
b^T y(x)/\|y(x)\| =
 \frac{b_0+\sum_i b_i v_i/(x-d_i)}
      {\sqrt{1+\sum_i v_i^2/(x-d_i)^2}} .
$$
Use Section 4.1 for both sums and floor the square root to $q^{16}$ by integer square root. The weights have modulus at most 16. The length error is at most $2q^{14}$ by the difference of squares and the true length being at least 1. The computed length is at least $1/2$. Since the true numerator is at most twice the true length in modulus, the ratio error is at most $10q^{14}$. Also
$$
\|y(x)-y(\lambda)\|\le
  2\|v\||x-\lambda|q^{-8}\le24q^6 .
$$
Normalizing vectors of lengths at least one increases this bound by at most a factor two, by adding and subtracting one vector divided by the other length and using the reverse triangle inequality. Taking the row inner product costs another factor two. After flooring to $q$, the total component error relative to $b^TU$ is at most $q+10q^{14}+96q^6<2q$. The secular sums, length and two row sums require only four trees. On an arrowhead of order $m$, this costs $O(mp^3)$ word operations including bisection. Integer square root on $O(p)$-bit numbers takes $O(p)$ comparisons and multiplications by binary search.

### 4.3. Backward error across the tree

Split each contiguous block at its middle coordinate, with left and right children excluding that coordinate. A singleton returns its entry and two rows $[1]$. For each block of size $m$, the output is a diagonal $\widehat\Lambda$ and approximations to the first and last rows of some orthogonal matrix $V$. We prove inductively
$$
\|T_{\rm block}-V\widehat\Lambda V^T\|_2\le 50m^2q,
 \qquad
 \text{each boundary row error in Euclidean norm}\le 2m^{3/2}q.       \tag{4}
$$
The two rows can coincide for a singleton.

In the child bases, the center couples to the last row of the left child and the first row of the right child, multiplied by their respective incident edges. Use the approximate rows in those products, floor to grid $q$ and replace each zero by $q$. Sort the child poles together, permuting all related row and coupling data consistently. Add $i q$ to sorted pole $i$ with indices starting at zero. These pole and coupling changes are internal to the oracle. They work even when the input has disconnected blocks and exactly repeated eigenvalues.

Let $r\le m/2$ be the largest child size. In the exact child bases the diagonal-block error is at most $50r^2 q$. The shifts cost at most $mq$. The coupling vector error is at most $12 r^{3/2}q+2\sqrt m q$ by (4), the two edge magnitudes being below 3, and componentwise rounding. The symmetric matrix formed by this vector and its transpose off the center has norm equal to the vector length, by restricting to its span and the center. Thus before solving, the error is at most
$$
(50r^2+m+12r^{3/2}+2\sqrt m)q .
$$
This is below $50m^2q-2q$ for $m\ge2$ by $r\le m/2$. In particular the arrowhead norm is below $3+50n^2q<4$, as required in Section 4.2. Its exact eigenbasis composed with the child bases and permutation defines $V$. Flooring the approximate roots adds at most $2q$, proving the matrix bound.

For each outer row, take the appropriate embedded approximate child row or the center coordinate if that endpoint is the center. The row has norm at most $1+2r^{3/2}q<2$. Multiplication by the exact arrowhead eigenbasis preserves the inherited row error. Section 4.2 adds at most $2\sqrt m q$ in Euclidean norm. More explicitly, following a boundary down a branch adds at most $2q$ times the sum of square roots of its nonsingleton sizes, at most $2m^{3/2}q$ since there are at most $m$ sizes each at most $m$. This proves (4). In particular the root eigenvalues have total ordered error at most $50n^2q+6q<100n^2q$. The bases in (4) are conceptual. No eigenvector closeness for two different matrices has been asserted.

The sum of block sizes per level is at most $n$, and the number of levels is $O(\log n)$. Including sorting and all selector queries costs $O(np^3\log^2 n)\subseteq O(nL^5)$ word operations. With bounded integer multiplication and division costing $O(p^2)$ bit operations this gives $O(nL^7)$ bit operations in the usual random-access bit-cost model, including addressing. On a real RAM one can simulate the bounded integer quotients by $O(p)$ arithmetic operations each, still giving $O(nL^6)$ arithmetic operations. These bounds concern the construction alone. The following independent exact checks are deliberately more expensive.

## 5. A one-parameter probability bound

For any Hermitian tridiagonal $A$, without a norm restriction, and $t$ uniform on $[0,\delta/n]$, the same certificate implies
$$
\Pr\{\operatorname{gap}(A+tX)\le\epsilon\}
 \le \min(1,8 n^4\epsilon/\delta).
$$
Indeed put $f(t)=F(A+tX)$, $b=\delta/n$, $h=4\epsilon>0$. The nonnegative centered difference is at least $4\epsilon$ on the bad set by (3). Its integral over $[0,b]$ is
$$
\int_0^h [f(b+u)-f(b-h+u)-f(u)+f(-h+u)]\,du\le 2n^3 h^2
$$
by translating the four integrals and using the Lipschitz bound. Divide by $4\epsilon b$. The zero-threshold case follows by decreasing positive thresholds. Thus one scalar random variable already suffices for this particular tail bound. The deterministic selector needs no random samples.

## 6. Reproduction and adversarial checks

Run with Python 3.9 or later and the standard library only.

~~~sh
python3 -B verify.py
~~~

Both optimized modes are rejected. The script implements both oracles and the same selector. Its seeded pseudorandom numbers are used only for a test input. The large constants in the accelerated oracle make the short Sturm implementation preferable on these small examples. The default tree uses direct leaves at these sizes. Separate tests force far boxes and compare the two Cauchy kernels against exact rational sums, including mixed signs and points within one fine grid unit of a pole.

The independent checker works on the original rational data plus the returned perturbation. It clears denominators, splits at every zero edge, and uses the determinants of leading minors at trial point $x$,
$$
D_0=1,\quad D_1=a_1-x,\quad
 D_k=(a_k-x)D_{k-1}-|b_{k-1}|^2D_{k-2}.
$$
Expansion along the last row gives this recurrence. Within an irreducible block consecutive zeros are impossible by backward substitution. When no determinant vanishes, pivots are successive determinant ratios by elimination, so sign variations count eigenvalues strictly below $x$. Interior zeros have neighbors of opposite sign and their omission agrees with the count just to the left. For a terminal zero of a block of length $m$, $D_{m-1}\ne0$. Near $x$ the last Schur complement equals
$D_m(t)/D_{m-1}(t)=a_m-t-w^*(T_{m-1}-tI)^{-1}w$
with $w$ the coupling column. Its derivative is $-1-\|(T_{m-1}-tI)^{-1}w\|^2<0$, by differentiating the inverse identity. Hence the last pivot just to the left is positive and omitting the terminal zero gives the strict count. A singleton has the same property directly. Taking a sufficiently close left point avoids all finitely many determinant roots. Counts add across blocks.

The row sum bound follows by looking at a largest-modulus coordinate of an eigenvector. The checker uses it to start outside the spectrum, bisects with strict counts, preserves multiplicities, and subtracts each interval's upper endpoint from the next lower endpoint. It compares all resulting lower bounds to (1) with exact rational arithmetic. Decimal output is for display only. In the two localization examples it also certifies an upper bound on the initial gap by subtracting a lower endpoint from the next upper endpoint.

* The 27-dimensional Wilkinson matrix has diagonal $|i|/16$ for $i=-13,\ldots,13$, edges $1/16$, and initial gap below $1.41\cdot10^{-21}$. Both implementations certify a final gap above $2.29\cdot10^{-5}$ at $\delta=2^{-12}$.
* The double well has an initial gap below $4.01\cdot10^{-28}$. Tiny edges $2^{-180}$ in a different test round all the way to zero internally. The checker retains their original exact values.
* The zero matrix, exactly repeated disconnected blocks and a 48-dimensional cluster example test multiplicity. Toeplitz and complex Hermitian examples test distributed eigenvectors. A diagonal ramp of opposite sign produces an exact multiple eigenvalue at the first midpoint, forcing a search away from the collision. The suite also includes seeded data, $n=2$, and $\delta>1$.

## 7. Scope and limits

The gap estimate is homogeneous in the budget for every positive $\delta$. For unnormalized $A$ one may replace $s$ by $\max(\delta,R)$ for any positive upper bound $R\ge\|A\|$, with precision depending on $1+\log_2(n\max(1,R/\delta))$. The single power $c=4$ is asserted only in the normalized small-budget range. For example $A=0$ gives a maximum possible gap of $2\delta/(n-1)$ by packing, ruling out any exponent greater than one uniformly for unbounded $\delta$. We do not obtain a universal $c=1$ guarantee.

Simultaneous permutations to disjoint paths are allowed by ordering those paths and undoing the permutation on the output. For bandwidth two, multiplication can move a strict upper entry below the diagonal, invalidating the key norm comparison. In fact for $n=3$, $H=vv^T$, $v=(1,0,-1)^T/\sqrt2$, the kernel is spanned by $e_2$ and $(e_1+e_3)/\sqrt2$. The compression of $X$ to this kernel equals $2I$. The remaining eigenspace is one-dimensional, so the compression of $K_X$ to the zero eigenspace of $K_H$ is zero, contradicting Lemma 1 if extended to this matrix. To see the compression claim, use the basis $u_i u_j^T$ with equal eigenvalues. On each equal-eigenvalue block the compressed operator is the difference of the two scalar actions, and terms between different blocks vanish by orthogonality. There is no asserted general banded or dense extension and no solution of the nonnormal Problem 3.1 here.

The fixed-point proof concerns a prescribed integer algorithm. It gives no guarantee for naive hardware floating-point secular solves. The exact Sturm checker is independent of the complexity claim and uses larger integers. Numerical tests exercise the construction and cannot establish novelty or replace the proof.
