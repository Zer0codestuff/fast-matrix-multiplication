# Deterministic Schur at the multiplication rate under pseudospectral confinement

26 December 2026. Research note against FMM commit 37b3147cbb75887fc89a6f1c329c72a9fae6513e.

## 1. Statement

Let $A$ be a complex contraction of order $n\ge1$, $0<e<1/2$,
$H=2^{\lceil\log_2(2^{20}n/e)\rceil}$, and $K=2^b$ with
$50\log_2 H\le b\le H$. Allow any specified $b$ polynomial in $\log H$ in that range.
Use the repo's short exact integer matrix multiplication model with exponent $a>2$,
including the elementary Strassen choice. Bit work below hides powers of $b$.
Longer input reading and initial rounding cost extra. The accuracy parameter
can equivalently be specified by the integer $\log_2 H$. Use $2^{20}n/H$
as the output tolerance in that case, since it is at most $e$ and defines
the same $H$. Store input components to
absolute error at most $K^{-50000}$ and charge this error to the final result.
For Section 7.1 the direct chart selection probes only $|z|\le2$, so this
rounding is absorbed in Section 3's block errors. Its theoretical promise
and spectral arguments always refer to the unrounded pencil.

**Confinement promise.** Outside a union of at most $n$ open disks of radius
$H^{-40}$, $zI-A$ is invertible with inverse norm at most $K$.
None of the disks, roots, multiplicities or subspaces is supplied.

**Theorem.** Deterministically compute dyadic $Q,T$ with $T$ literally upper
triangular and $\Vert Q^*Q-I\Vert,\Vert A-QTQ^*\Vert\le e$ in
$\widetilde O(n^a)$ bit work and $O(b)$ bits per real component under this promise.
There is an analogous QZ result in Section 7. A checked fast attempt with fallback
retains the unconditional $\widetilde O(n^{a+1})$ bound of the supplied result.
Section 8 gives an obstruction to obtaining the promise by a short menu of
regularizers, including globally continuous input-dependent branches.

Examples include **every polynomially conditioned diagonalizable matrix, without
an eigenvalue gap**, and similarity transforms of direct sums of arbitrary
contractions of polylogarithmic order with quasipolynomial similarity condition,
for suitable $b$. Indeed for a block of size $s$ on $|z|\le 2$, the product of
singular values is at least $H^{-40s}$ away from its roots and each is at most 3.
Multiply the inverse bound by the similarity condition. For $|z|>2$ use the
geometric series on the original contraction. For fixed block size and polynomial
conditioning, logarithmic words suffice. The algorithm need not know the similarity.
A long nilpotent shift violates the restriction for polylogarithmic $b$ at
fixed $e$ and large $n$, by the test vector of Section 8.

The point is to find safe contours without testing a linear number of empty-gap
candidates, and to triangularize an entire unresolved cluster at once. The proof
uses a regularized log determinant even on circles through defective eigenvalues.
The same cyclic elimination supplies the projectors and a terminal Lyapunov metric.
A multiplicity split need never be balanced. Geometric subdivision has logarithmic
depth even if all the eigenvalues follow one branch.

## 2. Context and credited primitives

The following primary comparisons are version-specific. None of their random
guarantees is invoked in the proof.

* [Demmel, Dumitriu and Holtz, v3, 28 Aug 2007](https://arxiv.org/abs/math/0612264v3),
  Sections 4 and 6, give stable QR and discuss generalized Schur at
  $O(n^{\omega+\eta})$ arithmetic work for fixed positive slack. Their splitting
  argument uses randomization and assumptions on successful divisions. Stable QR
  alone does not provide deterministic finite-bit contour selection.
* [Banks, Garza-Vargas, Kulkarni and Srivastava, v5, 20 Jul 2022](https://arxiv.org/abs/1912.08805v5)
  give randomized backward diagonalization with high probability in
  $O(T_{\rm MM}(n)\log^2(n/e))$ operations with $O(\log^4(n/e)\log n)$ precision.
* [Schneider, v1, 29 Sep 2023](https://arxiv.org/pdf/2310.00193v1)
  gives a mixed stability bound for $p$ implicit squarings by QR and multiplication
  with $O(\log(1/\epsilon)+\log\mu(n)+(p-1)\log\kappa_{\rm IRS})$ bits under
  its accuracy and conditioning hypotheses. The revised
  [Demmel, Dumitriu and Schneider, v4, 20 Jan 2026](https://arxiv.org/pdf/2310.00193v4),
  Corollary A.2, gives randomized exact-arithmetic approximate QZ for arbitrary
  contractions in $O(T_{\rm MM}(n)\log^2(n/e))$ operations with high probability.
  Their [pencil diagonalization paper, v5, 25 Sep 2024](https://arxiv.org/pdf/2306.03700v5)
  gives that exact-arithmetic order for simultaneous backward diagonalization.
* [Colbrook, v2, 1 Dec 2026](https://arxiv.org/pdf/2611.28614v2), Theorem 1.1
  and Section 6, gives deterministic perturbation and an exact eigensystem of the
  perturbed matrix in cubic times polylogarithmic real-field operations and
  comparisons, including packed long integers. [Colbrook, v1, 23 Nov 2026](https://arxiv.org/abs/2611.29923v1)
  gives randomized backward Schur in $O(n^3\log^2(n/(ep)))$ arithmetic work
  on every execution and $O(\log(n/(ep)))$ mantissa bits at failure probability
  at most $p$. See also [Simons workshop, v3, 21 Aug 2026](https://arxiv.org/html/2602.05394v3),
  Problems 3.1 and 3.3. We do not obtain unrestricted deterministic shattering.
* At the pinned revision, the [sibling general complex note](../general-complex-and-definite-pencil-diagonalization/README.md) achieves the randomized
  short-word rate. The [supplied nonnormal proof](../deterministic-logarithmic-precision-nonnormal-schur-and-qz/PROOF.md)
  gives deterministic reverse implicit squaring and sequential deflation. We use
  its Sections 2.1 and 2.2 for elementary orthogonal elimination and well-conditioned
  inversion, and its full theorem only as optional fallback. The approach below
  uses classical cyclic reduction, determinant factorization, circle averages
  and a Stein equation. No priority claim is made for those devices or for the
  absence of another solution.

We also use the [local deterministic Hermitian theorem](../deterministic-logarithmic-precision-hermitian-eigendecomposition/PROOF.md)
and [logarithmic precision argument](../deterministic-logarithmic-precision-hermitian-eigendecomposition/LINEAR-PRECISION.md)
Sections A and B. Here is the precise interface and why it suffices. For Hermitian
matrices of norm $K^{O(1)}$, get a real diagonal and a basis within $K^{-c}$ of
a unitary representing the input to additive $K^{-c}$ for any fixed $c$, in
$\widetilde O(k^a)$ bit work on order $k$ at $O(b)$ bits. Scale by powers of two.
The local proof uses cubic sign iteration $(3x-x^3)/2$ on the unit interval
in absolute value. It grows positive values below $1/2$ by at least $11/8$,
then squares the error up to a factor $3/2$. Rounded errors grow at most by
a constant per step over $O(b)$ steps. Buffered trace counts choose empty
intervals by the halving argument in Section 4 below. For an orthogonal projector
with principal halves $A_1,A_2$ and upper off-diagonal $C$, the identity
$A_1 C=C(I-A_2)$ makes the selected halves $A_1>t,A_2>1-t$ mutually
orthogonal after projection, with squared minimum singular value at least $1/3$
for $1/3<t<2/3$. They span since a missed range vector lies in both low parts,
where the cross term also vanishes and the Rayleigh quotient is at most $2/3$.
Recursively extract these two frames, then normalize their projected union by
the inverse square root on a fixed positive interval. Each child resets to the
exact half-threshold projector of its stored input. The inverse-polynomial
threshold gap loss is additive at each node, and frame errors grow by a constant
per coordinate halving as in (A2) there. Thus $O(b)$ bits suffice. Hermitian
spectral splits then use the stored local input as reference and charge the
discarded off-diagonal norm additively. Median spectral splits in LINEAR-PRECISION.md give $O(\log k)$ levels
(and geometric interval subdivision to width $K^{-O(1)}$ also fits $O(b)$ levels). All operations reduce to the stated
integer products and elementary scalar arithmetic. Coordinate recursion has
two half-size children and spectral levels have total dimension at most $k$,
so there is no need for exponent slack beyond the admitted product cost.

For clarity, an input $D$ with $K^{-c}I\preceq D\preceq K^c I$ can thus be
inverted or have $\log\det D$ computed to any fixed inverse power of $K$.
An additive error $v<K^{-c}/2$ changes the inverse by at most $2K^{2c}v$
and the log determinant by at most $2k K^c v$ by the min-max principle.
Sum scalar logs after binary scaling to $[1,2]$ using the odd power series
for $2\operatorname{atanh}((x-1)/(x+1))$, with argument at most $1/3$.
This also computes $\log 2$. All rounding is to absolute grids $K^{-C}$,
using sufficiently large fixed $C$. A rounded product costs at most $2ku$
in norm at step $u$ on square inputs. For $b$ larger than $\log H$, one can
split integer words into short limbs and multiply all limb pairs, costing
only polynomial overhead in $b$. Exact scalar accumulations have $O(b)$ bits.


## 3. A compressed circle computation

Let $X$ be of order $k\le n$, norm at most $K^2$, put $M=K^{1024}$, and
$F(z)=I-zX$. We need the following means over $z^M=1$.

1. With $t=K^{-4}$, compute the mean of
   $\frac12\log\det(F^*F+t^2I)$.
2. With $t=0$ and $\Vert F(z)^{-1}\Vert\le K^3$ on the grid, compute the means
   of $F^{-1}$ and $F^{-1}F^{-*}$, where $F^{-*}=(F^{-1})^*$.

Each is computable to error $K^{-100}$ with $\widetilde O(k^a)$ bit work
and $O(b)$ bits. To prove this take the symbolic cyclic shift $(Su)_j=u_{j+1}$
modulo $M$, $L=I-S\otimes X$, and $D=L^*L+t^2 I$. Fourier vectors
$(1,z,\ldots,z^{M-1})^t/\sqrt M$ diagonalize the shift by the finite
geometric series. The determinant statistic is $(2M)^{-1}\log\det D$.
In case 2 take block zero of the solutions to $D Y=L^* E_0$ and
$D Y=E_0$, respectively, where $E_0$ injects a block at zero. This uses
$(L^*L)^{-1}L^*=L^{-1}$. No Fourier matrix is computed.

Eliminate odd sites at once. For cycle length at least four the diagonal
block is a common $J$ and the forward and backward blocks are $C,C^*$.
The new diagonal and forward blocks are
```math
 J-CJ^{-1}C^*-C^*J^{-1}C,\qquad -CJ^{-1}C .
```
When two neighbors coincide, **add** the two directed couplings. Reduce the
right hand side at even site $i$ by subtracting
$CJ^{-1}Y_{i+1}+C^*J^{-1}Y_{i-1}$ with $Y$ here denoting the old right
hand side. Its support stays in sites 0 and 1, since initially $L^*E_0$
is supported there. Add the eliminated site count times $\log\det J$ to
the log determinant in case 1. At length two solve or take the log determinant
of the explicit final system. All identities follow by block Gaussian
elimination. The number of stages is $1024b$, each using constantly many
order-$k$ products and Section 2 calls. The determinant weights after dividing
by $2M$ sum to at most one if the last log determinant is counted once.

Here is a stability detail important for linear precision. The spectrum
of $D$ lies in $[K^{-8},K^6]$. Every principal Schur complement has the
same bounds by minimizing the positive quadratic form over eliminated
coordinates. Compute each update on the actual stored data to error
$K^{-200}$ per block, enforcing Hermitian symmetry. Each rounded update is
exact elimination with an additive perturbation on **surviving sites only**
of norm at most $4K^{-200}$ by the row and column block sums. Pull these
errors back by addition on those same sites of the original system, since
such changes commute with eliminating the other sites. The identical argument
applies to the right hand sides. Thus the original operator and right hand
side have total perturbation below $K^{-190}$, all pivots remain within
$[K^{-9},K^7]$, and reduced right hand sides have norm below $K^{25}$ by
the one-shot Schur formula $Y_s-D_{se}D_{ee}^{-1}Y_e$ on the perturbed
original. This closes the induction and permits the local update tolerance
by a fixed extra power of $K$. Previous pivots are unchanged by later
perturbations. The normalized log determinant changes by at most
$k K^9 K^{-190}$ and the solution by less than $K^{-150}$ by the inverse
identity. Local log and last solve errors still leave the claimed margin.
The huge cycle does not incur either huge storage or a product of pivot
condition numbers. Rounding $X$ to $K^{-220}$ before forming the blocks
fits the same ledger.

## 4. Finding a cut without a separation oracle

Suppose a stored diagonal block $B$ of norm below two has
$\Vert(wI-B)^{-1}\Vert\le 2K$ outside the original exceptional disks.
This will be maintained globally. Choose center $c=-4$ or $-4i$.
For $2\le r\le6$ let $X=(B-cI)/r$ and let $\lambda_j$ be the eigenvalues
of $B$ with algebraic multiplicity. Estimate
```math
 U(r)=\sum_j\log\max(r,|\lambda_j-c|)
```
by $k\log r$ plus the regularized mean of Section 3. The absolute error
is below $H^{-25}$, including on an eigenvalue. Here are details.

Set $v_j=(\lambda_j-c)/r$ with $1/3\le |v_j|\le3$.
For each factor remove a nearest angular node to $1/v_j$. Over the other
nodes its sum of log moduli differs from $(M-1)\log\max(1,|v_j|)$ by
at most $\log(4M)$. Indeed divide out the maximum and, if necessary,
conjugate the phase to replace the modulus by its reciprocal. The remaining
product in modulus equals $|\sum_{\ell=0}^{M-1}w^\ell|$, with $|w|\le1$
and $|\arg w|\le\pi/M$ after rotating the removed node to one. This is
at most $M$. If $|w|^M\le1/2$ it is at least $1/4$ by the geometric quotient.
Otherwise rotate by the middle phase. All terms have nonnegative real part
and the central half contribute at least $1/(2\sqrt2)$ each. This also
covers a zero at the removed node.

Mark all removed nodes and all nodes where $c+r/z$ is in an exceptional
disk. Their fraction is at most $n(4H^{-40}+4/M)$ by chord length
(two points in one disk have chord at most $2H^{-40}$, and $r\ge2$).
At every unmarked node, $\Vert F^{-1}\Vert\le12K$ and regularization changes
the log modulus by at most $72 k K^{-6}$ from $\log(1+x)\le x$.
At marked nodes every regularized log singular value lies between
$-4\log K$ and $\log 5$. Every nonremoved scalar factor has modulus
between $1/(3M)$ and 4 by angular spacing and the chord identity
$|1-\rho e^{i\theta}|^2=(1-\rho)^2+4\rho\sin^2(\theta/2)$.
Consequently the error is bounded by
```math
 72 k K^{-6}+2k\log(4M)/M+
 20kn(4H^{-40}+4/M)\log(4M)+2K^{-99}< H^{-25}.
```
Here $b\le H$. This argument uses no conditioning of individual roots.

For $g=H^{-12}$ take the secant between $r-g$ and $r+g$, dividing by
$\log(r+g)-\log(r-g)$. Its integer-rounded value lies between the number
of radial coordinates $\le r-g$ and the number $< r+g$.
Indeed each summand as a function of $\log r$ has slopes zero and one,
and the denominator exceeds $g/4$, so errors including scalar division
are below $1/10$ before rounding. We query only interior radii with both
endpoints in $[2,6]$. The logarithms and the final quotient are taken to absolute
error $K^{-100}$ on their stored operands. Dividing by a quantity above
$g/4$ loses only a fixed power of $H$, also for the denominator error
since the unperturbed numerator is at most $k$ times that denominator.

To split a radial interval of length $l>h=H^{-4}$, start in its middle
half. Maintain a closed interval with an integer upper bound $m$ on the
number of coordinates in it, initially $k$. Take the subintervals
$[1/8,2/8]$ and $[6/8,7/8]$ of each current interval. For each such
$[s,t]$ subtract the rounded count at $s-g$ from that at $t+g$.
This difference is at least the population of $[s,t]$ and at most
the population in $[s-2g,t+2g]$. Their enlargements
are disjoint and internal. Pick the smaller upper count, which is at
most $\lfloor m/2\rfloor$. After at most $\lceil\log_2(n+1)\rceil$ steps
one has a certified empty interval of length at least $h/(16n^3)>100g$.
Use its midpoint. This cut is separated by at least $50g$ from all
current radial eigenvalues. All endpoints are short dyadics.

Finally, any point farther than $2nH^{-40}$ from the block spectrum has
resolvent norm at most $2K$. Indeed each connected component of the disk
union has diameter at most $2nH^{-40}$. A component containing that point
cannot contain a pole. Apply the scalar maximum principle to each unit
bilinear form of the inverse on it. For these rational functions the
principle follows immediately by expanding at a hypothetical interior
maximum and choosing the argument of a small step to increase the modulus
using the first nonconstant Taylor term. This is why a cut can be used
even if it passes through an exceptional disk of a different block.


## 5. Splitting and inherited bounds

Apply Section 3, case 2 to $X=(B-cI)/r$ at the chosen cut. Throughout
$1-g/4\le |z|\le 1+g/4$, $c+r/z$ is within $3g$ radially of the cut
and $\Vert F(z)^{-1}\Vert\le 24K$. For the Laurent series of this inverse the
coefficient of index $j$ has norm at most $24K\exp(-g|j|/8)$ by taking
Fourier means on the outer circle for $j\ge0$ and the inner for $j<0$.
This elementary use of Laurent expansions follows by partial fractions
of each rational entry and the geometric series and its derivatives,
uniformly convergent on the indicated circles. The grid retains exactly
indices divisible by $M$, hence the nonconstant terms cost below $K^{-110}$.

To identify the constant term as the spectral projector $P$ onto the inside
space, factor the characteristic polynomial into inside and outside parts.
The two corresponding kernels are a direct sum by Bezout and
Cayley-Hamilton (the latter follows by comparing coefficients of the
adjugate identity). On the inside part $(I-zX)^{-1}$ has only nonnegative
powers with constant identity, and on the outside part it is regular at
infinity with value zero. No Jordan basis bound is used. Thus the mean gives
$P$ within $2K^{-100}$ and $\Vert P\Vert\le24K$. All nonzero singular values
of $P$ are at least one, since it is identity on its range. Diagonalize
the computed product approximating $PP^*$ by Section 2 to error $K^{-95}$
and order eigenvalues above $1/2$ first. The exact comparison unitary $W$
of the returned basis has first-space orthogonal projector within $K^{-90}$
of the true range projector. Indeed the represented Hermitian matrix is
within $K^{-93}$ of $PP^*$, preserving rank across the cut by min-max.
Project the large-eigenvalue equation onto the true nullspace and divide
by the large diagonal, bounded below by $1/2$. For the other direction
apply the same argument to the true positive eigenspace against the small
computed eigenspace, using the computed small norm at most $K^{-93}$.
This bounds the difference by $5K^{-93}$. The rank-zero and full cases
can use the identity. Invariance now gives
$\Vert\operatorname{bottomleft}(W^* B W)\Vert<4K^{-90}$ by inserting the true
range projector on both sides. Compute both diagonal children and the
upper cross block by rounded conjugation, masking the lower cross block.
The whole update is within $K^{-80}$ of $W^* B W$.

For an exact local comparison replace $W$ by a unitary $W_0$ aligned
with the true subspace, at distance at most $10K^{-90}$.
Project each group onto the correct space and multiply by the inverse
square root of its Gram matrix. Its Gram defect is at most $K^{-180}$
by the squared projection loss. The two exact diagonal blocks of
$W_0^* B W_0$ have precisely the two prescribed spectra. Each stored
child differs from its corresponding block by less than $K^{-79}$.
Their exact inverses off the parent's exceptional disks are bounded by
$2K$ because they are diagonal blocks of an upper triangular block
inverse. By Section 4's maximum principle applied to these exact children,
every stored eigenvalue is within $2nH^{-40}$ of a corresponding exact
child **spectrum**. Otherwise the inverse bound and geometric series
exclude that eigenvalue. No matching claim is needed.

For the global invariant start with $A$ rounded to error $K^{-100}$.
Conceptually conjugate the entire matrix by the block diagonal comparison
unitaries $W$ at each level, leaving all older cross blocks transformed
exactly. Insert the actual stored child matrices, with masked lower blocks.
After $j$ levels this represents a unitary conjugate of $A$ plus an error
of norm at most $K^{-100}+jK^{-80}$. Thus the full inverse outside the
original disks has norm below $2K$ and so does every diagonal block
inverse. This proves the induction without multiplying condition numbers.
This conceptual full matrix need not be updated numerically at every split.

Start both distance intervals at $[2,6]$, containing all distances for
the rounded input since its norm is below two. Split each coordinate in
turn until its width is at most $h$. Keep the corresponding half for each
child and enlarge **both** its distance intervals by $2nH^{-40}$ per
side, clipping to $[2,6]$. The preceding spectral inclusion proves
containment. A chosen coordinate shrinks to at most $3/4$ of its old
width plus $4nH^{-40}$. First finish the $-4$ coordinate, then the $-4i$
coordinate. Each takes at most $20\log_2 H$ levels by the geometric series,
so both final widths are below $2h$ and the global invariant holds.
Zero-dimensional children are dropped. A scalar may terminate immediately.

## 6. Triangularizing a whole cluster

For two eigenvalues $u,v$ in a final block the differences of their squared
distances to the two centers form the vector
$8(u-v)+( |u|^2-|v|^2)(1,1)$, identifying the plane with $\mathbb R^2$.
Its norm is at least $(8-4\sqrt2)|u-v|$ and at most $24\sqrt2 h$.
Take $d$ equal to the block trace divided by its order to within $h$.
Then every eigenvalue is within $20h$ of $d$. Put $s=H^{-2}$ and
$X=(B-dI)/s$. For $|z|\le2$, $I-zX$ is invertible. On $|z|=1,2$ its
inverse has norm at most $2K$ by Section 4 at $d+s/z$. Its power series
has coefficients $X^j$ with $\Vert X^j\Vert\le2K\,2^{-j}$ by the same coefficient
argument on radius two. In particular
```math
 G=\sum_{j\ge0}X^j(X^*)^j,\quad I\preceq G\preceq 6K^2 I,\qquad
 XGX^*=G-I .
```
This is the continuous circle mean of $F^{-1}F^{-*}$. The grid mean
differs by less than $32K^2 2^{-M}$ by summing pairs of indices differing
by a nonzero multiple of $M$. Section 3 and Hermitian diagonalization give
an exact comparison unitary $W$ and **decreasing** positive diagonal $D$
with $\Vert WDW^*-G\Vert\le K^{-90}$ and stored basis within $K^{-90}$ of $W$.
Thus $\frac12G\preceq WDW^*\preceq2G$. For $Y=W^*XW$ we have
$YDY^*\preceq4D$. Its $i$-th diagonal implies $|Y_{ij}|\le2$ for
$j\le i$, regardless of ties. The strictly lower part of $W^*BW$ therefore
has Frobenius norm at most $2ks$. Round the transform to error $K^{-80}$
and mask. This costs at most $2ns+\sqrt n K^{-80}$ per terminal block
in operator norm. A single level of disjoint terminal blocks pays the maximum.
This step permits arbitrarily large repeated clusters and no prescribed
ordering among their roots.

Assemble from the leaves upwards. Return a rounded product of the local
basis with the block diagonal of child bases. Keep the two triangular child
answers and conjugate the stored cross block by the child bases on its left
and right respectively. No previously refilled lower entry is needed.
Each product has error below $K^{-90}$ on stored operands. At depth $D_0$
the basis distance from the comparison product is at most
$4(D_0+1)K^{-90}$, by one-step expansion and the maximum over disjoint
children. With $D_0\le 40\log_2 H$, each cross update differs from the
exact comparison conjugation on its stored cross block by at most
$30(D_0+1)K^{-90}$. Thus the final represented residual, including
replacement of the comparison basis at output, is below
$2ns+100(D_0+1)^2\sqrt n K^{-79}$ and the Gram error below
$20(D_0+1)K^{-90}$. Both are below $e/(10n)$, leaving room even for a
Frobenius certificate. All blocks per level have total order at most $n$.
Section 3 costs polynomially many in $b$ short products per query.
The number of queries per node is $O(\log(n+1))$. This proves Section 1.

## 7. Pencils, checks and fallback

For arbitrary contractions $A,B$ take $\alpha=H^{-2}$. Deterministically
form $B'$ within $4\alpha$ of $B$ with $\sigma_{\min}(B')\ge\alpha$.
Use the local Hermitian SVD corollary (Hermitian dilation, main proof
Section 3) to error $\alpha^3$, replace singular values below $2\alpha$
by $2\alpha$, reconstruct and round to error $\alpha^3$. The near-unitary
factors have singular values between $1-2\alpha^3$ and $1+2\alpha^3$.
This gives both bounds by multiplication and the triangle inequality,
including for zero input. Compute a stored contraction
$C\approx (\alpha/2)(B')^{-1}A$ to norm error $K^{-100}$ by normal
equations and Section 2. Use the theorem with tolerance $e'=H^{-6}$
and its own $H',K'$ **if confinement holds for this stored $C$**.
One can also skip the repair when an inverse bound $1/\alpha$ for $B$
is given, or reverse the pencil first. The promise concerns this chart.
It is not automatic even for regular pencils.

Given $C\approx VTV^*$ form $B' V\approx UR$ by full QR with precisely
upper triangular $R$ to errors below $H^{-15}$, both Gram defects of
$U$ below $H^{-15}$. To be explicit, use the supplied nonnormal Section 2.1
on the first half columns to clear their bottom, then QR the two diagonal
blocks recursively and transform the cross block. For even splitting
use ceiling half first so the row/column ratio is at most two.
The comparison errors add by the block maximum plus a constant times
the local error per level for unitary products and cross transforms as
in Section 6. Masking costs at most a factor $\sqrt n$ in the Frobenius
estimate. Taking all local errors below $H^{-30}$ suffices. The two
half-size calls at every node preserve the order of work.

Return bases $U,V$ and upper factors $(2/\alpha)RT,R$, rounding the
first product to norm error $H^{-12}$ and enforcing zeros. Indeed
$\Vert T\Vert\le2$, $\Vert B'\Vert\le2$, and the residuals are bounded by
```math
 (2/\alpha)(2K^{-100}+2e'+4H^{-15})+H^{-12},
 \qquad 4\alpha+2e'+2H^{-15}
```
respectively. This includes the $\Vert VV^*-I\Vert$ error in the second product.
Both are below $e/(10n)$. A zero pencil is included since $C$ can be
taken zero. A singular pencil needs no special canonical-form convention.

Run the fast attempt with these fixed loop and word bounds, returning failure
on invalid pivots, shapes, bounds or failed output checks. Test the literal
triangular masks and exact squared Frobenius defects against $e^2$ using
unrounded short numerator products. The theorem's margins imply acceptance
under the promise. On failure the supplied sequential algorithm applies
to the original input, including a singular pencil. This wrapper gives
unconditional correctness without assuming a cheap promise tester.


### 7.1. Intrinsic sufficient condition, including infinite eigenvalues

A stronger version avoids assuming a known well-conditioned chart. For
$|z|\le H^{1500}$ suppose $\Vert(A-zB)^{-1}\Vert\le K$ except in at most $n$
open disks of radius $H^{-2000}$. Take $b$ as above. This implies regularity
but allows either or both coefficient matrices to be singular. There is
a deterministic QZ algorithm with the same fast cost and $O(b)$ bits.
The large fixed constants keep the change of scale transparent.

First choose $c\in[1,2]$ separated in radius from every finite root by
$50g$, with the Section 4 search. Here use
$F(z)=A-rzB$ in the regularized determinant at $1\le r\le2$. Section 3
is unchanged with diagonal $A^*A+r^2 B^*B+t^2I$ and coupling $-rA^*B$.
For detail, factor
```math
 \det(A-wB)=a_0\prod_{j=1}^d
 \frac{w-\lambda_j}{\max(1,|\lambda_j|)} .
```
The mean approximates $\log|a_0|+\sum_j \log(\max(r,|\lambda_j|)/
\max(1,|\lambda_j|))$ to $H^{-25}$. To check the only new issue,
$|a_0|\ge (3K)^{-n}$ by a good point on the unit circle. A point on
that circle at distance at least $1/(10n)$ from all roots exists by the
chord bound, and every normalized factor there is at least $1/(20n)$
(split at root modulus two), giving $|a_0|\le(40n)^n$. Thus the constant
log term at discarded nodes costs at most $2n\log K$ per node.
For each factor divide by its maximum radial scale as in Section 4.
A normalized smaller-to-larger radius ratio below $1/2$ bounds the
remaining modulus below by $1/2$, otherwise use the same angular estimate.
A zero root gives a constant modulus on the circle. The previous error
estimate, even doubled, is below $H^{-25}$. The secant cancels the
unknown constant. If $d=0$ every secant count is zero. At the selected
radius the disk component argument gives $\Vert(A-cB)^{-1}\Vert\le K$.

Set $R=A-cB$, $\delta=H^{-16}$ and $X=\delta R^{-1}B$. Its norm is at
most $K$, and every eigenvalue has modulus at most $H^{-4}$ by the
determinant identity below or is zero. For $w\ne0$,
```math
 (wI-X)^{-1}=w^{-1}(A-(c+\delta/w)B)^{-1}R .
```
For $|w|\ge H^{-1200}$ the argument on the right has modulus below
$H^{1500}$, and the bound there gives at most $3H^{1200}K$.
We may discard any original exceptional component without a pole in the
region actually visited by this formula if it has no pole in the whole
component, by the maximum principle. Every component intersecting the
visited region lies far inside the promised outer circle. Each remaining
component is within $2nH^{-2000}$ of a finite root and at distance at
least $g$ from $c$. The map $z\mapsto\delta/(z-c)$ sends it within
$2nH^{-2000}\delta/g^2$ of the corresponding transformed root. Thus
$n+1$ disks of radius $H^{-1200}$ suffice, including one at zero. If
there are $n$ finite roots and no infinite ones we may keep the extra disk
because all estimates in Sections 4 and 5 hold with $2n$ disks and component
diameter $4nH^{-40}$, enlarging the interval buffers accordingly.

Use Sections 3 through 6 on $X$ with $e'=H^{-24}$,
$H'=2^{\lceil\log_2(2^{20}n/e')\rceil}\le H^{25}$, $K'=K^{100}$,
rounding its formation to $(K')^{-110}$. These scales meet the hypotheses
on the bit parameter and disk radii. The following details justify the
larger input norm. The spectrum starts inside the unit disk, and the
global inverse argument keeps the spectra of all stored blocks inside
radius two. Indeed outside the exceptional disks an inverse survives,
and on any pole-free exceptional component the same holds by the maximum
principle applied to the original inverse. Distances, determinant ratios
in Section 4 and the trace-center argument use only this spectral bound.
The regularized log singular values on marked nodes now have upper bound
$3\log K'$ rather than $\log 5$, covered by the same estimate.
The norm of the transformed matrix and each block is below $2K\le
(K')^{1/20}$. In the local cross-block estimates, alignment, conjugation
and assembly this replaces each input norm factor two by $2K$.
In particular $4K(K')^{-90}<(K')^{-89}$, so all $-80$ and $-79$
thresholds still hold with base $K'$. In the final assembly allow
$100(D_0+1)^2\sqrt n (K')^{-77}$ for roundoff, which absorbs the extra
factor. The terminal lower-triangle estimate is unchanged since it follows
from the Gramian. Section 3 still has $\Vert X_{\rm local}\Vert\le(K')^2$.
All input and inverse errors can be reduced to the stated fixed powers by
Section 2. This proves the claimed extension.

Given $X\approx VTV^*$ form $RV\approx UJ$ by full QR as above to
Gram and product errors $(K')^{-10}$, scaling $R$ by a constant if needed.
Return upper factors $J+c\delta^{-1}JT,\delta^{-1}JT$ for $A,B$.
Indeed $B=\delta^{-1}RX$ and $A=R+cB$. Since $\Vert T\Vert\le 3K$,
the $B$ error is at most $\delta^{-1}(3e'+6K(K')^{-10})$ before
rounding, and the $A$ error is at most twice this plus $3e'+2(K')^{-10}$.
Round both products to $(K')^{-10}$. These leave the required margins.
This chart procedure and the previous repair procedure may both be tried
before fallback, with checks on the actual inputs.

## 8. A restricted lower bound for deterministic menus

Here is a separate obstruction. Fix a positive integer $L\ge2$ and $mL\le n$.
Consider $m$ globally continuous candidate perturbations $E_i(A),D_i(A)$
on the complex operator unit ball, each of norm at most $\rho$, where
$2\rho\sqrt m\le1/4$. Permit arbitrary selection among these candidates,
even after examining their exact spectra. Put $B_0=I/2$. For one common
input $A$ of norm at most $1/2$, every candidate pencil
$(A+E_i,B_0+D_i)$ has, on its own $L$-dimensional coordinate space,
exactly the chain
```math
 (A+E_i)x=(B_0+D_i)Jx,\qquad J=\tfrac12 J_L(0)
```
where the nilpotent shift has superdiagonal ones before scaling.
For ordinary matrices use $B_0=I,D_i=0$, with input norm at most $3/4$.
Consequently throughout $|z|\le1/4$,
```math
 \sigma_{\min}(A+E_i-z(B_0+D_i))\le 2^{L-1}|z|^L .
```
Indeed use the normalized vector proportional to
$(1,2z,\ldots,(2z)^{L-1})$. The same bound holds with an added operator
error $v$ if the evaluated pencil there has extra error at most $v$.

To prove simultaneous planting take disjoint coordinate spaces with
projections $P_i$. Define a continuous self-map
```math
 \Phi(A)=\sum_i ((B_0+D_i(A))J_i-E_i(A)P_i)
```
where $J_i$ acts only on its own space. The unperturbed part has norm
$\Vert B_0\Vert/2$, and the remainder is at most $(3/2)\rho\sqrt m$ by Cauchy-Schwarz.
A fixed point is the desired matrix. For completeness enclose the real
coordinate ball in a simplex and precompose $\Phi$ with radial clipping
$Y/\max(1,\Vert Y\Vert)$. In each iterated barycentric subdivision label a
nonfixed vertex by an index where its barycentric coordinate strictly
exceeds the image coordinate. This label is on its face. A fully labeled
small simplex exists by parity: count incidences with facets using all
but the last label. Boundary occurrences are odd by induction on the
opposite face starting at a point, interior occurrences count twice,
and only a fully labeled simplex contributes an odd number. Mesh tends
to zero since barycenters of nested faces in dimension $d$ differ by
at most $d/(d+1)$ times the diameter. A converging subsequence of these
simplices yields all coordinate inequalities weakly, hence equality,
and the fixed point lies in the ball.

For **oblivious** menus the bound holds even at constant $\rho\le1/8$
when $3mL\le n$. Choose the spaces in order, orthogonal to earlier ones,
also requiring $E_i x$ orthogonal to every earlier $E_j$ image and $D_i x$
orthogonal to every earlier $D_j$ image. These impose at most $3(i-1)L$
linear conditions. The two perturbation sums now have norms at most
$\rho$ and $\rho/2$ by orthogonality. Use the same formula once.
For ordinary matrices only two sets of conditions are needed. This is
unrelated to a restriction on rank or sparsity of the perturbations.

For example take $e=1/(16n)$, $\rho\le e$, $b$ as in Section 1,
and $L=\lceil(b+5)/(\log_2 H-1)\rceil+2$. The full disk of radius $H^{-1}$
has smallest singular value below $1/(8K)$ for every candidate since
$2^{L-1}H^{-L}<2^{-b-3}$.
That disk cannot be covered by $n$ disks of radius $H^{-40}$ even
on its real diameter. Thus a menu guaranteeing Section 1's confinement
for all inputs must have more than $\lfloor n/L\rfloor$ branches whenever
that number is positive. For $b=O(\log H)$ this is a linear lower bound,
and for fixed polylogarithmic $b$ it is linear up to logarithms. For
the pencil version it also violates the intrinsic Section 7.1 promise.
Even without confinement, an exact isolated simple spectrum is impossible
on all these candidates since each chart contains a nontrivial Jordan chain.

The order $L$ here matches the elementary precision dependence for
isolated blocks up to constants. At distance $r$ from all roots of an
$L$-dimensional contraction, for $|z|\le2$ the least singular value
is at least $r^L/3^{L-1}$ by the product argument. The half-shift gives
an upper bound $2^{L-1}r^L$ at distance $r\le1/4$. Thus at an inverse
polynomial radius the worst logarithmic condition cost of one such
block really is of order $L\log H$. This sharpness statement concerns
block precision, without asserting a matching menu upper bound.

There is also a tradeoff against **adaptive low-rank corrections**.
Allocate $q+1$ disjoint chains per candidate in one space of dimension
$(q+1)L$, requiring $m(q+1)L\le n$ for the continuous case. The planting
and norm arguments are unchanged. At each $z$ the $q+1$ normalized test
vectors have orthogonal supports. On their entire span the uncorrected
pencil has norm at most $2^{L-1}|z|^L$ by factoring out $B_0+D_i$ from
the orthogonal chain tails. Any extra correction of rank at most $q$
at that $z$ annihilates a unit vector in the span. It can depend arbitrarily
on the input and candidate and vary with $z$. In particular two additional
pencil perturbations whose ranks sum to at most $q$ cannot restore the
promise. Without any menu one can plant $\lfloor n/L\rfloor$ chains
directly, so a single adaptive perturbation may need rank
$\Omega(n/L)$ for confinement at the stated precision. This singular-value
argument uses no Jordan classification theorem. Classical rank effects
on exact chains are a separate topic, see
[Behrndt et al., v2, 31 Mar 2015](https://arxiv.org/abs/1403.7758v2)
for the sharp rank bound on differences of consecutive kernel increments.

**Exact rank threshold on the replicated example.** For the ordinary
matrix consisting of $p=\lfloor n/L\rfloor$ half-shifts and a zero
remainder, rank $p$ suffices and rank below $p$ fails even without a
norm restriction. Necessity follows from the span argument above.
For sufficiency add the bottom-left entry $e$ to each chain, leaving
the remainder unchanged. This costs norm exactly $e$ and rank $p$.
With $\beta=(2e)^{1/L}$ and $D=\operatorname{diag}(1,\beta,\ldots,\beta^{L-1})$,
the corrected chain satisfies $D^{-1}X D=(\beta/2)U$ with $U$ a cyclic
permutation. The full similarity has condition at most $1/(2e)$ even
including the remainder. The transformed matrix is normal, so outside
the $H^{-40}$ disks about its eigenvalues its original resolvent has norm
at most $H^{40}/(2e)<K$. This establishes the exact minimum rank for
confinement on this family. Repeated eigenvalues are allowed.

The obstruction is robust to total additional pencil error $1/(4K)$
on the indicated disk. For fixed menus of matrices (independent of input)
one can therefore round the planted input to $O(b)$ bits. The same holds
for input-dependent branches with a specified $K^{O(1)}$ Lipschitz bound
by rounding correspondingly finer. Mere continuity gives a real-input
statement without a uniform grid estimate. This result cannot exclude
discontinuous adaptive perturbations, joint computation across candidates,
direct triangularization or arbitrary algorithms. These are bounds on rank and menu
size. They do not give a bit complexity lower bound. The unrestricted deterministic near-cubic
finite-precision question remains open here.


## 9. Finite checks

In this directory run

```sh
python3 -IB verify.py
```

The standard-library replay rejects disabled assertions. It compares 16
rational block cyclic determinants and two right hand sides against
independent dense elimination, checks a nonorthogonal projector mean,
a hidden defective Stein metric, an invertible chart of a pair with both
coefficients singular, simultaneous planting in three dense candidates,
1,001 buffered searches on an eleven-point alphabet, a rank-one correction
and twelve cyclic wrap similarities. The searches enumerate all multisets
of size four on that alphabet. The remaining 14 secant checks use 130-digit
Decimal arithmetic at cycle length $2^{46}$, including an endpoint through
a defective root and a missing leading coefficient. They are numerical
checks without interval certification. The other checks use exact Fractions
or integers. All examples use real data. They test finite identities and
regressions, not the asymptotic proof, the grid constants, the external
Hermitian implementation or an end-to-end solver.

