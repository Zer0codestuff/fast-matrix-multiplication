# Strictly subcubic deterministic backward Schur and QZ

Research proof, 27 December 2026. This is a proposed result, without independent review. The reproducible finite checks have narrower scope.

## 1. Theorem

For arbitrary complex contractions $A,B$ of order $n$ and $0<e<1/2$, there are deterministic algorithms with the following guarantees in Euclidean operator norm.

* For Schur, return dyadic $Q,T$ with $T$ exactly upper triangular and both $\Vert Q^*Q-I\Vert,\Vert A-QTQ^*\Vert\le e$.
* For QZ, return dyadic $U,V,S,T$ with both triangular factors exactly upper triangular and all four errors $\Vert U^*U-I\Vert,\Vert V^*V-I\Vert,\Vert A-USV^*\Vert,\Vert B-UTV^*\Vert\le e$. The pencil may be singular, even identically zero.

The algorithms use $\log^{O(1)}(n/e)$ bits per real scalar including accumulators. Reading and initially rounding any longer input costs extra. A tilde hides powers of $\log(n/e)$. The tolerance may be rounded down to a power of two within a factor two.

**Bit work** is $\widetilde O(n^{2.702})$ using pre-2026 multiplication and $\widetilde O(n^{73/28+\eta})$ for each fixed $\eta>0$ using the 2026 tensor bounds. For example $2.608$ is admissible. No randomness, conditioning promise, separation oracle or unit-cost arithmetic on long integers is used.

Let $a,g$ be admitted exponents for short integer square multiplication and the product of shapes $k\times\lceil\sqrt k\rceil$ and $\lceil\sqrt k\rceil\times k$, including permutations of the three tensor dimensions. Set $x=a/(g+3/2)$ and $k=\lceil m^x\rceil$ at current order $m$. We use $2\le g$, $2<a\le g+1/2$, $0<x<1$ and $x(a+1)\le a$. Take rational parameters so the ceiling can be evaluated by integer powering and comparison on $O(L)$ bits. The general bound is

```math
 \widetilde O(n^{1+a-x}+n^{1+x(g+1/2)}).
```

[Alman et al. v2, Table 1](https://arxiv.org/pdf/2404.16349v2) give $2.371339,2.042776$. Use $a=2.37134,g=2.04278$, giving $1+a-x<2.701996$. [Amanov, van den Berg and Zuiddam](https://arxiv.org/abs/2610.30054) give $9/4,2$ over every field. Their bound for $\omega(1,b,1)$ is $2$ up to $1/2$ and $1+b+1/(4b)$ above it. Use positive rational slack on both exponents, tending to zero, giving $x\to9/14$. For example $a=2.25001,g=2.00001$ give $1+a-x<2.607152$. In particular we do not presume a polylogarithmic overhead at the infimum. For integer implementation fix sufficiently large constant bases over the rationals using strict exponent slack, with even powers for the rectangular outer dimension. Fixed bilinear tensor algorithms recurse to padded powers of the base. Clear constant denominators per level, accumulating only $O(\log n)$ extra bits from constant coefficient growth and constant fan-in per level. Divide exactly at output. Tensor permutation gives the other shapes. Equivalently a fixed number field costs a constant factor by expansion in its basis. Bilinearization or interpolation to obtain fixed rank algorithms from arithmetic or border bounds uses the slack before fixing bases. These are asymptotic bounds with impractical constants.

### Comparison and proof structure

[Simons workshop v3, Problem 3.1](https://arxiv.org/pdf/2602.05394v3) asks for a perturbation with polynomial eigenbasis condition number divided by minimum gap. We do **not** solve that shattering problem. [Colbrook v2](https://arxiv.org/pdf/2611.28614v2) obtains deterministic shattering and an eigensystem in cubic times polylogarithmic exact real-field work, including packed long integers. [Colbrook on Schur](https://arxiv.org/abs/2611.29923) obtains randomized cubic times logarithms work with logarithmic mantissas. We use more bits per scalar. [BGVKS](https://arxiv.org/abs/1912.08805) give randomized nearly multiplication-time backward diagonalization at polylogarithmic precision. [Demmel, Dumitriu and Schneider v4, Corollary A.2](https://arxiv.org/pdf/2310.00193v4) give randomized exact-arithmetic approximate QZ for arbitrary pencils at nearly multiplication time. I found no matching deterministic finite-bit result in the sources checked. This is no priority guarantee.

This proof is self-contained and improves the repository's unconditional cubic bounds in [deterministic-cubic-polylog-precision-schur-and-qz](../deterministic-cubic-polylog-precision-schur-and-qz/README.md) and [deterministic-cubic-logn-log-precision-schur-and-qz](../deterministic-cubic-logn-log-precision-schur-and-qz/README.md) to strictly subcubic bit complexity. Two structural changes eliminate the cubic bottlenecks (sequential $m^2 k$ searches and $m k^5$ conditional integration at $x = 2/5$):

1. Select all directions inside a fixed $k$-dimensional compression. Descend by subtree sums of scalar forms, then recover the selected full vectors in one pass. This costs $\widetilde O(m^a+k^{a+1})$ even when $mk^2>m^a$.
2. Insert about the square root of the remaining rank in disjointly supported columns at once. Balance edge weights, then signs. A separate planar avoidance construction finishes the last polylogarithmically many columns. A balanced tree over insertions propagates the projectors and dual frames at cost $\widetilde O(m k^{g+1/2})$ without a long chain of interpolation errors. No Gaussian quadrature remains.

The local inputs to this proof are the following results in this repository:

* [deterministic-logarithmic-precision-nonnormal-schur-and-qz/PROOF.md](../deterministic-logarithmic-precision-nonnormal-schur-and-qz/PROOF.md), Section 2 for full orthogonal completion, and its $\widetilde O(n^{a+1})$ theorem as a baseline comparison.
* [deterministic-logarithmic-precision-hermitian-eigendecomposition/PROOF.md](../deterministic-logarithmic-precision-hermitian-eigendecomposition/PROOF.md) and [LINEAR-PRECISION.md](../deterministic-logarithmic-precision-hermitian-eigendecomposition/LINEAR-PRECISION.md) for the fast short-word Hermitian, SVD and projector primitives.
* [deterministic-confined-nonnormal-schur-and-qz/PROOF.md](../deterministic-confined-nonnormal-schur-and-qz/PROOF.md), Sections 2, 3, 5, 6, 7 for positive cyclic reduction, projector extraction, terminal Stein sorting and the QZ reduction. We specify the modifications below. Its Section 8 obstruction concerns globally continuous short menus. The choice of our spaces, columns and scalar branches depends discontinuously on the input. No claim is made that the resulting matrices have globally confined pseudospectra.

## 2. Arithmetic conventions

Write $L=\lceil\log_2(2^{100}n/e)\rceil$, $H=2^L$. Throughout, polynomial factors in $L$ are suppressed. All dense matrix orders in local estimates are at most a constant times $n$, apart from scalar polynomial arithmetic and the symbolic cyclic systems. Complex arithmetic means pairs of dyadics. We will request errors $2^{-b}$ with $b$ a fixed polynomial in $L$. A product of stored matrices is an exact short integer product of numerators followed by rounding. At step $u$ on each component it costs at most $4nu$ in norm for orders up to $2n$, or the same bound times a fixed constant for larger constant multiples. $L$ can throughout be increased by a sufficiently large fixed offset to absorb the finitely many asymptotic comparisons of constants or fixed polynomials in $L$ with exponentials. Dot product numerators need twice the entry width plus $\lceil\log_2(2n)\rceil+O(1)$ bits. Limb splitting is allowed with polynomial overhead in $L$. Scalar division, square roots, logs, trig and exponentials on the ranges used below use bisection, binary scaling and Taylor series. For example reduce arguments of trig to a bounded interval, use the alternating arctangent series at $1/5,1/239$ for Machin's formula, and truncate $e^{-x}$ to zero for real $x>2b$ when targeting $2^{-b}$. For $0\le x\le 2b$ use $20(b+1)$ terms or more with $10(b+1)$ guard bits. For complex analytic estimates only real parameter values are evaluated numerically.

Here and below inversions with norm and inverse norm at most $2^b$ use the local Hermitian primitive on normal equations. A perturbation $v<2^{-b-1}$ of a matrix changes its inverse by at most $2^{2b+1}v$. A singular value threshold may always have a factor-two buffer. The primitive returns an exact comparison unitary within the requested tolerance of the stored basis and a represented matrix within that tolerance of the input. Thus we can work with an exact SVD of a nearby matrix. For positive square roots and inverse square roots on $[2^{-b},2^b]$ one can use the same diagonalization. In the two eigenbases the divided differences are bounded by $2^{2b+2}$, so the Frobenius error obeys that multiplier. Scaling and increasing the requested bits by a constant factor plus $O(L)$ suffices. Use the $\widetilde O(d^a)$ bound for dense solves, comparison SVDs and QR at order $d$. In particular the SVD interface follows from the Hermitian dilation with a buffered positive cut above the requested negligible scale. On the exact positive space the two coordinate projections are isometries after multiplication by $\sqrt2$. Splitting an accurate frame into halves and completing their ranges independently therefore gives the comparison left and right bases, as in Section 4 of the local Hermitian proof. For QR on a thin input pad to square and retain the original column order.

For use in the cost and guard estimates, interpolation on an interval uses Chebyshev roots and the discrete cosine coefficient sums. For degree $d$ the interpolation operator has sup norm at most $2(d+1)$ by the cosine expansion. On a complex disk about the midpoint of radius twice the interval length, a bound $2^b$ gives error below $2^{-p}$ with $d=10(b+p+10)^2$, by truncating the Taylor series then interpolating. Uniform polynomial error can be checked using coefficient sums or values at $10(d+1)^2$ equally spaced points and Markov's inequality. For complex coefficients apply the real inequality after a constant rotation at the extremal derivative. Arithmetic with these polynomials, including conversion to powers on the rescaled interval, has coefficient growth at most $2^{O(d^2)}$ per conversion by the three-term recurrence. Products, integration and evaluation have polynomial cost in the degree and bit budget.

## 3. A reusable circle solver

The following data structure is used only on positive trigonometric polynomials of degree one,

```math
 D(z)=J+zC+\bar z C^*,\qquad 2^{-b}I\preceq D(z)\preceq2^bI,\qquad |z|=1 ,
```

of order $m$, with $b\ge L$. Allow accuracy $2^{-p}$, $p\ge b$, with both parameters polynomial in $L$.

1. In $\widetilde O(m^a)$ work build a partition into $\widetilde O(m)$ arcs, with polynomial degree in $b+p$, on which the inverse has uniform interpolation error $2^{-p}$. The same data allow the sum of its values over the interpolation nodes (one unit of weight per node) in $\widetilde O(m^a)$ work.
2. After preprocessing, evaluate one scalar bilinear form at all the nodes in $\widetilde O(m^2)$ work, or $r$ forms in $\widetilde O(m^2 r)$ work. The query vectors have norm at most one. Forming all $r$ by $r$ compressions also costs at most $\widetilde O(m^2 r)$ for $r\le O(m)$.

### 3.1. From positive symbols to a contraction

Let $B_j$ be the Laurent coefficients of $D^{-1}$. On an annulus of width $2^{-4b}$ the inverse has norm at most $2^{b+1}$ by the inverse identity, so its coefficients decay at least as fast as $2^{b+1}\exp(-2^{-4b-1}|j|)$. Compute $B_0,B_1$ by the cyclic elimination in Section 3 of the confined proof, using a power-of-two grid of size at least $2^{10(b+p)}$ and solving for a delta source. For the nearest neighbor take a source one site from zero. Eliminating the first odd sites sends it to the two adjacent surviving sites, one of which is zero. This two-site support is preserved on the compressed cycles, so the final solve gives the desired block at zero. At length two add coincident couplings. Alternatively, for these solves a simple error budget suffices. For $q$ cycles of halving, every exact surviving inverse has norm at most $2^b$ and surviving matrix norm at most $2^b$. Reduced right sides equal the surviving matrix times the restriction of the original solution, hence have norm at most $2^{2b}$. A step uses a fixed number of products, sums and a principal pivot inverse. While perturbations stay below $2^{-2b-10}$, its absolute error multiplier is at most $2^{100(b+1)}$ by the inverse identity. Local tolerances $2^{-1000(q+1)(b+p+1)}$ suffice by induction. Take the smallest permitted power of two, so $q=O(b+p)$. When more precise initial constants are requested below, apply this paragraph with the increased precision parameter first, without changing the later tree parameters. Use the Fourier sign giving the coefficient of $z$. The bounds of that proof follow directly since a principal Schur complement inherits the two spectral bounds, and local additive errors in surviving blocks pull back by addition. Grid aliasing is below $2^{-2p}$ (increase $p$ for guards).

The bi-infinite Laurent operator with symbol $D$ is positive with the same bounds by Fourier transformation. Its inverse blocks are $B_{i-j}$. Separating indices at zero, the two open halves have no direct coupling in the operator. Solving on the positive half for sources at nonpositive sites shows that $B_{j+\ell}=B_j B_0^{-1} B_\ell$ for $j,\ell\ge0$, by comparing the solution with given value at zero to the solution from a zero-site source. The half-line solve is unique by coercivity. Thus $T=B_0^{-1/2}B_1 B_0^{-1/2}$ satisfies

```math
 D(z)^{-1}=B_0^{1/2}\big[(I-zT)^{-1}+(I-zT)^{-*}-I\big] B_0^{1/2}.
```

The two-site compression of the inverse has spectrum in $[2^{-b},2^b]$. Conjugate both coordinates by $B_0^{-1/2}$ to see $\Vert T\Vert \le1-2^{-2b}$. Approximate these constants to $2^{-100(b+p)}$ or better. The stored contraction still has deficit at least $2^{-2b-1}$, and the substitution error is below $2^{-2p}$ by the inverse identity. In the tree use the stored $T$ as exact.

### 3.2. Elimination by angle

Put $N(s)=I-e^{2\pi i s}T$, $0\le s\le1$. For a dyadic interval of length $h$ with midpoint $c$, keep a Schur complement on the active row and column coordinates, using separate constant unitary bases. Set $D_0=10(b+p+10)$ and $K=10^7D_0$. At the midpoint take an SVD of this complement and eliminate the singular directions above $Kh$. A rounded SVD can use a matrix within $2^{-20D_0}$ of the exact complement. Thus the eliminated block at the midpoint has inverse norm at most $2/(Kh)$ and the two cross blocks have norm at most $2^{-19D_0}$. Recurse on the two halves if any directions remain. The root has no eliminations. Empty children are omitted. For the analytic comparisons use the exact comparison rotations, frozen on their entire interval.

Here are details ensuring the test stays at scale $h$. In bases ordered eliminated then active write the full matrix as $(E,F;G,J')$. The right and left maps lifting the active variables through the elimination are $(-E^{-1}F;I)$ and $(-GE^{-1},I)$. Initially their norms are one. On the disk $|s-c|\le 2h$ the derivative of $N$ is at most 50 when $h\le1/16$, and for larger intervals no elimination occurs (the full norm at real centers is at most two). Descendant disks lie in parent disks. On a parent disk with both lift norms at most two the Schur derivative equals left lift times $N'$ times right lift, by differentiation. Hence the new pivot changes by at most $400h$ and its inverse stays below $3/(Kh)$ on the disk. Both new lifts multiply the preceding norms by at most $1+2000/K$, using the small midpoint cross blocks. The full eliminated inverse increases in norm by at most $12/(Kh)$ by the bordered inverse formula. Summing a geometric series gives a bound $24/(Kh)$ after this elimination. The lift norms stay below two through depth $D_0$. Indeed the inverse of any active Schur complement is a compression of the full inverse at real arguments, hence the active Schur complement has least singular value at least $2^{-2b-1}$. The tree finishes before this depth. This proves uniform analytic bounds on pivots, updates and lifts, also if some pivots have zero size.

The total dimension per level is $\widetilde O(m)$. After a split the number retained is at most the number of singular values of $N(c)$ below $2Kh$, by compression of the inverse and min-max. For $h\ge1/(4K)$ use the trivial bound. Otherwise let $R=(1-h)e^{2\pi i c}T$. The Poisson matrix

```math
 (I-R)^{-*}(I-R^*R)(I-R)^{-1}
 =2\Re (I-R)^{-1}-I
```

has trace at least the retained dimension divided by $9K^2h$, since $I-R^*R\succeq h I$ and the corresponding singular values of $I-R$ are at most $3Kh$. Over all equally spaced centers its average trace is at most $4m$, by the geometric series retaining multiples of $1/h$ and $(1-h)^{1/h}\le e^{-1}$ (here $e^{-1}$ denotes the exponential constant). Positivity permits any subset. This proves the dimension sum and bounds the total leaf count by $\widetilde O(m)$.

### 3.3. What is stored

Store the interpolated pivot inverses and local left and right lifts, with the rotations. No dense maps from each node back to the original order are necessary. The inverse at a point is the sum down its path of the embedded pivot inverses multiplied on each side by all preceding lifts. This is just the bordered inverse formula. For a vector, pass the right hand side down by the left lifts. Pass solutions back up by the right lifts and add the pivot solves. Pass *polynomials* on each interval, restricting them to children and adding degrees along a path. To avoid a dense vector at every leaf when returning, for scalar bilinear queries pass both arguments down and accumulate their scalar contributions. For $r$ inputs and outputs the forward passes cost $\widetilde O(\sum d^2 r)$ for local order $d$. Accumulating $r$ by $r$ contributions costs $\widetilde O(\sum d r^2)$, with $\sum d=\widetilde O(m)$. A single full-vector solve at one given point costs the sum of the squared orders along its path.

For the matrix sum, pass **moments** upwards. In node coordinates return the sums of the local inverse times each power of the rescaled argument up to the degree requested by the parent. The pivot contribution uses just scalar moments of descendant nodes. For the other term expand the two local lift polynomials and multiply child moments on both sides by their coefficients, converting parent argument to child argument by the affine formula. The request to a child increases degree by at most twice the local degree. At a leaf form the moments directly at the interpolation nodes. Rotations at the parent are applied once per resulting coefficient. This costs $\widetilde O(\sum d^a)$. The same operations work for the adjoint. Analytic interpolation of the *full* inverse on a leaf is valid by the eliminated inverse bound with no active variables. Interpolate the two terms separately, reflecting the analytic argument for the adjoint. The leaf sample degree can be $10(10D_0+p+10)^2$, independently of the higher internal degree below. The entire inverse of the stored contraction system is bounded by $2^{10D_0}$ on the leaf disk including the outer factors. The true inverse at real arguments differs by less than $2^{-2p}$, which still suffices after multiplication by the interpolation norm.

For specificity here is a grid ledger for this tree. Put $J_0=10^4(D_0+1)^4$, use target local interpolation error $2^{-J_0}$ and degree $10(10D_0+J_0)^2$. Use $2^{-(J_0+1)^{10}}$ for arithmetic and subroutine tolerances, tightening the initial constants of Section 3.1 to this accuracy if desired. Compute a child complement by evaluating the parent interpolant at the child nodes, applying the rotation and eliminating there, then interpolating. Midpoint tests use the same parent data. The true rotated Schur complements for the chosen rotations are bounded by $2^{10D_0}$ on their disks, by the lift bounds. Errors in one update including interpolation have multiplier below $2^{100D_0}$ by the inverse identity, the two products and the cosine norm bound, plus $2^{-J_0}$ truncation and $2^{-2J_0}$ arithmetic. Hence the actual midpoint tolerances hold by induction and all pointwise errors remain below $2^{-J_0/2}$ before the passes. The passes use products of depth $O(D_0)$ of maps bounded by $2^{10D_0}$ on real arguments, so the same tolerances suffice pointwise after summing at most $2^{O(D_0)}$ nodes. In coefficient arithmetic the degree is at most $100(D_0+1)(10D_0+J_0)^2$. An affine rescaling, product or moment conversion with that degree $q$ loses at most $100(q+1)^2+100D_0$ bits by the binomial theorem and coefficient bounds, per path level. This fits the displayed grid with room for accumulators. These comparisons use pointwise norms for approximation and coefficient bounds only for arithmetic errors. They do not iterate a polynomial increase of the bit request per level.

### 3.4. Subtree queries and simultaneous recovery

Let $U$ be a fixed $m$ by $k$ matrix of norm at most two (any fixed constant works by rescaling). Preprocess in $\widetilde O(m^a)$ so that for a specified subtree and any $k$-vector $v$ of norm at most two we can compute

```math
 U^*\sum_{s\ \mathrm{in\ subtree}} D(e^{2\pi i s})^{-1}U v
```

in $\widetilde O(k^2)$. The sum is over interpolation nodes of descendant leaves. This includes a single point by adding a final level of singleton children.

Pass both sets of $k$ arguments down as polynomials as in Section 3.3, including the two outer square roots. For local order $d$ the cost is $\widetilde O(d^a+d^{a-1}k)$ by square blocking. Store the resulting $d$ by $k$ maps and the upward local moments. At each node of order $d\ge k$, precontract the local pivot contribution with the maps on both sides to a polynomial of $k$ by $k$ matrices. Also contract the whole local subtree sum with the maps using its moments. This costs $\widetilde O(d^a)$ there. At smaller nodes leave the factors separate. The sum of orders over the tree is $\widetilde O(m)$, counting singleton duplication too.

A query adds the strict ancestors' pivot terms integrated against the scalar counting moments of the requested subtree, then the requested node's local sum. Convert scalar moments to each ancestor coordinate by the affine rule. For a small order evaluate each factored product on $v$ before applying the outer map, at cost $O(dk+d^2)$ per coefficient product. For a large one use the contracted matrix. Handle the adjoint by the same rule. Precompute $U^*B_0U$ for the constant term and multiply its action by the descendant count. All extra degrees and arithmetic are covered by Section 3.3 with polynomially enlarged guards. Indeed each operation is a sum of the same path products, now with at most two bounded outside maps. This also follows by using ten times the requested accuracy in bits internally.

Given at most $k$ chosen point and vector pairs, recover all full outputs $D(z_i)^{-1}Uv_i$ together in $\widetilde O(m^a)$. At a node with $q$ selected descendants, counted with multiplicity, operate on a $d$ by $q$ array. A polynomial matrix at differing points acts by one constant matrix product per coefficient and columnwise scalar powers. On descent pass right hand sides and save pivot solutions, then lift on ascent. Use the same procedure for the adjoint. The cost $\widetilde O(d^a+d^{a-1}q)$ sums as above. These search passes never materialize all compressed point matrices. For Section 6 we need all point compressions. Produce them at cost $\widetilde O(m^a+mk^2)$ by also contracting the pivot polynomials at orders $d<k$ in $O(d k^2)$ per coefficient product by elementary multiplication. Sum polynomial contributions along each leaf path at its points at cost $\widetilde O(k^2)$ per point. This improvement over $m^2k$ matters for the 2026 exponent.

## 4. Search in a fixed compression

At a cut let $F=A-(c+r z)I$, $|c|\le4$, $2\le r\le6$, $\Vert A\Vert<2$, $|z|=1$, and $t=2^{-b}$ with $L^{50}\le b\le L^{55}$. Put

```math
 C(z)=t^2(F^*F+t^2I)^{-1},\qquad G=\sum_i C(z_i).
```

Use Section 3 on the denominator with size parameter $4b$ and accuracy $2^{-200b}$. Its leaf interpolation nodes are the $z_i$. Both their total count and the interpolation norm are at most $H^{100}$ for large $L$. We have $0\preceq C\preceq I$, $\Vert FC\Vert\le t$ and $\Vert(I-C)y\Vert\le\Vert Fy\Vert/t$ by singular values. Compute a comparison diagonalization of $G$ at error below $2^{-100b}$ including the sum error, with stored basis as accurate as required in Section 6. Use threshold $H^{-1000}$.

If fewer than $k$ eigenvalues pass, let $S$ span the passing comparison directions. On $S^\perp$ the quadratic form of each $C(z_i)$ is at most $2H^{-1000}$ by positivity. Since $C^2\preceq C$, interpolation and taking adjoints bound $\Vert\Pi_{S^\perp} C(z)\Vert<1/100$ uniformly. Thus

```math
 \Vert Fy\Vert\le t/10,\quad\Vert y\Vert=1
 \quad\Longrightarrow\quad\Vert\Pi_{S^\perp}y\Vert<1/4. \tag{1}
```

Otherwise take $U$ the stored first $k$ passing columns, so $\Vert U\Vert\le2$ and $U^*GU\succeq H^{-1001}I$. Use Section 3.4. Maintain a square $k$ by $k$ matrix $X$, initially zero, of **compressed** columns and put

```math
 \delta=H^{-10000},\qquad W=(I+XX^*/\delta^2)^{-1}.
```

Stop with $\sigma_{\min}(X)\ge\delta/2$, allowing continuation only for $\sigma_{\min}(X)\le2\delta$, by testing at $\delta$ with a comparison SVD. On continuation $\Vert W\Vert\ge1/5$. For an approximately largest diagonal index of $W^2$ put $v=We_i$ using a stored approximation, both comparisons and vector errors below $2^{-10b}$. Then $1/(6\sqrt k)\le\Vert v\Vert\le 1+2^{-10b}$. At each branch **compare averages per descendant point** of $v^*U^*C Uv$, choosing the larger average. Scan the polylogarithmically many singleton children at the last level. The root sum is at least $H^{-1003}$, so some selected point has value at least $H^{-1200}$. The average drops by at most $2^{-10b}$ per level, including the final scan. In detail the initial average exceeds $H^{-1103}$, and there are only $O(b)$ levels. Counts are stored exactly.

Store $y=U^*C(z)Uv$ to $2^{-10b}$, and the point and actual query $v$. Then $\Vert y\Vert\le 10$ and $\Vert Wy\Vert\ge H^{-1300}$ by the $i$-th coordinate. Delete a column $X_j$ of ratio at least $1/(10k)$ in the determinant $\det(I+XX^*/\delta^2)$. Such a choice is possible since the ratios sum to

```math
 \sum_j(1-X_j^* W X_j/\delta^2)
 =\operatorname{tr}(I+X^*X/\delta^2)^{-1}\ge1/5.
```

Deletion increases the inverse in PSD order. Inserting $y$ multiplies the reduced determinant by at least $1+\Vert Wy\Vert^2/\delta^2$ since $W\succeq W^2$. Thus the gain exceeds two. The determinant is at most $(1+100k/\delta^2)^k$, so there are $O(kL)$ replacements. Recompute the small inverse and comparisons from the actual stored $X$ each time. This costs $\widetilde O(k^a)$ per step. The inverse identity and a fixed number of products on operands bounded by $H^{50000}$ give the stated errors with local tolerances $2^{-100b}$. No near-tie needs exact resolution.

Recover the final $k$ full columns $C(z)Uv$ simultaneously to $2^{-10b}$. Their stored matrix $Z$ satisfies $\Vert U^*Z-X\Vert\le 5k2^{-10b}$, hence $\sigma_{\min}(Z)\ge\delta/5$. For the diagonal shifts $\Lambda$ rounded to the same accuracy, $\Vert AZ-Z\Lambda\Vert\le 6\sqrt k t$. Full QR in this order gives a comparison unitary with first $k$ columns $Q_1$ and $Z\simeq Q_1 R$. Use the local full elimination after padding with zero columns and scaling, at residual and basis tolerance $2^{-10b}$. This replaces $Z$ by a matrix changing the last residual by at most $12\cdot2^{-10b}$ and $\Vert R^{-1}\Vert\le 6/\delta$. Since $R\Lambda R^{-1}$ is upper triangular, masking below the diagonal of the first $k$ columns of the conjugate costs at most $H^{60000}t$, including a $\sqrt m$ Frobenius factor. The other columns remain free. Repeat the search on $F^*$ with reversed orientation if needed. A batch for $A^*$ freezes the last $k$ rows after order reversal. In either case recurse on the remainder at the same cut. Total search work is $\widetilde O(m^a+k^{a+1})$.

## 5. Simultaneous transversality in blocks

Let $P$ be the curve of rank $r\le k$ orthogonal projectors in dimension $d\le2k$ constructed in Section 6. Include a second constant projector of the same rank. We construct one dyadic $d$ by $r$ matrix $V$ of norm at most $H^2$ such that everywhere, for both,

```math
 \sigma_{\min}(PV)\ge 2^{-L^{40}}. \tag{2}
```

All precision requests below are absolute. For the chosen prefix $Y$ of $j$ columns, write

```math
 G=Y^*PY,\quad W=PYG^{-1},\quad R=P-WY^*P,\quad
 h=r-j,\quad T=1+\Vert W\Vert_F^2=1+\operatorname{tr}G^{-1}.
```

Initially $W$ is empty and $R=P$. The projector $R$ has rank $h$. For an insertion $D$ of $p$ columns, define $J=D^*RD$, $E=RDJ^{-1}$. Block inversion gives

```math
 R'=R-ED^*R,\qquad W'=[W-ED^*W, E],
 \qquad T'=T+\operatorname{tr}J^{-1}
       +\Vert J^{-1/2}D^*W\Vert_F^2. \tag{3}
```

Indeed $E^*W=0$ and $E^*E=J^{-1}$. The formulas also apply to a concatenation of insertions. Section 5.4 supplies polynomial approximations of $R,W$ with uniform error below $2^{-L^{60}}$ on $\widetilde O(m)$ arcs, including the constant case. Degrees are fixed polynomials in $L$.

### 5.1. A deterministic sign rule

Here is the only concentration device used. There are at most $H^{20}$ real tests in one invocation. Each sum has the form $\sum_i a_i\epsilon_i$ where $\epsilon_i\in\{-1,1\}$ and $a_i$ depends only on earlier decisions. Supply a power of two $s$ for each test. Whenever $\sum_i a_i^2\le s^2$, the achieved absolute sum will be at most $100 Ls$. The cost apart from forming coefficients is polylogarithmic per **nonzero** coefficient and per test.

For each sign of each test start capital one. Before processing a term, stop that test permanently if the accumulated squared coefficients including the term would exceed $s^2$. Otherwise multiply the two capitals by $1\pm a_i\epsilon_i/(2s)$. The average of the two proposed total capitals equals the old total. Take the smaller. Since $\log(1+u)\ge u-u^2$ for $|u|\le1/2$, a test that never stops obeys the bound, even if total capital grows to $4H^{20}$. All coefficients below can be dyadic, and squared budgets are compared exactly. Use dyadic $s$ between the prescribed square root and twice that value, omitting a zero budget with identically zero coefficients. Comparisons use only changed capitals. Round updated capitals **upwards** at step $2^{-L^{10}}$ after a choice, using exact candidate products and sums before rounding. Then every stored capital dominates the exact product on its chosen path, since every factor is positive. The total stays below $4H^{20}$ since the total rounding cost is at most the number of updates times the step, and only the upper bound on the exact product is used. This implementation uses only polynomially many bits in $L$ for products and accumulators.

### 5.2. Large remaining rank

For $h\ge L^{20}$ take the largest power of two $p\le\sqrt h/L^6$. We construct a signed incidence matrix $D$ having exactly one entry $\pm1$ in each row, the rest zero, such that uniformly

```math
 D^*RD\succeq (h/(2p))I,\qquad
 \Vert D^* W\Vert_F^2\le L^4 T. \tag{4}
```

First use the supplied polynomial matrices on each interval, symmetrizing $R$. First subdivide for the relative test below. Then take an equally spaced grid on each rescaled subinterval including endpoints. If the maximum degree is $q$, use at least $10^4(q+1)^2$ gaps. Use exact dyadic grid values by taking a power of two number of gaps and dyadic polynomial coefficients. There are $\widetilde O(m)$ samples across intervals. Include the constant projector. In the following discrete construction denote the sampled polynomials again by $R,W$. The diagonal weights $u_i=\max(0,R_{ii})$ have sum $h+o(1)$ and maximum at most two. The directed weights $w_{ij}=|R_{ij}|^2$ for $i\ne j$, $w_{ii}=0$, have row and column sums at most two and total at most $2h$.

**Partition.** Recursively split every current bin into two by one sign per vertex, simultaneously across the bins at each level. Balance diagonal mass in each bin and directed edge mass between every ordered pair of bins, including within-bin mass. For a parent mass $M$, each specified child diagonal mass must be within $C L\sqrt M$ of $M/2$, and each specified child edge mass within $C L\sqrt M$ of $M/4$, for an absolute $C$.

To see this, expose vertex labels in order. Take the change of the conditional average of the child mass under fair unassigned labels. The change is a known coefficient times the new sign. A directed edge has distinct endpoints even in a single bin, hence initial probability $1/4$. The absolute coefficient at a vertex is bounded by the incident parent weight there, which is at most four and sums over vertices to $2M$. For diagonal mass the corresponding bounds are two and $M$. Use Section 5.1 with squared budget $8M$. The incidence sums and the conditional coefficients take $O(d^2)$ elementary work per sample per level by visiting all edges at their endpoints, grouping by the other bin. Empty bins and empty pairs can also be handled within this bound.

After $p$ bins every diagonal mass differs from $h/p$ by $O(L\sqrt{h/p}+L^2)$, and each ordered edge mass is $O(h/p^2+L^2)$. Indeed a nonnegative child mass within $CL\sqrt M$ of $M/f^2$ has square root within $fCL$ of $\sqrt M/f$, by factoring the difference of squares, for $f=\sqrt2$ or $2$. Sum the geometric error. Write $b(i)$ for the final label of vertex $i$.

**Signs within bins.** Choose signs in vertex order by one more simultaneous application of Section 5.1. For each sample impose the following tests, splitting complex sums into real and imaginary parts.

* For each $i,c$ bound $A_{ic}=\sum_{j<i,\ b(j)=c}R_{ij}\epsilon_j$ by $C_1L(\sum_{j<i,\ b(j)=c}|R_{ij}|^2)^{1/2}$ using the sum of squares as budget.
* For every $a,c$ bound $\sum_{i:b(i)=a}\epsilon_i A_{ic}$. Its predictable coefficients have squared sum at most $C_1^2 L^2 M_{ac}$ by the preceding tests, where $M_{ac}$ is the final edge mass. Supply that budget. This reasoning is valid even with stopping, because the first tests always succeed and their coefficients for row $i$ end just before sign $i$ is chosen. Thus the bound is $C_2 L^2\sqrt{M_{ac}}$.
* For every column of $W$ and bin $a$ bound $\sum_{i:b(i)=a}\epsilon_i W_{i\ell}$ by $C_1 L(\sum_{i:b(i)=a}|W_{i\ell}|^2)^{1/2}$.

Here absolute constants may for example be $C_1=1000,C_2=10^6$. Each entry contributes to a constant number of first or third tests. Updating the partial sums and reading a row of $A$ for the second tests costs $O(d^2)$ per sample in total. All coefficient and budget calculations use sums and products of dyadics of polynomial bit length. The sample and test counts are below $H^{20}$ for large $L$.

Set $D_{ia}=\epsilon_i$ in bin $a=b(i)$. For the Gram entries the strict lower triangular contribution and its adjoint are bounded entrywise by $O(L^2\sqrt h/p+L^3)$ each. The diagonal part of $R$ gives the balanced masses up to negligible clipping errors. Thus the operator deviation from $(h/p)I$ is below $h/(10p)$ at the samples, by the maximum row sum and $p\le\sqrt h/L^6$. Explicitly the off-diagonal-weight error divided by $h/p$ is $O(L^2p/\sqrt h+L^3p^2/h)=O(L^{-4})$, and the diagonal-weight error has ratio $O(L\sqrt{p/h}+L^2p/h)$. Markov's inequality on unit bilinear forms bounds the uniform deviation by twice this bound. For $W$ one needs a **relative** extension, since $T$ can be large. We give that detail next.

Before all tests, subdivide each polynomial interval dyadically until $T_0=1+\Vert W_{\rm poly}\Vert_F^2$ varies by a factor at most two on each piece. Test that the sum of absolute nonconstant Taylor coefficients at the midpoint times the respective half-length powers is at most one quarter of the constant. This takes polynomial work in $L$ per scalar polynomial and produces only polynomially many pieces. Indeed if all roots of degree-$q_0$ polynomial $T_0$ are farther than $10(q_0+1)$ lengths from the midpoint, the product formula bounds the relative sum by $\exp(1/10)-1$. Thus only $O((q_0+1)^2)$ intervals per level can fail. The depth is polynomial by $T_0\ge1$ and the polynomial bit bound on the coefficients after rescaling. Forming $T_0$ costs $\widetilde O(k^2)$ per original interval. Apply the grid rule on these pieces. The third tests bound the sampled squared Frobenius norm by $C_1^2 L^2 T_0$. Markov on the polynomial vector in Frobenius norm and the factor-two variation give (4) with slack after restoring true inputs. This subdivision uses only real polynomial arithmetic.

### 5.3. Low remaining rank by avoiding planar curves

When $1\le h<L^{20}$ insert one column $v$ at a time. We need only $v^*Rv\ge 2^{-L^4}$ and $\Vert v\Vert\le H^2$. The following elementary algorithm uses $\widetilde O(mk^2)$ work per column.

Start with the $d$ coordinate vectors, padding the list with zeros to a power of two. Pair them, replacing each pair $u,w$ by $u+\zeta w$ with a common dyadic complex $\zeta\in[0,1]+i[0,1]$ for that level. In every row of every polynomial matrix $R_{\rm poly}$ on every interval and for every pair we require

```math
 |f+\zeta g|\ge H^{-200}\max(|f|,|g|),\qquad
 f=(R_{\rm poly}u)_i,\quad g=(R_{\rm poly}w)_i .
```

All these scalar polynomials are obtained by merging their values as polynomials, with $\widetilde O(mk^2)$ work per level. For nonzero polynomial $g$ consider the planar ratio $-f/g$ on the real interval where defined. Split it at zeros of $g$ and of the two nonidentically zero coordinate derivative numerators, treating identically zero derivatives as constant coordinates. Include all defined breakpoints as singletons. Each resulting arc has both coordinates monotone. There are fewer than $H^{10}$ such arcs in total by polynomial degree. The case $g\equiv0$ needs no avoidance.

Divide the unit square into four equal children, assigning shared edges consistently to the upper or right side. Keep a child with the fewest intersecting arcs. Each original monotone arc restricted to the parent has connected parameter set, possibly with open endpoints. Each coordinate changes half at most once, so it visits at most three children even for a simultaneous crossing. Keep the same half-open conventions at subsequent steps, retaining the original outer boundaries. After $100L$ steps no arc meets the retained cell. Its center is at distance at least $2^{-100L-1}$ from every defined ratio, including ratios outside the original square. If $|f|\le4|g|$ this suffices. Otherwise use $|\zeta|\le\sqrt2$ and the triangle inequality.

For clarity, cell intersection is a univariate sign problem. Multiply each coordinate inequality by $|g|^2$ where nonzero. Sort the real roots of the product of nonzero polynomials for the interval endpoints, derivative tests, pole test and cell inequalities. Check open components and singleton roots, keeping the original monotone arc indices. All degrees and coefficient bit lengths are polynomial in $L$. Here are elementary bit details to avoid an exact real oracle. Clear denominators and take square-free parts by rational gcd. One can obtain a gcd by finding a monic polynomial of smallest degree among combinations of the two inputs with multiplier degrees bounded by their degrees' sum, via linear systems. The Euclidean identity ensures existence, and minors have polynomial bit length by Hadamard. Integer primitive factors have polynomial bit length by the leading coefficient divisibility and the Cauchy root bound. Distinct roots of an integer polynomial of polynomial degree and height bits are separated by $2^{-\operatorname{poly}(L)}$ by the nonzero integer discriminant of the square-free part, bounding all other differences by twice a root bound. To isolate roots recursively use the derivatives of the original product down to degree one. Use the same separation bound on the product of the original polynomial and all these derivatives, ignoring zero polynomials. Isolate critical roots to less than one hundredth that separation. Shared roots are recognized by gcd or by testing the polynomial at a sufficiently refined critical root approximation. In the latter test a nonzero value is at least the separation raised to the polynomial degree by the product formula, and derivative upper bounds on the root box give the necessary polynomial refinement. The intervening monotone pieces have at most one interior root, found by sign bisection outside the tiny critical boxes. Include boxes of shared roots separately. All derivative levels can use the same sufficiently fine width for sign recognition, using rational endpoints and handling exact bisection zeros directly. This proves polynomial bit work per pair of polynomials per cell. The selected vector has disjoint supports at each merge, so each entry has magnitude at most $(\sqrt2)^{\lceil\log_2 d\rceil}$ and polynomial bit length.

At every parameter some entry of the true nonzero projector has magnitude at least $1/d$. Its polynomial counterpart has magnitude at least $1/(2d)$. The final corresponding row therefore has magnitude at least $H^{-200\lceil\log_2 d\rceil}/(2d)$ before restoring the true projector. This proves the required lower bound, including at the endpoints.

### 5.4. Precision, rational degree and cost of propagating the data

From (3) and (4) a large block multiplies $T$ by at most $1+(2p/h)(p+L^4)$ if one uses just $T\ge1$. **The additive term needs separate accounting.** Use instead $T_*=T+k$. Then

```math
 T_*'\le T_*\left(1+\frac{2p}{h}(1+L^4)\right).
```

Since $\sum p/h\le 1+\log r$ by summing the harmonic series over the removed ranks, the logarithmic loss is $O(L^5)$. Each final single column costs at most $O(L^4)$ more in the base-two logarithm by (3). Thus $T_*\le 2^{L^{30}}$ for every completed prefix, giving (2) with slack. The norm of the whole matrix is below $H^2$ by the entry bounds and the fact that only $L^{20}$ columns use merging. All bounds apply to the exact selected dyadics.

Plan the block sizes in advance and use a balanced binary tree on the ordered **blocks**, splitting the block count in half. The left subtree inherits the starting $R,W$. After its choices, construct the input to the right subtree directly from the parent's starting data by (3), taking $D$ to be the entire left insertion. Thus an input traverses only $O(L)$ numerical transitions. For any such jump $J^{-1}$ is the bottom principal block of the inverse Gram for the completed prefix, so its norm is below $2^{L^{30}}$. This reasoning is inductive in traversal order. The conditioning of a prefix follows from the actual leaf choices before it is used for a jump.

Put $B=L^{70}$. Section 6 supplies an initial approximation to $P$ of accuracy $2^{-B^2}$ and common degree $O(m)$ for the exact rational functions needed next. On an angular strip of width $2^{-5B}$ the true $R,W,J^{-1}$ have norms at most $2^{2B}$. Indeed $P$ is analytic and bounded by two on a strip of width $2^{-B}$, and the Gram inverses for all completed prefixes have the real bounds just proved. Cauchy's derivative estimate followed by the inverse identity on the narrower strip proves the assertion, including the bottom inverse block. Adjoint expressions continue by reflection from real parameters.

Here is a justification of the subdivision bound for each residual procedure. A rational matrix $R(z)$ with common denominator and numerators of degrees $D=O(m)$ and norm at most $2^{2B}$ on a strip about the real circle of angular width $2^{-5B}$ has $\widetilde O(m)$ good interpolation pieces. Count both interior poles and the reflected exterior poles, including infinity, with multiplicity sufficient to clear all entries, at most $O(D)$ poles in total. For the interior, multiply by the Blaschke factors $(z-\alpha)/(1-\bar\alpha z)$ to get a holomorphic matrix bounded by $2^{2B}$ on the disk by the maximum principle. For the exterior apply the same proof at $1/z$. For an interval of length $h$ and center $c$ put $z_c=e^{2\pi i c}$. If

```math
 h\sum_{\alpha}\frac{1}{|z_c-\alpha|}<10^{-5},
```

using conjugate reflection for the exterior list in the original coordinates, then on the doubled disk in parameter space the inverse factors have product below two. This follows by bounding numerator and denominator changes from their equal moduli at $z_c$ by $50h$ and summing the logarithms. Start at length below $1/100$. Thus degree $(B+1)^6$ interpolation succeeds there, including node errors and the polynomial residual test by the cosine bound. Tiny intervals inside the strip also succeed. On a dyadic level at most $O(D(1+\log(1/h)))$ intervals fail the sufficient condition. For each pole discard the nearest two angular centers, then sum the reciprocal-distance bound times $h$ over the others by the harmonic series (poles of modulus below $1/2$ cost $O(1)$). The depth is $O(B)$, and refinement from any existing dyadic partition costs its original size plus this bound summed over levels. If starting with adjacent cells of unequal depths, count only the cells actually tested. The computed approximate functions at nodes differ from the true ones by much less than the residual tolerance, and a passing polynomial residual certifies every real point whether or not a pole is close. No poles need be located.

For the numerical transition take the incoming uniform error bound $2^{-u}$, starting with $u=B^2$. Form $J$ from the incoming polynomial. On trial subintervals interpolate its inverse from point solves at degree $(B+1)^6$, accepting when the polynomial residual against this incoming $J$ is below $2^{-u+100B}$ with a factor-four buffer. Specifically take the maximum Frobenius norm at $100(q+1)^2$ equally spaced gaps for residual degree $q$ and accept below half the threshold. Section 2 then certifies the threshold. This check is only on the small inverse residual. On a good disk for the **true** inverse, truncation costs below $2^{-3B^2}$ by the Taylor bound. The inherited input error changes each real solve by at most $2^{-u+10B}$ by the inverse identity. Thus the cosine norm, passing from operator to Frobenius norm and multiplying by $J$ all fit the buffer. A passing residual gives inverse error below $2^{-u+110B}$ by multiplication by the inverse of the incoming $J$ and the same input estimate. Apply (3) by polynomial multiplication. All quantities on the real interval have norm below $2^{3B}$, so the resulting error is below $2^{-u+300B}$. Take the next $u$ equal to $u-500B$, still above $B^2/2$ throughout. Before degree reduction, $R'$ has degree at most twice that of $R$ plus the inverse degree, and $W'$ at most the sum of the two incoming degrees plus that degree. To avoid exponential degree growth in the tree depth we specify the following additional operation.

**Degree reduction.** On each accepted interval reinterpolate the resulting polynomial pair at degree $(B+1)^6$, subdividing further if the sup norm of the polynomial difference fails the same Frobenius grid check at tolerance $2^{-u+400B}$ (here $u$ is still the incoming budget). For this check only, the trial degree of the uncompressed pair is at most twice the maximum incoming degree plus $(B+1)^6$. On a good disk for both true outgoing functions the check succeeds by the cosine bound and the $2^{-u+300B}$ error already proved. Thus a jump adds only $\widetilde O(m)$ arcs, including all inverse and degree tests. The projection data inherited by either child have $\widetilde O(m)$ arcs by logarithmic path length. The extra polynomial costs are entrywise. It is important to avoid a full dense residual product for the updated pair.

Here is a common guard convention. Allow initial degrees up to $(100B^3+1)^6$ for Section 6. Take $q_*=10(100B^3+1)^6$ as a common upper bound for trial degrees in these transitions. Work on rescaled intervals. Fixed-depth products, conversions, discrete cosine interpolation and grid tests can use coefficient rounding step $2^{-(q_*+1)^{20}}$ and point solves to $2^{-(q_*+1)^{10}}$ by Section 2. At every stored stage the true polynomial is bounded on its real interval by $2^{4B}$ plus the certified errors. Cosine coefficients and the recurrence imply power coefficients below $2^{O(q_*^2+B)}$. Form each restriction directly from the incoming interval, with affine coefficients of modulus at most two. The binomial theorem gives the same order of bit loss. Products, sums over at most $H^{20}$ terms, polynomial evaluation, and interpolation of degree $O(q_*)$ each lose at most $O(q_*^3+B+L)$ bits by these coefficient bounds and the product rule. The grid thereby leaves errors below $2^{-10B^3}$ per transition before the indicated inherited losses. For acceptance one may use dyadic sample coordinates and exact squared norms. The sign and root procedures after this rounding require only polynomially many bits, independently of how many choices have preceded the current transition. The column data in (3) have entries of polynomial bit length from their own construction, without any dependence on arithmetic accuracy in previous jumps.

There are $\widetilde O(\sqrt k)$ blocks. For the large blocks charge each removed rank $i$ a multiple of $L^6/\sqrt i$, whose sum covers one per block. The low ranks add at most $L^{20}$ blocks. For a jump of $s$ columns each matrix product in (3) costs at most

```math
 \widetilde O\big(k^g(1+s/\sqrt k)\big)
```

per piece by partitioning one dimension of length $s$ and permuting the rectangular tensor. Form $E$ first and associate the updates as displayed, multiplying $D^*R$ and $D^*W$ first. The inverse cost $s^a$ fits too since $a\le g+1/2$ and $s\le k$. The sum of jump lengths on a time-tree level is at most $k$. All leaf constructions cost $\widetilde O(mk^2)$ apiece. Thus the selection cost is $\widetilde O(m k^{g+1/2})$.

## 6. Repairing the circle

Use comparison orthonormal frames $S,U$ for the right and left spaces of (1), of respective sizes $r_0,\ell<k$. The letter $r_0$ here denotes dimension. If either is empty the least singular value of $F$ is above $t/10$ everywhere. In this case take the unchanged matrix as the repair. Otherwise set

```math
 \tau=t\,2^{-3L^{40}},\quad M=[F,\tau U],\quad
 J=\operatorname{diag}(S,I_\ell),\quad D=MJ,\quad C_0=F S_\perp .
```

Here $S_\perp$ completes $S$. We have $\sigma_{\min}(C_0)\ge t/10$, and $MM^*\succeq(\tau/10)^2 I$ by the left version of (1), considering $\Vert F^*y\Vert$ for each unit $y$. Let $N$ be an orthonormal frame for the orthogonal complement of the range of $C_0$ (for analysis only). Then $N^*D$ has $r_0$ rows with least singular value at least $\tau/10$ because $N^*C_0=0$. Let $P$ project onto its row space in dimension $d=r_0+\ell$.

### 6.1. Computing the input to Section 5

The rational structure follows from the saddle matrix

```math
 \mathcal L=\begin{pmatrix}MM^*&C_0\\C_0^*&0\end{pmatrix},
 \qquad P=D^*(\mathcal L^{-1})_{11}D.
```

Indeed the first constrained output for right side $(y,0)$ lies in the range of $N$, and compression there solves with $N^*DD^*N$. The full inverse has norm below $2^{20b}$ by the positive Schur formula. Indeed $\Vert(MM^*)^{-1}\Vert\le100/\tau^2$ and $C_0^*(MM^*)^{-1}C_0\succeq(t/10)^2 I/\Vert M\Vert^2$. Entries have Laurent degrees at most one before inversion. Thus clearing powers and using the adjugate gives a common denominator and numerator degrees $O(m)$. The inverse identity gives the claimed strip of width $2^{-B}$ and bound two on $P$ since $B=L^{70}\gg b$. For any completed prefix $Y$, border $\mathcal L$ by the block column $(DY,0)^t$ in block notation and its adjoint with zero corner. The negative bottom inverse block is $(Y^*PY)^{-1}$. Hence this inverse, its subblocks including the inverse of a jump Gram, and the fixed products and sums forming $R,W$ in Section 5 all have common degree $O(m)$ per matrix. This uses a constant number of denominator products. Repeated formal rank updates would give a misleading degree bound.

To obtain data cheaply, use

```math
 K_0=J^*(I-M^*(MM^*)^{-1}M)J .
```

The range of $K_0$ is the kernel of $N^*D$. In fact projecting a null vector of $M$ by $J^*$ gives exactly a small vector whose image under $D$ can be canceled by $C_0$. Every unit $(x,y)$ in that nullspace has $\Vert J^*(x,y)\Vert \ge1/3$. Indeed if $\Vert x\Vert \ge1/2$ apply (1) to $x/\Vert x\Vert$ since $\Vert Fx\Vert \le\tau$, and otherwise use $y$. Thus its nonzero eigenvalues are at least $1/9$. Consequently

```math
 \left\Vert P-(I+2^{4B^2}K_0)^{-1}\right\Vert \le 9\cdot 2^{-4B^2}.
```

Apply Section 3 on $MM^*$ to accuracy $2^{-100B^3}$. Its $D$ arguments vary with $z$ only through linear combinations of the fixed columns $AS,S,U$, so $O(k)$ fixed vectors suffice after constant scaling. Use the all-point variant of Section 3.4 and interpolate $K_0$ on its arcs. For example combine the point data for the fixed columns with phase factors at the leaf nodes, using the leaf sample degree in Section 3.3. On the leaf disk the phase and its reflection are bounded by $\exp(4\pi)$, so the same Taylor argument applies to the combined expression. With $p=100B^3$ and size parameter $10b$ the leaf sample degree fits $(100B^3+1)^6$ for large $L$. The cost is $\widetilde O(m^a+mk^2)$. To invert $I+2^{4B^2}K_0$ use the residual procedure of Section 5.4 with degree $(100B^3+1)^6$ and threshold $2^{-10B^2}$. The exact inverse is a contraction on the curve, with common degree $O(m)$ by bordering $MM^*$ with $D$ and a constant diagonal corner $(1+2^{-4B^2})I$, then scaling the bottom inverse block. Its strip follows by the inverse identity and shrinking to width $2^{-100B^3}$. Thus the same pole count applies. Errors of $2^{-90B^3}$ in $K_0$ fit the residual test even after scaling. This costs $\widetilde O(mk^a)$ and supplies $P$ to $2^{-B^2}$. Compute stored frames of Section 4 within $2^{-1000B^3}$ of their comparison frames from the outset. The product and inverse rules lose at most $100b$ bits on frame substitution before the small inversion. Section 3 may operate on the stored data with these substitution errors charged uniformly. No varying frame $N$ is computed.

### 6.2. The relative margin

Use Section 5 with $P$ and also the projection on the first $r_0$ coordinates. Split its chosen $V=(X;Y)$ by rows. Then $X$ is invertible with $\Vert X^{-1}\Vert \le2^{L^{40}}$. Make the single perturbation

```math
 A'=A+\tau U Y X^{-1} S^* .
```

Its norm cost is below $t/100$ since $\Vert V\Vert \le H^2$. If a unit vector $x$ has $\Vert F' x\Vert \le t/100$ for the new pencil, (1) gives $\Vert S^*x\Vert \ge1/2$. Therefore

```math
 \Vert F'x\Vert \ \ge\ \Vert N^*D V X^{-1}S^*x\Vert
 \ \ge\ \frac{\tau\,2^{-L^{40}}}{20\Vert X\Vert}.
```

This uses the row-space bound and the least singular value of $N^*D$. In particular, rounding to operator error $2^{-10b}$ gives a stored repair at cost below $t/10$ with minimum singular value at least $2^{-b-5L^{40}}$ on the entire circle. **The exponent of $t$ is one.** Multiplying two absolute pivot lower bounds here would lose that property. Formula evaluation needs only a fixed number of products and the well-conditioned small inverse, so Section 2 at $100b$ bits of requested accuracy suffices after the frame computation.

## 7. Geometric subdivision, assembly and work

Use a fresh geometric run on a block of norm below two. Maintain two distance intervals from $-4$ and $-4i$, initially $[2,6]$, containing the eigenvalue distances. Bisect at their exact midpoints, one coordinate until width at most $H^{-4}$ and then the other. At depth $j$ use $b_j=L^{50}+20jL^{42}$, starting with $j=0$. The depth is at most $10L$, so $b_j\le L^{55}$. At a circle run Sections 4 to 6. A batch retries this depth on the smaller remaining block with all previous intervals retained. Otherwise use the repaired circle for a split, even if a child is empty.

Here are details about the precision of inherited cuts. Every previous retained boundary circle at depth $i$ has an inverse bound $2^{b_i+5L^{40}}$ immediately after repair. In exact unitary block triangular coordinates an inverse diagonal block is a compression of the full inverse. Subsequent local changes of norm $v$ reduce a least singular value by at most $v$, and cannot carry a root across a surviving contour, by continuity along the straight segment. Charge a total of $H^{60010}2^{-b_j}$ at a level $j$ for at most $n$ batches, one repair and rounding. Each masked batch is itself the exact triangularization by a unitary of a matrix within that budget, so compression of the inverse and the no-crossing argument apply also to its remaining block. The sum after level $i$ is less than $2^{-b_i-5L^{40}-3}$. This proves the inherited margin and exact interval inclusion provided the children are within that budget of the exact spectral split. No balance in counts is needed.

For clarity, take $K=2^{b_j+6L^{40}}$ on the current circle and compute the inside spectral projector by the mean of $(I-z(A'-cI)/r)^{-1}$. On an annulus of width $K^{-3}$ the inverse has norm below $K^2$ by the circle bound and the inverse identity. The cyclic solve on the normal equations of Section 3 of the confined proof, with grid $K^{1024}$, gives the mean to $K^{-100}$, since Laurent coefficients have norm at most $K^2\exp(-|i|K^{-3}/2)$. The constant term acts as identity on the inside generalized eigenspace and zero on the outside by the geometric series on the two restrictions. All nonzero singular values of this oblique projector are at least one. Diagonalize its computed product with its adjoint, using threshold $1/2$. As in Section 5 of the confined proof, the represented Hermitian error is below $K^{-90}$, and projecting the large eigenvalue equation onto the true nullspace bounds the subspace error by $4K^{-90}$. Align the exact comparison basis by projecting its two groups onto the true spaces (the range and its orthogonal complement) and normalizing their Grams. This costs less than $K^{-80}$ in basis norm. The rounded children and cross block, with lower cross block masked, are thus within $K^{-70}$ of the exact unitary triangular split. This supplies the budget above even for the new boundary. Empty and full children use the unchanged repaired matrix. Initial outer bounds at distances 2 and 6 follow directly from the strict norm bound.

At a terminal block the two distance widths give eigenvalue diameter below $20H^{-4}$ by taking differences of squared distances as in Section 6 of the confined proof. To use the Stein construction take $d$ equal to the block trace mean rounded within $H^{-4}$ and $s=H^{-2}$. Every point on either circle $d+s/z$, $|z|=1,2$, is inside $|w|<2$ (the global norm bootstrap below keeps the block below $3/2$) and violates at least one of the two distance intervals. Indeed the vector of squared-distance differences from an eigenvalue has norm at least $(8-4\sqrt2)$ times the point distance, while two points satisfying both intervals give at most $12\sqrt2 H^{-4}$. On an excluded side of a retained circle the resolvent has no pole and is bounded by the boundary bound by the maximum principle, using decay at infinity on the exterior. The original endpoints cannot be violated inside $|w|<2$. Thus both circles have resolvent norm below $K=2^{b_j+6L^{40}}$ at the terminal depth $j$.

For $X=(A_{\rm block}-dI)/s$ one now has $\Vert X^i\Vert \le 2K\,2^{-i}$ by the analytic power series on radius two. Compute $G=\sum_{i\ge0}X^i(X^*)^i$ as the mean of $(I-zX)^{-1}(I-zX)^{-*}$, again by cyclic reduction to error $K^{-90}$ (the grid aliases cost at most $32K^2 2^{-K^{1024}}$). Here $I\preceq G\preceq6K^2 I$ and $XGX^*=G-I$. Let $W D W^*$ be the represented Hermitian approximation with decreasing positive diagonal. It lies between $G/2$ and $2G$, so $Y=W^*XW$ satisfies $YDY^*\preceq4D$. Its row inequalities give $|Y_{ij}|\le2$ for $j\le i$. Masking the strictly lower triangle in the original scale costs at most $2ms$ plus $K^{-70}$ for the rounded conjugation. This terminates the whole block. Scalars can stop at once.

For assembly, keep the already triangular part of a batch, and recurse only on its unfrozen block. For a spectral split recurse on both children. At every node store the cross block in the new coordinates. On the way up, transform that block by the two child bases, assemble the two triangular answers, and multiply the local basis by the block diagonal child bases. All local bases are stored within $2^{-10L^{42}}$ of their comparison unitaries, and the final assembly products have error at most $2^{-10L^{42}}$. The split computations above use their finer grids. There are fewer than $100n L$ nodes including unary splits, since between branch, batch or terminal nodes there are at most $10L$ splits and each batch removes at least one index. Starting with input rounding below $2^{-10L^{42}}$, each exact comparison conjugation with its stored diagonal children has norm error below $3n H^{-2}$ including masking and local perturbation. This proves inductively the norm bound $3/2$. By unitary invariance the sum of those errors bounds the exact assembly residual. The stored basis distance is below $400 n L\,2^{-10L^{42}}$ by the product triangle inequality using the maximum over children and stored norms below two. Each cross update costs at most $4000n L\,2^{-10L^{42}}$ extra, by the same two-product estimate. Even summing over all nodes and replacing the final comparison basis leaves residual and Gram error below $e/(10n)$. This allows direct exact Frobenius checks.

### 7.1. Amortization and pencils

Each batch call, with its local assembly, costs $\widetilde O(m^a+k^{a+1})=\widetilde O(m^a)$ by $x(a+1)\le a$. Charge this to the $k$ frozen indices at rate $\widetilde O(n^{a-x})$ each. These indices are never charged again. The expensive repair runs only when neither search returns a batch. At a fixed geometric depth all such successful calls have total order at most $n$, since retries at that depth strictly remove indices and a successful split advances the depth even if unary. A successful call costs

```math
 \widetilde O(m^a+mk^2+mk^a+m k^{g+1/2}).
```

Here $mk^2$ and $mk^a$ are bounded by $mk^{g+1/2}$, and $a\le1+a-x$. Terminal blocks are disjoint and cost $\widetilde O(n^a)$ together. Adding over $O(L)$ geometric levels proves the claimed bound.

For QZ use Section 7 of the confined proof without its promise. Set $\alpha=H^{-2}$. Replace singular values of $B$ below $2\alpha$ by $2\alpha$ in a comparison SVD with local errors $\alpha^3$, reconstruct and round to that accuracy. The result $B'$ has least singular value at least $\alpha$ and distance at most $4\alpha$ from $B$. Form the contraction $C=(\alpha/2)(B')^{-1}A$ to norm error $H^{-30}$ and apply the result at tolerance $H^{-6}$ to get $V,T$. Full QR of $B'V$ gives $U,R$ with residual and Gram errors below $H^{-15}$. Return triangular factors $(2/\alpha)RT,R$, rounding the product to $H^{-12}$. With $\Vert T\Vert \le2$, $\Vert B'\Vert \le2$ the two residuals are bounded by $(2/\alpha)(2H^{-30}+2H^{-6}+4H^{-15})+H^{-12}$ and $4\alpha+2H^{-6}+2H^{-15}$. The change of tolerance preserves all asymptotic bounds.

## 8. Scope and verification

The theorem concerns backward decompositions over the complex numbers. Different surviving blocks may receive different perturbations. There is no global eigenvector or eigenvalue-gap bound and no claim of logarithmic working precision. Constants and polylogarithmic degrees are large. The proof uses the local deterministic Hermitian and full QR results listed in Section 1. The square and rectangular tensor bounds are external inputs to the numerical exponents.

Run `python3 -IB verify.py` here with assertions enabled. The standard-library replay passes **3,245 checks in 85 groups**. It uses exact fractions for the unbalanced subtree descent, determinant gains and simultaneous recovery, signed incidence construction, block and jump formulas, saddle borders, planar half-open counting and clearance of entire line segments, Stein ordering, exponent inequalities and charging examples. The signed example exercises a two-column block at small order with rescaled parameters. The planar example uses affine arcs. The replay also uses 288-fractional-bit complex arithmetic with exact integer numerator inequalities. It checks Schur and QZ masks and Frobenius residuals at $2^{-80}$, including a nonzero singular pencil and a zero pencil, and a whole-circle Neumann certificate on repaired Jordan chains. The circle and graph examples reuse the same fixed-point harness on weighted cyclic shifts and replicated Jordan chains. The script does not implement the full asymptotic solver, establish worst-case complexity by experiment, or formally verify the proof.
