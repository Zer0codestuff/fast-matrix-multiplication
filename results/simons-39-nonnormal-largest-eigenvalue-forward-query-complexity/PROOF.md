# A forward-only algorithm and adaptive query bounds for Simons Problem 3.9

## Statement and source check

[Workshop report, section 3.5, Problem 3.9 and remarks](https://arxiv.org/html/2602.05394#S3.SS5)
asks for one complex approximation near some eigenvalue of nearly maximal
modulus. The report appeared in 2026 after the Fall 2025 workshop. It
suggests a circle search using inverse iteration. Covering **every** eigenvalue
in the outer annulus and finding a rightmost eigenvalue are separate variants.
The question does not explicitly settle randomness or advance knowledge of
the condition bound. These choices matter.

* With a supplied bound $K\ge\kappa_V$, Theorem 1 gives
  $O(\epsilon^{-1}\log(nK/\delta))$ forward products with failure probability
  at most $\delta$. No adjoint, inverse, spectral gap or radius input is used.
* For $K\ge2$, Theorem 2 matches the dependence on $n,K,\epsilon$ at constant
  success probability in an explicit large-dimension regime, even for
  randomized adaptive queries and unrestricted computation.
* With no supplied bound and uniform correctness over all diagonalizable
  inputs, Theorem 3 rules out even expected instance-wise polylogarithmic
  stopping on the class $\kappa_V\le2$ at fixed accuracy. A fixed iteration
  budget still gives an anytime error guarantee in terms of the true condition.
* A deterministic algorithm needs $n$ queries in the worst case even for
  positive definite inputs when $\epsilon<1/3$. Answer all queries as the
  identity. An unqueried orthogonal direction can have eigenvalue 4 instead
  of 1, giving disjoint valid output sets. Reading all columns suffices.

Literature check, 2026-12-27. The report credits [Shah, Srivastava and Zeng,
Sparse Pseudospectral Shattering](https://arxiv.org/abs/2411.19926) for a
mixed-error radius observation. I did not locate an explicit power-method
radius theorem in that preprint. The radius argument below is independent.
Searches for the problem number, report citations, spectral radius, nonnormal
Krylov search and asymmetric query bounds found no earlier resolution in
the 2025 to 2026 material checked. [Chen and Zhang](https://arxiv.org/abs/2410.21919)
give an asymmetric **eigenvector** lower bound, which by itself cannot imply
a scalar eigenvalue lower bound. [Chen et al.](https://arxiv.org/abs/2611.31955)
study one-sided complexity with spectral geometry parameters. The simulation
below is related to [Bakshi and Narayanan, Lemma 6.3](https://arxiv.org/abs/2304.03191).
This search cannot certify priority. All mathematical arguments follow here.

## Theorem 1. One random start, one sequence of powers

Use Euclidean and induced spectral norms. Suppose $A=V\Lambda V^{-1}$ over
$\mathbb C$, $\|V\|\|V^{-1}\|\le K$, $0<\epsilon,\delta<1$. Write
$\rho=\max_j|\lambda_j|$. Set

$$
 a=\sqrt{\delta/n},\qquad m=\lceil 8/\epsilon\rceil,\qquad
 s=\lceil\log_2(8K/a)\rceil,\qquad T=(m-1)s,\qquad M=64m .
$$

Draw a uniform complex unit vector $g$, for example by normalizing independent
standard complex Gaussians (real and imaginary variances $1/2$). Compute
$x_j=A^jg$ for $0\le j\le T$. Return zero if $x_1=0$ or $x_T=0$.
Otherwise set

$$
 R=(2\|x_T\|/a)^{1/T},\qquad B=A/R,\qquad
 f(z)=m^{-1}\sum_{l=0}^{m-1}z^l,\qquad f(z)^s=\sum_{j=0}^T c_jz^j .
$$

For every $M$th root of unity $u$, compute

$$
 S(u)=\left\|\sum_{j=0}^T c_j\bar u^j x_j/R^j\right\|.
$$

Return $Ru$ for any maximizing $u$. With probability at least $1-\delta$
there is an eigenvalue $\lambda'$ with

$$
 |Ru-\lambda'|<\tfrac{17}{18}\epsilon\rho,\qquad
 |\lambda'|\ge(1-\tfrac{17}{20}\epsilon)\rho
$$

for $\rho>0$. The zero matrix is handled exactly. The query count is at most
$T$, or $\min(n,T)$ if one switches to reading all columns and solving locally
when $n\le T$. The latter convention concerns exact query complexity with
unrestricted local computation. For a real matrix and real-only oracle two
real products per complex query suffice. For $\epsilon\ge1$ simply return zero.

### Proof

Fix just one eigenvalue $\lambda_*$ of modulus $\rho$, and a unit **left**
eigenvector $w^*A=\lambda_*w^*$. For every polynomial, even one selected
after seeing the entire transcript,

$$
 |w^*g|\,|p(\lambda_*)|=|w^*p(A)g|\le\|p(A)g\|
 \le K\max_j |p(\lambda_j)|.
$$

This removes the condition loss in the suggested lower bound. No column
rescaling is needed. For $n>1$, unitary invariance gives
$|w^*g|^2=X/(X+Y)$ with $X$ exponential of mean one and $Y$ the sum of
$n-1$ independent such exponentials, independent of $X$. Conditioning on $Y$
gives $\Pr(|w^*g|<a)=1-(1-a^2)^{n-1}\le(n-1)a^2\le\delta$.
For $n=1$ the projection has modulus one. Work on the complementary event.
No union bound over powers, angular grid or eigenvalues is needed. Ties and
multiplicities cause no cancellation in this projection.

For $p(z)=z^T$ this gives $a\rho^T\le\|x_T\|\le K\rho^T$. In fact all
subsequent geometry only requires

$$
 1\le R/\rho\le(8K/a)^{1/T}\le 2^{1/(m-1)}<10/9 . \tag{1}
$$

The final inequality follows from $(10/9)^7>2$. Let $\mu_*=\lambda_*/R$.
For the nearest grid point $u_*$ the chord distance to $\lambda_*/\rho$
is at most $\pi/M$. Thus $|1-\bar u_*\mu_*|\le\log(2)/(m-1)+\pi/M$.
Telescoping $1-z^l$ gives $|1-f(z)|\le(m-1)|1-z|/2$ on the unit disk.
Consequently $|f(\bar u_*\mu_*)|\ge 1-\log(2)/2-\pi/128>3/5$.
In particular $S(u_*)\ge L:=a(3/5)^s$.

If every $\mu_j=\lambda_j/R$ is at distance at least $17\epsilon/20$
from $u$, the geometric sum gives

$$
 |f(\bar u\mu_j)|=\frac{|1-(\bar u\mu_j)^m|}{m|1-\bar u\mu_j|}
 \le 5/17<3/10,\qquad S(u)\le K(3/10)^s\le L/8 .
$$

Such a point cannot win. For the selected eigenvalue use (1) and the reverse
triangle inequality. If $\rho=0$, diagonalizability implies $A=0$.
This proves the claim. In particular a relative radius precision of order
$\epsilon$ suffices. One can also run fixed $m,s$ without knowing $K$.
The same proof applies whenever $2^s\ge8K/a$, without certifying when this
has happened.

### Two extensions of the same proof

**Finite randomness.** Replace $a$ by $\sqrt\delta/(4n)$. Let
$B_0=\lceil\log_2(4/\sqrt\delta)\rceil$ and $N=2^{B_0}$. Take independent
real and imaginary coordinates uniform on the $N$ midpoints of equal
subintervals of $[-1,1]$ and normalize. This uses exactly $2nB_0$ bits.
Before normalization the norm is at most $\sqrt{2n}$ and is nonzero.
Condition on all coordinates except a complex coordinate where
$|w_j|\ge1/\sqrt n$. The bad event restricts that coordinate to a disk of
radius at most $a\sqrt2 n$. Counting grid points in its bounding square
gives probability at most $(a\sqrt2 n+1/N)^2<\delta$. All remaining
inequalities apply unchanged with this smaller $a$.

**Simultaneous peripheral cover.** To cover every eigenvalue with modulus
at least $(1-\epsilon/256)\rho$, take $a=\sqrt\delta/n$ for the Haar
start and keep every grid point with $S(u)\ge L/2$. Apply the projection
event to at most $n$ left eigenvectors and union bound. For each such
eigenvalue the nearest angle incurs at most $(m-1)\epsilon/512<1/64$
additional loss in the lower bound on $|f|$, leaving
$1-\log(2)/2-\pi/128-1/64>3/5$. Its grid point is kept and its distance
after rescaling is at most
$\rho[(2^{1/(m-1)}-1)+\epsilon/256+\pi/M]$.
Since $2^t-1\le t$ on $[0,1]$ and $m-1\ge7/\epsilon$, this is
less than $\epsilon\rho/5$. Every kept point remains sound by the same
far-point test. This covers a thinner annulus than the full strengthening
in the workshop remarks.

### Implementation and filter barrier

The suggested binomial filter satisfies
$4-|1+z|^2=2(1-|z|^2)+|1-z|^2$. Its normalized coefficients sum to one,
so there is no inherent $2^D$ blowup. Its boundary decay at chord distance
$r$ is exactly $(1-r^2/4)^{D/2}$, which costs quadratic inverse accuracy.
The geometric average raised to a power avoids that loss. Both filters have
nonnegative coefficients summing to one before rotation. Integer convolution
of $s$ length-$m$ all-ones lists and division by $m^s$ constructs our
coefficients exactly with at most $1+\lceil s\log_2 m\rceil$ numerator bits.
Fold the weighted vectors by degree modulo $M$ and Fourier transform each
coordinate. This costs $O(n(T+M\log M))$ arithmetic after coefficients
are available, or use direct evaluation. Storage of all powers is optional
if the computation is repeated after fixing the scale, at a cost of $T$
extra products.

There is an exact order barrier for **uniform disk filters**. If $p(1)=1$,
$\deg p\le d$ and $|p(z)|\le h<1$ throughout $|z|\le1,\ |1-z|\ge r$,
then on $|z|=1-r$ the same bound holds. Apply the maximum principle to
$z^dp((1-r)/z)$ at $z=1-r$. It follows that
$d\ge\log(1/h)/[-\log(1-r)]\ge\log(1/h)/(2r)$ for $0<r\le1/2$.
This argument alone imposes no bound on general algorithms.

## Precision, power vectors and Arnoldi

Here is a sufficient deterministic error budget on the same good event.
It separates oracle accuracy, arithmetic and range. Let
$\eta=L/[64K^2(T+1)]$. Suppose the stored start differs by at most $\eta$
and each unscaled computed power has residual
$\|\tilde x_{j+1}-A\tilde x_j\|\le\eta\rho\|\tilde x_j\|$.
A relative operator error $\eta/K$ suffices. For $\rho>0$, expanding the
residuals and using $\|(A/\rho)^i\|\le K$ gives by geometric summation

$$
 \|\tilde x_j\|/\rho^j\le K(1+\eta)(1+K\eta)^j\le2K,\qquad
 \|\tilde x_j-x_j\|/\rho^j\le K\eta+2jK^2\eta\le L/32 .
$$

Store a mantissa and a separate binary exponent per vector to avoid range
issues, using exact powers of two to rescale queries. Require the computed
radius to satisfy
$\|\tilde x_T\|/a\cdot(4/3)\le R^T\le4\|\tilde x_T\|/a$.
The factor 2 in the formula allows this, for example with a norm accurate
to 10 percent and a root with relative error at most $1/(8T)$
(by Bernoulli and $e^{1/8}<5/4$). Then (1) still holds. Evaluate at this
actual radius. The convex coefficient sum transfers at most $L/32$ vector
error. If further evaluation and norm errors total at most $L/8$ per score,
the $L$ versus $L/8$ separation still decides correctly. Rounding the
final answer within $\epsilon\rho/20$ preserves the requested accuracy.

For example, absolute errors at most $L/[32(T+1)]$ in each weighted vector
and each vector addition, followed by norm error at most $L/32$, suffice.
Each exact weighted summand and partial sum has norm at most $2K$.
These are absolute tolerances even when a score nearly vanishes.
One explicit rounding model uses exact local operations followed by
relative normwise rounding $u$ on each start, oracle response, scaled
weighted vector, sum, norm and root. With exact constants before rounding,
$u\le \eta/(4K)$ suffices. Indeed the oracle residual is at most $uK$
in the above units, and a summation step has pre-rounding norm at most
$4K$ by induction from the absolute tolerances. The output rounding budget
also holds since $T+1\ge 8/\epsilon$ for these parameters.
Thus $\lceil\log_2(4K/\eta)\rceil+2$ significand bits suffice in this
model with separate exponents. This is logarithmic in $nK/(\delta\epsilon)$.
Exact summation before rounding, or extra guards, may cost more. The model
does not prescribe the internals of an inexact oracle, Gaussian generation,
or the cost of correctly rounded elementary functions.

For exact Arnoldi with $d$ orthonormal columns $Q$, $q_1=g$,
$BQ=QH+re_d^*$, upper Hessenberg $H$, induction gives
$B^jg=QH^je_1$ for $0\le j<d$ since $H^je_1$ has support through $j+1$.
Use $d=T+1$ columns, requiring only $T$ products for the needed columns
of $H$ (the last column may be zero). Exact invariant breakdown permits
all degrees on the smaller space. One can build on $A$ and scale afterward.

A computed relation $BQ=QH+re_d^*+F$ with $\|F\|\le b$,
$\|Q^*Q-I\|\le1/2$ and $\|Qe_1-g\|\le b$ admits a direct error test.
For computed powers $y_0=e_1$, $y_{j+1}=Hy_j+h_j$ enforce the Hessenberg
support by zeroing entries below $j+2$ and include that change in $h_j$.
If $\|h_j\|\le b\|y_j\|$ and $j<T<d$, then $Qy_j$ has recurrence
residual at most $(1+\sqrt{3/2})\sqrt2 b\|Qy_j\|\le4b\|Qy_j\|$.
The same holds for breakdown if $r=0$ or its contribution is included
in $F$. For $4b\le\eta$ the preceding power argument applies with scale
one to $B$ under (1). Compute norms after lifting by $Q$, or account for
its isometry defect. If Arnoldi is also used to obtain the radius, apply
the same test first with $A/\rho$ in the analysis, measuring the unscaled
$F,h_j$ in units of $\rho$. These are sufficient residual conditions,
not unconditional stability of a floating-point Arnoldi implementation.
For example $B$ with rows $(1,10),(0,-1)$ has $B^2=I$, yet projection
onto $(1,1)/\sqrt2$ gives $H=[5]$. Contractivity of arbitrary projected
powers or factored evaluations cannot be assumed from the spectrum of $B$.

## Lower bounds for unrestricted adaptive forward queries

The next two theorems use exact complex queries. Probability is over the
algorithm and the input ensembles in the proofs. A guarantee on every fixed
input implies the corresponding averaged guarantee. Write TV for total
variation, the supremum of probability differences over events.

### Lemma A. Reduction to a Gram matrix

For a fixed hidden matrix $D$, take $A=UDU^*$ with independent Haar unitary
$U$. Let $X$ have $q$ independent standard complex Gaussian columns in
dimension $n$. The distribution of any randomized adaptive $q$-query
transcript can be sampled from just the block Gram matrix

$$
 G_{ij}=(D^iX)^*D^jX,\qquad 0\le i,j\le q,
$$

by a random rule independent of $D$. Hence transcript TV is bounded by
Gram TV. This statement includes stopping decisions through query $q$.

To prove this, expose the isometry from hidden to visible coordinates only
on the span of query preimages and answer preimages so far. Initially this
span is zero. Given that partial isometry, the unexposed map is uniform
between the orthogonal complements by Haar invariance. Decompose the next
query along the visible span and its complement. Lift the known part by
the inverse partial isometry. For a nonzero remaining part, use its length
times the normalized projection of the next fresh column of $X$ off the
hidden span. This is conditionally uniform, as required. Extend the
isometry by this pair. Apply $D$ to the lifted query, map its known component
and send its remaining component to a uniform fresh visible direction of
the same length. Extend again. Zero residuals need no new direction.
Each extension leaves a Haar completion by invariance under the stabilizer
of the specified pair. This sequential construction uses no future Gaussian
columns. At step $j$ the lifted query is a linear combination of powers
through degree $j-1$, so application of $D$ shifts the formal indices by one.
All hidden operations use only inner products of such combinations, available
from $G$, including exact dependence tests. A simulator can therefore carry
out the construction from $G$ alone. The conditional-uniform argument is
for the generative process before revealing $G$ to the simulator.

### Lemma B. A translation bound for complex sample covariance

Let $Z$ be $r\times p$ standard complex Gaussian, $W=Z^*Z$,
$h=r-p\ge2$ and $p\le 2h$. For any fixed Hermitian $H$,

$$
 \operatorname{TV}(W,W+H)\le \|H\|_F/\sqrt h . \tag{2}
$$

Here are details including the density and boundary issue. The density on
positive definite Hermitian matrices is proportional to
$e^{-\operatorname{tr}W}\det(W)^h$. For one column this is the gamma
density of its squared norm. Inductively, given the preceding columns of
Gram $C$, the new off-diagonal column $v$ is complex Gaussian of covariance
$C$ with density proportional to $e^{-v^*C^{-1}v}/\det C$. The last
diagonal entry minus $v^*C^{-1}v$ is the independent squared perpendicular
length, gamma of shape $r-p+1$ and scale one. The Schur determinant gives
the stated density. Extension by zero is continuously differentiable
at the cone boundary since $h\ge2$. Integration of the directional
derivative along the translation and Cauchy-Schwarz bound TV by half the
root mean square of $h\operatorname{tr}(W^{-1}H)-\operatorname{tr}H$.

Diagonalize $H$ by unitary invariance. Each $Y_i=(W^{-1})_{ii}$ is the
reciprocal of a gamma variable of shape $h+1$ by the same projection,
so $E Y_i=1/h$ and $E Y_i^2=1/[h(h-1)]$ by direct integration. For a pair,
project off the other $p-2$ columns. The two remaining independent Gaussian
vectors have squared lengths $P,Q$ of shape $h+2$ and squared directional
overlap $C_0$ with density $(h+1)(1-t)^h$ on $[0,1]$, independent of the
lengths by rotational symmetry and the tail calculation of Theorem 1.
Then $Y_iY_j=1/[PQ(1-C_0)^2]$, of expectation $1/(h^2-1)$.
Thus the score has mean zero and variance

$$
 \frac{h\|H\|_F^2+(\operatorname{tr}H)^2}{h^2-1}
 \le \frac{h+p}{h^2-1}\|H\|_F^2\le4\|H\|_F^2/h .
$$

This proves (2). For translations depending on independent side information
we condition first and average. Linear images and adding the same conditional
offset can only reduce TV.

### Lemma C. A weighted cycle with a right inverse on Gram changes

Fix $q\ge1$ and $k\ge2$. A cell has $4q+1$ sites indexed $-2q,\ldots,2q$.
Use a forward cyclic shift $P$ on one or several consecutive cells and
$D=SPS^{-1}$, with diagonal weights $s_x=k$ for $0\le x\le q$ and 1
elsewhere in each cell. Thus $D^i e_x=(s_{x+i}/s_x)e_{x+i}$ with indices
continued around the cycle. Fourier diagonalization gives radius 1 and
condition at most $k$.

For an array of cells, gather the $q$ Gaussian starting entries at site $x$
as one row per cell, forming a matrix $X_x$. Call $-q,\ldots,0$ the interior.
Write $W_{xy}=X_x^*X_y$ for interior blocks. Their contribution to $G$
is a linear map $\mathcal L(W)$. For $j=i+d$, $d\ge0$, only pairs
$y=x-d$ contribute, with coefficient $s_{x+i}^2/(s_xs_y)$, since their
endpoints must coincide. These interior pairs stay in the same cell.
The formula also holds when one seam between cells is weakened, since no
interior path through degree $q$ crosses that seam.

For any Hermitian block target $T_{ij}$ with $T_{00}=0$, construct $H$
with $\mathcal L(H)=T$. For $0\le d\le q$, put $t_i=T_{i,i+d}$,
$0\le i\le q-d$, and set

$$
 C_l=H_{-l,-l-d}=(t_l-t_{l-1})/(k^2-1) \quad (1\le l\le q-d),
 \qquad C_0=H_{0,-d}=(t_0-\sum_{l\ge1}C_l)/k^{[d>0]} . \tag{3}
$$

Complete by adjoints. On this diagonal the image is
$k^{[d>0]}C_0+\sum_{l\ge1} C_l+(k^2-1)\sum_{1\le l\le i}C_l=t_i$.
No other diagonals are affected. Negative indices below always mean site
offsets. The notation $[d>0]$ equals 1 when true and 0 otherwise.

### Theorem 2. A matching regime with a supplied bound

Let $0<\epsilon\le1/8$, $K\ge2$, $b=1+5\epsilon$ and $q\ge1$ integer.
It is impossible to succeed with probability at least $2/3$ on every
input of condition at most $K$ in $q$ adaptive forward queries if

$$
 r=\left\lfloor\frac{n-1}{4q+1}\right\rfloor
 \ \ge\ 8q^2+4096q^3 b^{4q}/K^2 . \tag{4}
$$

Take $r$ separate copies of the one-cell cycle from Lemma C with $k=K$,
one scalar block 0 versus $b$, and zero padding, followed by Haar conjugation.
The diagonalizers on the cycle blocks have singular values in $[1,K]$,
so the full condition bound holds. Radii are 1 and $b$. The output
moduli must be at most $1+\epsilon$ versus at least
$(1-2\epsilon)b>1+\epsilon$. This also separates relative radius estimates.

For these separate cells use the full Wishart Gram of all site matrices
concatenated horizontally, with $p=(4q+1)q$ and $h=r-p$.
Here $h\ge3q^2$ and $p\le5q^2\le2h$, so Lemma B applies. Condition on
the scalar block's starting row $v$ and padding. The Gram difference is
$T_{ij}=b^{i+j}v^*v$ for $i+j>0$, $T_{00}=0$. Extend (3) by zeros on
noninterior sites. On each diagonal the scalar coefficients of $t_i$
increase from a nonnegative value to at most $b^{2q}$. Hence
$\sum_{l\ge1}\|C_l\|_F\le b^{2q}\|v\|^2/K$ and
$\|C_0\|_F\le2 b^{2q}\|v\|^2/K$, also for $d=0$ since $t_0=0$ there.
Summing squared norms including adjoints gives
$\|H\|_F\le5\sqrt q\, b^{2q}\|v\|^2/K$.
With $E\|v\|^2=q$, (2) bounds TV by $5/64$. Lemma A now contradicts
the required difference of at least $1/3$ in the probabilities of an
output modulus above $1+\epsilon$.

In particular, let $q=\lfloor\log(nK)/(80\epsilon)\rfloor$ with natural
logarithm. Whenever $1\le q\le n^{1/8}$ and $n\ge 2^{64}$, (4) holds.
Indeed $b^{4q}\le(nK)^{1/4}$, and the required dimension is at most
$1+40n^{3/8}+20480 n^{3/4}\le n$. Thus in this regime the worst-case
complexity is $\Theta(\log(nK)/\epsilon)$ for constant success probability.
Condition (4) is the more useful finite version. No claim is made of
matching for $K=1$, all small dimensions, or the dependence on $\delta$.

### Theorem 3. No uniformly correct fast stopping without a bound

Fix $0<\epsilon\le1/8$. Any forward-only algorithm given no condition
bound that succeeds with probability at least $2/3$ on every diagonalizable
input must, for some inputs of condition at most 2, take
$\Omega(n^{1/5})$ queries in expectation, even at fixed accuracy.

Use $r=\lfloor n/(4q+1)\rfloor\ge 8q^2+4096q^4$ and a **single** cycle
of $r$ consecutive cells from Lemma C with $k=2$, length $N=r(4q+1)$.
Pad with zero and Haar conjugate. In the second ensemble multiply just
the closing edge by $\tau=4^{-N}$. The cycle now has $N$ distinct roots
of $z^N=\tau$ as eigenvalues (iterate any coordinate basis vector).
Its radius is $1/4$ and its eigenvector condition is finite. The first
ensemble has radius 1 and condition at most 2. The two allowable output
modulus intervals are disjoint.

To compare the laws expose all noninterior site matrices, and the padding.
In $\mathbb C^r$ let $P_0$ project onto the span of all their cell columns
(excluding padding), of dimension at most $3q^2$. Also expose $P_0X_x$
for interior sites. In orthonormal coordinates on the complement, the
remaining interior columns are independent standard complex Gaussians,
by conditional independence and rotational invariance. Their Gram $W$
has $p=q(q+1)$ columns and at least $r-3q^2$ rows, so $h\ge r-5q^2$
and $h\ge p+1$. All terms involving an interior and exterior start use
the same cell since starts differ by at most $q$. They are already fixed
by the exposure. Interior-interior terms split orthogonally into a known
offset and $\mathcal L(W)$. Exterior-exterior terms, even across seams,
are fully exposed. Thus each conditional Gram is a known offset plus the
same linear image of a fresh Wishart.

For clarity index rows near the closing seam by $v_x$ with $v_0$ the first
row after it, $v_{-1}$ the last before it. All sites within $q$ starts of
that seam, and all endpoints after crossing it through degree $q$, have
weight 1 and are exterior. The unweakened minus weakened offset at
$(i,i+d)$ equals

$$
 t_i=(1-\tau)\sum_{x=0}^{d-1}v_x^*v_{x-d}
     +(1-\tau^2)\sum_{l=1}^{i}v_{-l}^*v_{-l-d} . \tag{5}
$$

The first sum counts exactly one crossing and the second two crossings.
Empty sums vanish. In particular $T_{00}=0$. Apply (3).
For any two rows $E\|v_x^*v_y\|_F^2\le q(q+1)\le2q^2$.
For $d>0$ the distinct terms in the first sum are orthogonal in
mean square by independent row phases, even when two pairs share a site.
The same is true within the second sum for $d>0$. Hence
$E\|t_0\|_F^2\le2q^3$,
$E\|\sum_{l\ge1} C_l\|_F^2\le2q^3/9$ for $d>0$ and
$E\|C_0\|_F^2\le2q^3$ there. For $d=0$, Cauchy-Schwarz gives
$E\|C_0\|_F^2\le2q^4/9$. Each $l\ge1$ block has second moment at most
$2q^2/9$. Counting at most $q(q+1)/2$ such blocks before reflection gives
$E\|H\|_F^2\le 9q^4$. Thus (2), averaging and Lemma A give TV at most
$3/64$ through query $q$.

On the first ensemble the probability of stopping through $q$ and
returning modulus at least $1-2\epsilon$ is at least
$2/3-\Pr_1(\text{more than }q\text{ queries})$. On the second it is at
most $1/3$. Thus the first ensemble has tail at least $1/3-3/64$,
which implies the expected-cost claim on some fixed easy input.
Take $q=\lfloor(n/21000)^{1/5}\rfloor$ for $n\ge21000$, since
$(4q+1)(8q^2+4096q^4)\le20520q^5$. This rules out a universally valid
polylogarithmic stopping rule, even though Theorem 1 has a short
sufficient horizon on those easy inputs.

## Scope and replay

The lower bounds are for forward access only, including arbitrary complex
adaptive directions. They do not address access to the adjoint, mixed
backward error, the full outer annulus variant or the rightmost variant.
The known-bound theorem pays for the supplied bound. Uniform stopping is a
different problem from convergence after enough iterations. No optimal
exponent for the unrestricted stopping problem is asserted.

Run **python3 -B verify.py** in this directory. The deterministic finite
checks cover rational identities, block Gram translations, the seam
formula, Arnoldi support and numerical end-to-end trials. They do not
prove the probabilistic or asymptotic statements. The numerical trials
deliberately skip the full-column shortcut even when cheaper.
