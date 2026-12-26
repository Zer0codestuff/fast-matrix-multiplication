# Deterministic Schur and QZ by reversing implicit squaring

Research note, 26 December 2026

## 1. Results and scope

Write $\Vert\cdot\Vert$ for the Euclidean operator norm. Let $0<\epsilon<1/2$,
$n\ge1$, and take complex $n$ by $n$ inputs of norm at most one.
Use an absolute dyadic grid. All working real components, including
accumulators in ordinary dot products, need only $O(\log(n/\epsilon))$
bits. We count bit work, suppressing powers of $\log(n/\epsilon)$ with
a tilde. Reading and initially rounding any longer input costs extra.
One may replace the tolerance by a dyadic rounded down within a factor two.

**Theorem.** There are deterministic, bounded-work algorithms with these guarantees.

1. For one matrix $A$, find an approximate eigenpair with unit-vector
   residual at most $\epsilon$ in $\widetilde O(n^a)$ bit work.
   For an arbitrary pair $A,B$, find the analogous witness
   $\Vert(A-\lambda B)x\Vert\le\epsilon$ or $\Vert(B-\lambda A)x\Vert\le\epsilon$,
   $|\lambda|\le 6$. Here and below a unit vector can be given by a
   dyadic vector within $\epsilon$ of unit length, interpreted by normalization.
2. In $\widetilde O(n^{a+1})$ bit work compute dyadic $Q,T$ with $T$
   literally upper triangular and
   $\Vert Q^*Q-I\Vert,\ \Vert A-QTQ^*\Vert\le\epsilon$.
3. With the same cost for a pair, compute dyadic $U,V,S,T$ with both
   $S,T$ literally upper triangular and
   $\Vert U^*U-I\Vert,\ \Vert V^*V-I\Vert,\ \Vert A-USV^*\Vert,\ \Vert B-UTV^*\Vert\le\epsilon$.
   Even a pencil with identically zero determinant is allowed.

Here $a>2$ is any fixed available exponent for short exact integer matrix
multiplication with logarithmic words and polylogarithmic overhead.
Ordinary multiplication gives $a=3$ unconditionally. Section 2 also gives
a subcubic choice. No randomness, eigengap, regularity assumption,
condition estimate, arbitrary-length exact field operation or tiny
original eigenvalue relative error is involved.

**Position relative to prior work.** [BGVKS, FoCM 2023](https://arxiv.org/abs/1912.08805)
give randomized near-multiplication-time backward diagonalization at
$O(\log^4(n/\epsilon)\log n)$ precision.
[Simons workshop, Problems 3.1 and 3.3](https://arxiv.org/html/2602.05394v3)
separate deterministic shattering from randomized logarithmic-precision
Schur or diagonalization. [Colbrook, Theorem 1.1](https://arxiv.org/abs/2611.29923)
gives randomized cubic times logs Schur with logarithmic precision.
[Colbrook, Theorem 1.1 and computational model](https://arxiv.org/pdf/2611.28614v2)
give deterministic cubic times logs regularization in exact real-field
arithmetic, including unit cost on arbitrarily long integers.
Two sibling results in this repository give
[deterministic logarithmic-precision Hermitian algorithms](../deterministic-logarithmic-precision-hermitian-eigendecomposition/PROOF.md)
and [randomized general complex algorithms](../general-complex-and-definite-pencil-diagonalization/README.md)
at the short-word multiplication rate.
The present full algorithm pays an extra dimension factor. It does
not solve the cubic finite-precision version of Problem 3.1 or produce a
conditioned eigenbasis. I found no matching deterministic short-word
result in the sources checked. This is not a priority guarantee.

The forward iteration is the right-sided form of classical implicit
repeated squaring (IRS), see [Demmel, Dumitriu and Schneider, §4.2.1](https://link.springer.com/article/10.1007/s10208-024-09682-7)
and [fast inverse-free subspace algorithms](https://arxiv.org/abs/2310.00193).
The useful distinction here is what happens when the terminal solve
is ill-conditioned. A nearly null vector is lifted back through the
stored isometries, choosing between two square roots by a norm comparison.
In the other branch, a polynomial identity certifies a count from the
actual rounded factors. Neither branch needs forward stability relative
to a particular exact IRS trajectory.

## 2. Short-word primitives

Put $H=2^{\lceil\log_2(2^{16}n/\epsilon)\rceil}$ and
$\eta=H^{-60}$. Use step $u=H^{-C}$ for a sufficiently large fixed
integer $C$, depending only on the chosen multiplication implementation.
We give size and error recurrences below to justify this convention.
For example, to make any one fixed-size sequence of products of
polynomially bounded matrices accurate to $\eta$, use enough extra
constant powers of $H$. A matrix product on stored operands uses exact
integer numerator products followed by component rounding. Its norm
error is at most $2mu$ for dimensions at most $m$. A dot product adds
only $\lceil\log_2 m\rceil+O(1)$ bits to the integer product width.
Comparisons of squared norms use exact short integers. Square roots of
nonnegative dyadics, division, and normalization away from zero to any
fixed inverse power of $H$ cost polylogarithmic work by integer bisection,
including fixed extra guard bits of order $\log H$. Complex products
use four real products. All accuracy-dependent loops have length polynomial in $\log H$.

For clarity a short-word subcubic implementation follows from Strassen’s seven
block products for multiplying blocks $(a,b;c,d)$ by $(e,f;g,h)$.
Take $(a+d)(e+h),(c+d)e,a(f-h),d(g-e),(a+b)h,(c-a)(e+f),(b-d)(g+h)$
in that order. The four outputs by expansion are
$1+4-5+7,3+5,2+4,1-2+3+6$, where numbers denote products.
Pad to a power of two. Constant growth per level on the way down
and up costs $O(\log n)$ extra bits and gives $a=\log_2 7$ as an
exponent. The argument below uses only the stated short-product bound.

### 2.1. Full orthogonal elimination without pivot or rank assumptions

For a stored $m$ by $k$ matrix $F$, $k\le m\le 2k$, $\Vert F\Vert\le 128$,
obtain a stored square $W$ within $\eta$ of a unitary $W_0$ with
$\Vert\operatorname{bottom}_{m-k}(W_0^* F)\Vert\le\eta$, at
$\widetilde O(k^a)$ cost. We detail a recursive implementation to avoid
an uncharged stable QR hypothesis.

For one column and at most two rows use the exact unitary with first
column $(x,y)^t/\rho$ and second $(-\bar y,\bar x)^t/\rho$,
$\rho^2=|x|^2+|y|^2$, or identity on zero. Round entries within $2u$.
This is possible even for a tiny nonzero column by dividing its integer
numerators by their Euclidean norm using squared comparisons. One row
needs no elimination.

Fix an integer $b\ge 4$ with $6b^2<b^a$. At order $k>1$ split columns
into $\min(k,b)$ consecutive panels of widths as equal as possible.
For a panel of width $s$, use its first $s$ active
rows as pivots. Combine these rows successively with groups of $s$ lower
active rows (the last group may be smaller), by recursive elimination on the panel restricted
to those rows. Apply each returned conjugate transpose to the same rows
of the full local matrix, rounding the product. If no lower rows remain
at panel start, the entire panel can be left alone. Freeze the pivot rows
after the panel. Keep all computed entries, including small entries below
previous panels. Accumulate the corresponding full change of basis by
rounded multiplication starting at identity. The result is block upper
triangular to the requested accuracy below row $k$ in all columns.
Every panel width is at least $k/(2b)$, hence at most
$4b$ groups per panel and at most $6b^2$ calls of order at most
$\lceil k/b\rceil$. Padding local products to order $2k$ gives the
claimed cost by summing the geometric series over recursion levels.

Here are explicit stability details. Measure the error of a call by
the maximum of the distance of its stored change from the product of
the exact embedded comparison unitaries and the Frobenius norm of the
bottom residual for that exact product applied to its input.
With $q=6b^2$, if child errors are at most $e$, the computed local
matrix after $j\le q$ updates differs in Frobenius norm from the
corresponding exact product on the local input by at most
$j(512e+10(2n+2)^2u)$ while stored matrices have operator norm below
256. For this estimate take the **change** error in Frobenius norm as
well, so multiplying it by the current matrix costs at most $256e$.
The same bound works for the accumulated change. An eliminated row
group in a panel has Frobenius residual at most $e+256e+10(2n+2)^2u$
just after its update. Later groups of that panel leave it alone.
Subsequent panels rotate only below its pivot rows, preserving the
full lower residual of that column panel up to the update errors above.
Adding all group errors, all later update errors for each panel,
and the final comparison difference gives the safe recurrence
$e_{\rm parent}\le 10^5(q+1)^3(e+(2n+2)^2u)$.
The base error is at most $8u$. Depth is at most
$\lceil\log_b(2n+2)\rceil+1$, hence the bound is a fixed polynomial
in $n$ times $u$. This also closes the norm bootstrap. Along a descending
path child inputs are submatrices of partially updated matrices, so
the total possible norm increase is bounded by the depth times the
largest local update bound, made less than one by increasing $C$.
The comparison proof uses the actual child input each time, so ties
and rank losses need no continuity.

Use this routine on $[R,-L]^*$ to take the last $k$ columns
$\binom{P}{Q}$ of the change, for square blocks of order $k$.
By requesting a constant factor smaller errors it gives
```math
 \left\|P^*P+Q^*Q-I\right\|\le\eta,\qquad
 \|RP-LQ\|\le\eta.                                                \tag{1}
```
A single normalized vector can also be completed to a full unitary
within $\eta$ by $k-1$ two-row rotations of its first coordinate
with each other coordinate, updating just two rows of the accumulator
at a time for $O(k^2)$ scalar work. Each exact comparison rotation annihilates
the stored pair's second coordinate. The stored vector and accumulated
unitary stay within $O(k^3u)$ of applying the exact rotations by the
same telescoping estimate. The first column thus agrees up to phase
with the normalized input within $\eta$ (the perpendicular component
is at most $O(k^3u)$). Include a scalar phase correction if desired.

### 2.2. A terminal inverse or a short witness

For a stored square $D$ of norm at most 64 set $E=I-D^*D/128^2$.
Compute $E^N$ by squaring for $N=H^8$, to operator error $\eta$.
If its computed Frobenius norm is at least $1/2$, choose the longest
column and normalize. The corresponding exact column has norm at least
$1/(3\sqrt n)$. The singular value decomposition and
$\max_{0\le t\le1}t(1-t^2)^N\le1/\sqrt N$ imply
$\Vert D E^N\Vert\le128/\sqrt N$. Thus the normalized computed column has
residual at most $2\sqrt n(128/H^4+64\eta)$ before normalization
roundoff, using its computed length of at least $1/(2\sqrt n)$.
This leaves the residual below $H^{-2}/2$ even after rounding its
normalization to $\eta$ and interpreting the result at unit length.

Otherwise $\Vert E^N\Vert<2/3$, whence $\sigma_{\min}(D)>H^{-4}$
by $(1-t)^N\ge1-Nt$. Compute an approximate inverse with operator
error $\eta$ using
```math
  (I+E)(I+E^2)\cdots(I+E^{K/2})D^*/128^2,\qquad K=H^{12}.
```
It equals $(I-E^K)D^{-1}$ in exact arithmetic, with truncation error
at most $H^4(2/3)^{H^4}<\eta/2$. In rounded squaring the errors
satisfy $e_{j+1}\le3e_j+4nu$ while $e_j\le1$. Exact partial products
have norm at most $K$ and multiplying by an approximate factor costs
at most $3$ in error amplification. Thus with powers accurate to
$\eta/(100K^4)$ the product error, including $O(nu)$ per multiplication,
is less than $\eta/2$ after tightening $u$ if needed. These are
$O(\log H)$ products. The singular value estimate here needs only the
elementary spectral theorem for Hermitian matrices (maximize the
Rayleigh quotient on the sphere and repeat on the orthogonal complement).

## 3. Circle test

For square $A,B$ of norms at most two, $|c|\le4$, $0<r\le2$, take
$L_0=A-cB$, $R_0=rB$, kept exactly on a grid of step $u^2$
for these two inputs. The centers and radii used below
are short dyadics. For
```math
 d=12\log_2 H,\quad M=2^d=H^{12},
```
repeat for $j=0,\ldots,d-1$. Obtain $P_j,Q_j$ from (1) with
$L=L_j,R=R_j$ and set $L_{j+1},R_{j+1}$ to rounded $L_jP_j,R_jQ_j$
with norm errors at most $\eta$. All $L_j,R_j$ have norms at most
16 by (1) and the scalar recurrence $s_{j+1}\le(1+\eta)s_j+\eta$.
For any $|z|=1$ write $F_j(z)=L_j-zR_j$ and $Z_j(z)=P_j+zQ_j$.
Expansion gives
```math
 \|F_j(z)Z_j(z)-F_{j+1}(z^2)\|\le3\eta,\qquad
 \|Z_j(z)\|\le\sqrt{2(1+\eta)}.                                   \tag{2}
```
Moreover for every unit vector $v$,
```math
 \tfrac12(\|Z_j(z)v\|^2+\|Z_j(-z)v\|^2)
 =\|P_jv\|^2+\|Q_jv\|^2\ge1-\eta.                                 \tag{3}
```
Apply Section 2.2 to $D=F_d(1)$.

### 3.1. Reverse the squarings on a witness

Start with $w=1$ and the witness $v$ for $D$. At decreasing $j$,
choose the square root $z$ of $w$ maximizing $\Vert Z_j(z)v\Vert$ among
the two choices. Replace $v$ by the normalized image and $w$ by $z$.
In exact vector arithmetic the new residual is bounded by the previous
residual plus $3\eta$, all divided by $\sqrt{1-\eta}$.
The following rounding details avoid a requirement to store an algebraic
number of high degree.

Conceptually represent $w$ by an integer index modulo $2^\ell$ after $\ell$ steps,
with $w=\exp(2\pi i k/2^\ell)$. Its roots have indices $k,k+2^\ell$
at the next step. Approximate each to $\eta$ in polylogarithmic work.
Here is a direct implementation. For a stored approximation $a+ib$
to $w$, use $x=\sqrt{(1+a)/2}$ and $y=b/(2x)$ if $a\ge0$.
Otherwise use $y=\operatorname{sign}(b)\sqrt{(1-a)/2}$ with
positive sign on zero and $x=b/(2y)$. Return both signs of $x+iy$.
Using the selected formula with the exact real and imaginary parts
gives the exact root pair, even if a rounded sign differs (hold
the selected sign of the square root fixed). The denominator before
doubling is above $1/2$ while the input error is below $1/8$.
The square-root difference formula and the quotient rule bound the
next error by $20$ times the previous error plus $100u$. After $d$
steps this is below $\eta$ with the stated guard. Equivalently track
the exact chosen branch symbolically. No numerical evaluation of
$\pi$ is needed.

Interpret each stored vector as normalized for analysis. Compute the
two candidates from that vector to norm error at most $10\eta$,
compare their squared norms exactly and store the normalized winner
to error $\eta$. By (3) the selected exact image has norm at least
$1-30\eta$ and the new interpreted vector differs from its normalized
exact image by at most $60\eta$ (normalizing inputs of norm above
$1/2$ costs at most four times their distance). The residual obeys
```math
 e_{\rm new}\le (e_{\rm old}+3\eta)/(1-30\eta)+2000\eta .
```
Starting below $H^{-2}/2$, this yields residual less than $H^{-2}$
after $d$ steps, including rounding $\lambda=c+rw$ to $10\eta$.
Thus we have a normalized right witness for $A-\lambda B$ with
$|\lambda|\le6+10\eta$ (the centers below actually have modulus
less than $\sqrt{10}<4$). No test involves the exact condition of a previous step.

### 3.2. A successful solve proves its own count

Suppose $\Vert D^{-1}\Vert\le H^4$ and the algorithm has the approximate
inverse. For each $M$-th root of unity $z$ define the **analysis-only**
polynomial
```math
 W(z)=Z_0(z)Z_1(z^2)\cdots Z_{d-1}(z^{2^{d-1}}).
```
Its degree is at most $M-1$. Every consecutive subproduct has norm
at most $2\sqrt M$. Telescoping (2) gives
```math
 \|F_0(z)W(z)-D\|\le6d\eta\sqrt M=:\rho .
```
In particular $\rho H^4<1/2$. The square product is invertible
by the geometric inverse series. Hence for **every** grid point
```math
 \|F_0(z)^{-1}\|\le4H^{10},\qquad
 \|F_0(z)^{-1}-W(z)D^{-1}\|\le4H^{10}\rho H^4.                   \tag{4}
```
Averaging over the grid annihilates every nonconstant monomial of
$W$. Also $\Vert L_d-L_0W(0)\Vert\le 2d\eta$ by the update errors and (1).
Consequently the computed real part of
$\operatorname{tr}(L_d\widehat{D^{-1}})$ differs from the real part of
```math
 \frac1M\sum_{z^M=1}\operatorname{tr}(L_0 F_0(z)^{-1})           \tag{5}
```
by at most $n(16\cdot4H^{14}\rho+2d\eta H^4+17\eta)<1/16$,
including product rounding. In particular no $M$-point loop is needed.

Let $p(t)=\det(L_0-tR_0)$. It is nonzero as a polynomial by (4),
even when $B$ is singular. Every root $\xi$ has distance at least
$1/(16H^{10})$ from every grid point, by applying (4) to a unit
null vector at $\xi$ and using $\Vert R_0\Vert\le4$. The closest grid point
to its radial projection is within $\pi/M$ of that projection, so
$\big||\xi|-1\big|\ge\gamma=1/(32H^{10})$ (also true for $\xi=0$).
By differentiating the determinant column by column,
$\operatorname{tr}(L_0F_0(z)^{-1})=k-zp'(z)/p(z)$ for block order
$k$. Factor $p$ over the complex numbers with multiplicities. For
each root, the average of $z/(z-\xi)$ is $1/(1-\xi^M)$, by the
finite geometric series. This differs from the indicator of
$|\xi|<1$ by at most $2\exp(-M\gamma/2)$, from
$1-\gamma\le e^{-\gamma}$ and $1+\gamma\ge e^{\gamma/2}$.
The total error is less than $1/16$. Thus
```math
 \operatorname{round}\big(k-\Re\operatorname{tr}(L_d\widehat{D^{-1}})\big)
```
counts exactly the finite eigenvalues in $|\lambda-c|<r$, with
algebraic multiplicity, for the current stored pencil. The determinant
and roots were never computed. At $r\le H^{-12}$ this branch must
count zero. Indeed any root of modulus below one would imply
$\sigma_{\min}(F_0(1))\le2\Vert R_0\Vert\le4H^{-12}$, contradicting (4).

## 4. Finding a witness and assembling the factors

For an ordinary block $A$ use $B=I$, initially with the open disk of
center zero and radius two. In the applications below $\Vert A\Vert<2$,
so there is a root inside.

For a pair, test both $(A,B)$ and $(B,A)$ on the radius-two disk
until a witness or positive count is obtained. If the determinant
polynomial vanishes identically the solve branch is impossible. Otherwise
either there is a finite root of modulus below two, or there is a
reciprocal root inside the second disk, including zero when the first
polynomial has degree less than the block order. This follows by
$\det(B-tA)=(-t)^k\det(A-t^{-1}B)$ for $t\ne0$.
Retain the successful orientation.

Given a disk of center $c$ and radius $r_{\mathrm{p}}$ known to contain
a root, set $r=r_{\mathrm{p}}/2$ and test the twelve disks of radius $r$
with centers $c+(r/2)(p+\mathrm i q)$ for $p,q\in\{-3,-1,1,3\}$ with
$p^2+q^2\le10$, in fixed order, where $\mathrm i^2=-1$. They cover the
closed parent disk $|z-c|\le r_{\mathrm{p}}$. Indeed, rescale to
$x^2+y^2\le1$ and by symmetry take $0\le y\le x\le1$; we want a center
in $\{(1/4,1/4),(3/4,1/4)\}$ within squared distance less than $1/4$.
If $x\le1/2$ then $|x-1/4|,|y-1/4|\le1/4$, giving distance squared at
most $1/8$ to $(1/4,1/4)$. If $x>1/2$ and $y\le1/2$, the same bound
holds to $(3/4,1/4)$. If $1/2<y\le x\le1/\sqrt2$, then
$(x-3/4)^2+(y-1/4)^2\le(x-3/4)^2+(x-1/4)^2=2(x-1/2)^2+1/8\le2(1/\sqrt2-1/2)^2+1/8<0.22$.
Finally, if $x>1/\sqrt2$ and $y>1/2$, then $x\le\sqrt{1-y^2}<\sqrt3/2$
so $|x-3/4|<\sqrt3/2-3/4<0.12$, while $0<y-1/4\le\sqrt{1-x^2}-1/4<1/\sqrt2-1/4<0.46$,
giving distance squared below $0.12^2+0.46^2=0.226<1/4$.
(Maximizing for fixed $x$ at $y=\sqrt{1-x^2}$ gives squared distance
$13/8-(3x+\sqrt{1-x^2})/2$; the parenthesized concave expression on
$[1/\sqrt2,\sqrt3/2]$ achieves its minimum $2\sqrt2$ at $x=1/\sqrt2$,
yielding the sharper maximum $13/8-\sqrt2<0.211<1/4$.)
Return any witness immediately. Otherwise descend into the first
positive count. Containment of the child in its parent is unnecessary.
Each step shifts the center by at most $\frac{\sqrt{10}}{4}r_{\mathrm{p}}$,
so from the radius-two start the centers stay within $\sqrt{10}<4$ of
zero, keeping $|c|\le4$ and $|\lambda|\le\sqrt{10}+2<6$. By the last
observation of Section 3.2 this process terminates with a witness within
$O(\log H)$ rounds. There is no need to identify the original eigenvalue
represented by a witness.

For the theorem round initial data once to norm error at most $\eta$.
Use the fixed $H$ based on the original dimension at every stage.
Maintain a stored full transformed matrix (or both matrices) and
stored accumulated unitary factors, starting at identity. For a trailing
block of order $k>1$ do the following.

* In the ordinary case complete the returned vector to a unitary change
  $V_0$ up to the error of Section 2.1. Use that same change on both
  sides. The bottom $k-1$ entries of the new first column in the
  exact comparison have norm at most $H^{-2}+10\eta$, by projecting
  away the first column and using $\Vert A\Vert<2$.
* In the pair case let $C,D$ denote the selected order of the two
  current blocks, so $\Vert Cx-\lambda Dx\Vert<H^{-2}$ for the normalized
  witness. Use a right completion as before. Compute $y=Dx$ to
  norm error $\eta$. If $\Vert y\Vert\le H^{-2}$ take the left change to be
  identity. Otherwise complete $y/\Vert y\Vert$ on the left. In either
  case the left projection away from its first column leaves at most
  $H^{-2}+5\eta$ of $Dx$, hence at most
  $H^{-2}+6(H^{-2}+5\eta)$ of $Cx$. The right completion error adds
  at most $2\eta$ to each. Neither the order of the output pair nor
  the meaning of its left and right sides is swapped.

Embed the changes by identity on frozen indices. Apply the stored
changes to the **full** current matrices and postmultiply the accumulated
bases, rounding every product with norm error at most $\eta$. Set
the bottom $k-1$ entries of the newly processed column to zero.
Previously zero entries remain exactly zero by the embedded block
structure. Finish at $k=1$.

Here is the error ledger. For either full current matrix $S$, the
unmasked computed transform differs from $U_0^* S V_0$ by at most
$10\eta$ for $\Vert S\Vert\le2$, by expanding the two products and using the
unitary comparison distances. Zeroing the column therefore gives a
one-step difference at most $10H^{-2}$, by the column bounds. Products
of comparison unitaries are exactly unitary, so after $j$ steps the
difference from the original in those coordinates is at most
$\eta+10jH^{-2}$. This proves inductively the strict norm bound below
two. Each stored basis differs from the corresponding exact product by
at most $3j\eta$ by telescoping one update at a time while the stored
norm is below two, also closing that bound. The Gram errors are at most
$9n\eta$ and the residuals with the actual stored bases at most
$\eta+10nH^{-2}+20n\eta<\epsilon$. For the single-witness claim,
initial rounding adds at most $7\eta$ to the interpreted residual.
The argument also gives nearby exact unitary comparison factors.

Each circle test uses $O(\log H)$ calls to short-word products and
full orthogonal elimination, plus short scalar work. Each deflation
uses $O(\log H)$ circle tests, plus full updates. Summing over the
$n-1$ deflations proves the work bounds in Section 1. The error
recurrences all have fixed polynomial losses. In particular no accuracy
request from a later circle or deflation is propagated backward through
earlier ones. The fixed grid exponent can be chosen once, for example
by bounding the QR recursion with the geometric sum of its displayed
multiplier and adding 500 to the resulting exponent in $H$ for all other
arithmetic. All loop indices and even the integer representing a root
of unity index fit in $O(\log H)$ bits.

## 5. Limits

This is a normwise backward theorem. An unperturbed defective eigenvalue
can be far from a reported shift. The construction provides no
eigenbasis conditioning or simultaneous eigenvalue separation guarantee.
A count on one successful circle does not imply a balanced split.
A witness may account for only a single column. Removing the extra
factor $n$ from sequential deflation remains open in this argument.

## 6. Reproduction and verification scope

Run `python3 -IB verify.py` in this directory. The script uses Python
integers for complex fixed-point arithmetic and only uses a floating
logarithm for human-readable output. It evaluates exact squared
Frobenius errors from unrounded numerator products on the stored
factors. This upper bounds every stated operator error. Every lift
is also checked by an exact normalized residual inequality. All
triangular masks and checks are active even under Python optimization.

For order two and tolerance $2^{-8}$ the script uses the theorem's
depth 300 with 1800 fractional bits, checks three unit Jordan circle
probes and a shifted defective Schur run. It directly verifies (1)
on all 57300 levels of those calls and checks the inverse residual or
terminal witness. The other small examples use a shortened schedule
of depth 120 and 320 fractional bits. They include a unitarily hidden
nilpotent, a cluster with $2^{-100}$ spacing, a cyclic perturbation
of size $2^{-140}$, a boundary-cover regression at $0.95+0.25\mathrm i$,
regular and singular pencils, and zero inputs.
All twelve decompositions pass the $2^{-12}$ output check. The largest
observed defect is approximately $4.03\times10^{-11}$. There were 2750
circle tests with 2717 counts and 33 lifts, including 101 negative
square-root choices across the lifts.

These are finite regression checks. The code uses elementary Givens
rotations, measured guard widths, and rounds the initial circle pencil
to its working grid. The theorem permits extra initial bits to preserve
that pencil exactly. The script does not benchmark fast multiplication,
run every test at the conservative proof precision or certify the
asymptotic argument by experiment.
