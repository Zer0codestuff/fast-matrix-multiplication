# Deterministic cubic Schur and QZ with O(log(n) log(n/e)) working precision

Research draft, 27 December 2026, based on the FMM checkout at `eeb7b7ef8`. No priority claim or independent certification is implied.

## 1. Claim and scope

**Theorem.** For every complex contraction of order $n \ge 1$ and $0 < e < 1/2$, deterministic backward Schur decomposition takes $\widetilde O(n^3)$ bit operations with $O(\log(n)\log(n/e))$ working bits per real component, including guard bits (in particular at most $O(\log^2(n/e))$ bits everywhere, and linear in $\log(1/e)$ for fixed $n$). The same holds for simultaneous backward triangularization (QZ) of **any two** such matrices, including singular pencils with $\det(A - \lambda B) \equiv 0$.
The tilde hides powers of $\log(n/e)$. Charge separately for reading and initially rounding longer data. One may supply the tolerance rounded down dyadically within a factor two. For one matrix it returns dyadic $Q,T$ with $T$ literally upper triangular and both $\|Q^*Q-I\|,\|A-QTQ^*\|\le e$. For arbitrary $A,B$ it returns dyadic $U,V,S,T$ with both triangular factors upper triangular, both Gram defects at most $e$, and $\|A-USV^*\|,\|B-UTV^*\|\le e$, including singular pencils. Norms are Euclidean operator norms unless specified.

This collapses the working precision from $O(\log^{24}(n/e))$ bits in the [polylogarithmic-precision cubic path algorithm](../deterministic-cubic-polylog-precision-schur-and-qz/PROOF.md) down to $O(\log(n)\log(n/e))$ bits while keeping $\widetilde O(n^3)$ deterministic bit work and self-contained elementary primitives. The five new mechanisms are in Sections 2 through 6:

* **Single conditioning loss for a tree (§3.1):** A merge error is inserted directly on the two surviving sites before elimination, so all descendant residuals coexist in one full path and incur only one constant-power inverse conditioning loss rather than depth-exponential amplification.
* **Base loads and single cutoff correction (§4.1-§4.2):** Short paths carry only base loads and their pairings $(L, Q)$. One small inverse $Z_c = (I + Z Q_{UU})^{-1} Z$ at the cutoff $m$ updates both the endpoint matrix and all probe loads simultaneously.
* **Long paths in raw coordinates without orthogonalization (§4.3):** Endpoint corrections stay in raw, possibly dependent coordinates $V$, and local core errors are interpreted as quadratic forms on $y_j = V^* x_j$ with two free outer variables controlling even the kernel of $V$.
* **Exact dyadic binomial filter and bottom-up two-site projector (§5-§6):** Choosing $p$ to be a power of two makes $t_j$, $q_i$, and the filter weights $a_i = (-1)^{i-1} t_j^2 \binom{2p}{p}\binom{p-1}{i-1}$ literally exact dyadic rationals computable in $\le 4p$ bits without factorials or $p$-term denominator products; on successful cuts, extracting $(D^{-1}_{0,0}, D^{-1}_{0,1})$ via a bottom-up $(0,1)$ two-site Schur complement eliminates top-down midpoint amplification.
* **Dimension-scaled resolvent inheritance (§2, §6):** Tightening the depth threshold by $N_0^{-20}$ per level instead of $H^{-20}$ reduces the required parameter $p$ from $\Theta(\log^2(n/e))$ to $\Theta(\log(n)\log(n/e))$.

This result guarantees neither shattering nor a conditioned eigenbasis, and does not settle [Simons Problem 3.1](https://arxiv.org/abs/2602.05394v3). [Colbrook's deterministic regularization](https://arxiv.org/pdf/2611.28614v2) gives cubic times logs in an exact real-field model allowing long integers. [Colbrook's logarithmic-precision Schur algorithm](https://arxiv.org/abs/2611.29923v1) is randomized. See also [Demmel, Dumitriu and Schneider](https://arxiv.org/abs/2310.00193v4) on fast deflating subspaces, [Banks, Garza-Vargas and Srivastava](https://arxiv.org/abs/2205.06810) on conditioned shifted QR, [BGVKS](https://arxiv.org/abs/1912.08805) on randomized short-word diagonalization, [Sobczyk](https://arxiv.org/abs/2410.21550) on Hermitian eigendecomposition, and [Bini, Massei and Robol](https://arxiv.org/abs/1608.01567) on decay for quasiseparable cyclic reduction.

## 2. Scales and elementary arithmetic

Write $L=\lceil\log_2(2^{32} n/e)\rceil$, $H=2^L$, $k_n=\lceil\log_2(2n)\rceil$, $N_0=2^{k_n}$, and choose the power of two
$$
 p=2^{\lceil\log_2(10000 L k_n)\rceil},\qquad 10000 L k_n \le p < 20000 L k_n.
$$
Set $M=2^p$, $R=M^{10}$, $W=M^{10^8}$, $u=W^{-10^7}$, and $b=\log_2 W=10^8 p$. Note that $L \ge 34$, $k_n \ge 1$, $p \ge 340000$, and every grid value of magnitude at most $W^{100}$ has $O(b)=O(\log(n)\log(n/e))$ working bits. At geometric depth $j \le 40L$ use the exact dyadic threshold
$$
 t=t_j=H^{-20} N_0^{-20j}.
$$
Since $\log_2(1/t_j) = 20L + 20j k_n \le 20L + 800 L k_n \le 820 L k_n$ and $820 L k_n + 8L < 1000 L k_n \le p/10$, we have both $M^{-1/10} \le t_j \le H^{-20}$ and $t_j H^{-8} \ge M^{-1/10}$ at every depth $j \le 40L$. Moreover, since $p$ is a power of two, every regularization $q_i = t^2(1 + i/p)$ ($1 \le i \le p$) is an exact dyadic rational on the grid $u$.

All comparisons may break exact ties by the first index. Non-dyadic divisions in formulas below are rounded on input to the grid, with their roundoff included in the first local update. A failed cut costs at most $20t$ in backward error and removes one column at the same depth. A successful cut has least singular value at least $t$ on its whole circle. Subsequent depths spend much smaller errors. All large loops over a symbolic path of length $M$ are eliminated.

Use nearest absolute grid $u$ on components, enforcing Hermitian symmetry where appropriate. Matrix products on stored operands use exact integer numerators then round, with norm error at most $2du$ for dimensions at most $d$. Scalar dot accumulations add $O(\log d)$ bits to product widths. Words of length $O(b)$ split into logarithmic limbs or multiply via fixed square integer multiplication at exponent $a = 12/5$ (proved in Section 9), which adds only $O(\log n)$ bits per level. A product with all three dimensions at most $N$ and one at most $s\le N$ costs $\widetilde O(N^2 s^{a-2})$ by tiling in squares of side $s$. One need never store a dense path of length $M$.

We record elementary implementation details to fix the numerical model. Fixed constants in all powers below are deliberately excessive.

* Scalar ratios and square roots to grid accuracy use integer comparison and bisection. Logs of positive scalars use binary scaling to $[1,2]$ and $2\sum_{k\ge0} y^{2k+1}/(2k+1)$ for $y=(x-1)/(x+1)$, including $x=2$. The tail after $10^7 b$ terms is below $u$. The accumulated roundoff is below $u^{1/2}$ for arguments between $2^{-100b}$ and $2^{100b}$ by geometric summation. Twists of modulus one are tracked by successive signed square roots starting at one. Use $x=\sqrt{(1+\Re z)/2}, y=\Im z/(2x)$ for nonnegative real part, otherwise $y=\pm\sqrt{(1-\Re z)/2}, x=\Im z/(2y)$, taking both global signs. For the selected formula the large component exceeds $1/2$ even on exact inputs within $1/8$ of the stored data. The difference of squares and quotient bounds give error recurrence $20d+100u$ for previous error $d$. Thus $p$ choices and polynomially many in $n$ ordinary powers below give errors below $u^{1/2}$. There is no branch sensitivity since both signs are available.
* For $\|D\|,\|D^{-1}\|\le W^{20}$ use $E=I-D^*D/W^{42}$, then the product of $I+E^{2^i}$ for $0\le i<100b$, followed by $D^*/W^{42}$. It equals $(I-E^{2^{100b}})D^{-1}$ by telescoping. The tail is at most $W^{20}\exp(-W^{18})<u$. The powers are contractions. Errors in squaring grow by at most three plus $2Nu$ while below $1/4$, with initial error below $W^{50}u$. Partial products have norm at most $W^{100}$. A telescoping product difference with computed factors bounded by three gives total error below $W^{1000}u<u^{1/3}$. This gives inversion in square work times logs. We use $\|D'^{-1}-D^{-1}\|\le2\|D^{-1}\|^2\|D'-D\|$ when $\|D^{-1}\|\|D'-D\|\le1/2$, by geometric summation.
* For a positive pivot, sum scalar logs of the eigenvalues represented by the following Hermitian algorithm. Here the exact pivot and inverse have norm below $M^{10}$. By the subspace Rayleigh characterization the eigenvalues move by at most the representation error. Thus the log determinant on the stored pivot has error below $W^{-90}$. The determinant computation needs no recursive inverse error estimate.
* We need Hermitian diagonalization at square rate for norms at most $W^{10}$, to additive representation and basis errors $W^{-100}$, with an exactly unitary comparison basis. The following construction also works with any of the fixed constant powers below. Scale to norm at most $1/2$. For a shifted, scaled Hermitian input in $[-1,1]$ iterate $f(x)=(3x-x^3)/2$. It preserves this interval, increases absolute values below $1/2$ by a factor at least $11/8$ and then squares the error to the chosen sign up to a factor $3/2$. At distance $g=W^{-300}$ from a threshold, $10000b$ steps after division by 4 give sign error below $W^{-1000}$. On matrices the product difference identity gives roundoff recurrence $d'\le10d+100Nu$ while $d<1/4$, so since $10^{10000b} u < 2^{(33220 - 10^7)b} \ll W^{-900}$, actual error is below $W^{-900}$. The rounded trace of half of identity plus half of sign counts values above the threshold to within a buffer $g$ on either side. Indeed all other contributions are within $W^{-900}$ of zero or one and the ambiguous ones lie within that error of $[0,1]$.
* To cut an interval of width at least $W^{-200}$, start with its middle half. Within a current interval take the two subintervals at fractions $[1/8,2/8]$ and $[6/8,7/8]$. Difference the counts taken $g$ outside each end. These upper bounds count at most the points in the respective $2g$ enlargements, disjoint and internal. Choose the smaller bound, at most half the previous bound. In at most $\lceil\log_2(N+1)\rceil$ steps one has an empty interval of width above $100g$. Thus sign gives an orthogonal projector to $W^{-890}$ at the midpoint. The same procedure works in any fixed subinterval, in particular inside $[1/3,2/3]$.
* Here are details of converting such a projector to a frame. For an exact projector $P=(A,C;C^*,B)$ on two coordinate halves, take the eigenspaces $A>h,B>1-h$ for $1/3<h<2/3$ separated by the preceding search (use both spectra, reflecting the second). Project these two coordinate frames by $P$. They have mutually orthogonal images since $AC=C(I-B)$, and minimum singular value at least $1/\sqrt3$. A missed range vector lies in the two low halves, where the cross term also vanishes by the same identity, so its Rayleigh quotient is at most $2/3$, impossible. Recursively extract frames of the two threshold projectors by coordinate halving. At each call interpret its stored Hermitian input by its exact half-threshold projector. If the input is within $W^{-880}$ of a projector, this interpretation is within $2W^{-880}$ of the input by scalar eigenvalue rounding. To avoid a gap loss at each level, choose thresholds on the **stored** principal halves. The interpreted halves still have the gaps up to $2W^{-880}$. Their selected projectors differ from the stored-half exact selections by at most $10N W^{-880}/g$ by taking matrix elements of the difference of the two eigenvalue equations between opposite groups and dividing by the gap. The next recursive inputs are sign evaluations on the stored halves, again within $W^{-890}$ of projectors. For equal-rank projectors at distance $v<1/4$, projecting a frame and multiplying by its inverse Gram square root moves it by at most $3v$, since the Gram loss is at most $v^2$. Normalize the union of projected frames by this same operation. On Gram spectra in $[1/4,2]$ use the binomial series of $(1-x)^{-1/2}$ at $I-G/2$, divided by $\sqrt2$. Coefficients start at one with ratio $(2k+1)/(2k+2)$, so $100000b$ terms suffice to $W^{-900}$ with rounded Horner evaluation by contraction. The power difference bound sums to at most $\sum_{k\ge1} k(7/8)^{k-1}=64$, giving a frame error recurrence bounded by $10^5$ times the child maximum plus $W^{-570}$. At scalar leaves use rounding to zero or one. Over coordinate depth $\lceil\log_2 N\rceil \le k_n$, since $10^{5 k_n} \ll W^{20}$, this gives error below $W^{-550}$. Extract the complementary frame as well. This recursion uses only sign and normalization, no recursive spectral diagonalization of principal halves.
* Split the Hermitian matrix by those frames, masking the off-diagonal blocks. With exact comparison frames aligned to the selected spaces the computed children differ from the exact blocks by at most $W^{-540}$. Enlarge retained spectral intervals by that amount per side (ordered eigenvalues change by at most the norm error by the subspace Rayleigh quotient characterization). Start at $[-1,1]$, stop at width $W^{-200}$, and use interval midpoints. The shrinkage is at most $3/4$ plus $2W^{-540}$, giving $O(b)$ levels. Errors of unitary changes and masked blocks add by telescoping with the maximum over disjoint children per level. After undoing scaling this proves the claimed tolerances. The Hermitian spectral theorem used here follows by maximizing a real Rayleigh quotient on the sphere and repeating on its orthogonal complement. Coordinate recursion halves dimension, spectral levels have total order at most the parent order, and all other loops here are polylogarithmic. This proves the square-rate assertion.

## 3. The path estimate

At a node of order $N$ let $Y=A-cI$, $\|Y\|\le100$, and $0<r\le40$. For $1\le i\le p$ put $q_i=t^2(1+i/p)$. On a path of $d$ edges take the energy
$$
 \sum_{h=0}^{d-1}\left(\|Y x_h-r x_{h+1}\|^2+
 \tfrac{q_i}{2}(\|x_h\|^2+\|x_{h+1}\|^2)\right).
$$
Minimize over interior sites. Write its endpoint matrix as $S_d=(D_d,C_d;C_d^*,E_d)$. We suppress $i$. Its spectrum stays in $[t^2/2,2^{16}]$ by minimization and by setting all interior sites to zero. Merge two paths $S_{d_1}, S_{d_2}$ at their common site with $J=E_{d_1}+D_{d_2}$:
$$
 D_{d_1+d_2}=D_{d_1}-C_{d_1}J^{-1}C_{d_1}^*,\quad
 E_{d_1+d_2}=E_{d_2}-C_{d_2}^*J^{-1}C_{d_2},\quad
 C_{d_1+d_2}=-C_{d_1}J^{-1}C_{d_2}.
$$
For identical paths ($d_1=d_2=d$), the log determinant of the interior normal matrix doubles with an added $\log\det J$, starting at zero. These are block elimination identities. For $x_d=\zeta x_0$, $|\zeta|=1$, the inverse of
$$
 T_d(\zeta)=D_d+E_d+\zeta C_d+\bar\zeta C_d^*
$$
is the mean of $(F(z)^*F(z)+q_i I)^{-1}$ over $z^d=\zeta$, $F(z)=Y-rzI$. Indeed the twisted shift has orthonormal columns of modes $(1,z,\ldots,z^{d-1})/\sqrt d$ by the geometric series, and block zero of the inverse is the inverse Schur complement. This includes $d=1,2$.

### 3.1. A single conditioning loss for a tree

We use the following error rule also for nonuniform subintervals. Charge an output residual in a Schur complement to an additive change on the surviving variables **before** elimination. This works since inserting a form independent of the eliminated variables commutes with minimization. Iterating the identity, even with repeated identical children, realizes every computed endpoint matrix as one exact elimination on the full path with all descendant residuals inserted. A tree with $d\le M$ leaves has fewer than $2M$ terms counting multiplicity. Identification of ends with a unit twist costs at most two in norm. The same argument applies to linear loads, or to pairings of loads, by adjoining free variables that are never eliminated. Only the minimized block needs to be positive definite.

For clarity, if the full array has norm at most $M^h$, $h\ge1$, and the interior inverse has norm at most $M^h$, changing the array by $v\le M^{-2h}$ changes its Schur complement by at most $M^{6h}v$. Expand $A-BD^{-1}B^*$ by replacing one factor at a time and use Section 2's inverse bound. The same bound holds for every principal elimination with these hypotheses, even in the presence of free variables. Thus no power proportional to the depth occurs. If one more pivot is eliminated, its inverse before that elimination is bounded by the inverse of the larger interior matrix, by the block inverse identity. This justifies induction on the tree with the same bounds for the next local calculation.

For the dense base paths and the successful and terminal cycles below, take $h=5$. The full normal matrix norm, interior inverse norms and any full cycle inverse used are below $M^3$ by the energy or Fourier bounds (for unpenalized paths use the containing cycle for the interiors). A single unit load matrix, if present, respects $M^5$. Exact endpoint quantities are bounded by $M^{20}$. With perturbed children within $W^{-100}$, a dense merge has additive residual below $u^{1/4}$ relative to the **stored children**. Indeed it uses fewer than 40 sums, adjoints, products or inversions, all intermediates below $M^{100}$, with per-operation additive error at most $2u^{1/3}$ and multiplier below $M^{210}$ by the product and inverse rules. Include initial formation roundoff here. The preceding rule gives error below $u^{1/5}$ through all levels, closing the induction. Pivots used in the log recursion have norm and inverse norm below $M^{10}$ directly by minimization and the interior bound. The additive log errors sum with multiplicity at most $2M$, hence total error below $W^{-80}$, including the pivot perturbations by the scalar log derivative. This is ample for secants with spacings above $M^{-2}$ and values below $M^4$.

### 3.2. One radius at every short scale

Take a batch of order $N$, with parameters
$$
 m=2^{\lfloor(29/100)\log_2 N\rfloor},\qquad
 K=\lfloor N^{2/5}\rfloor .
$$
Take $m=2$ if smaller. For the finitely many very small orders direct dense operations suffice. All powers for parameter choices can use integer comparisons. In particular
$$
 Km=O(N^{0.69}),\qquad N/m=O(N^{0.71}).
$$
A wide array below has at most $w=O(p^{12}N^{0.71})$ columns. A fresh array at path length $d\le m$ has $O(d)$ columns. These are size bounds, independent of any linear independence. Products of three dimensions at most $O(N)$ with **two** dimensions at most $w$ cost $\widetilde O(N w^{a-1}+w^a)=\widetilde O(N^2)$ by square tiling, since $1+0.71(1.4)=1.994$. This bound still applies if a dimension is a polylogarithmic multiple of $N$. A dense $N$ by $N$ times a wide array is **not** included. We specify every place where a dense operator is needed.

Choose $r$ in $[63s/4,65s/4]$ with $H^{-4}\le s\le 2$ a dyadic of $O(L)$ bits. First consider an arbitrary power of two $2 \le m' \le \max(2,N)$ in the following determinant inequality.

Here is the proof. Let $B(r)$ map the $m'-1$ interior sites to the $m'$ edge residuals with endpoints zero and to $\sqrt{q_i}$ times each interior site. Give edge row $h$ weight $h$ and penalty row $h$ weight $h$. Then $B(re^v)$ is obtained by multiplying each row by $e^{-hv}$ and each site column by $e^{hv}$. Thus $f_i(x)=\log\det(B(e^x)^*B(e^x))$ is convex, with slopes between zero and $2(m'-1)N$. Indeed the determinant is the sum of squared maximal minors by determinant expansion. Each minor is a single monomial of degree between zero and the column count by the scaling, and the log of the sum has second derivative the weighted variance of the powers.

Take $P=B(B^*B)^{-1}B^*$ at the central radius. For $k$ orthonormal row directions on edge zero and $k$ on edge $m'-1$, let $Z$ be their $k$ by $k$ cross compression of $P$. For every $v>0$,
$$
 |\det Z|\le \exp\left(\tfrac12[f_i(x+v)+f_i(x-v)-2f_i(x)]-k(m'-1)v\right). \tag{1}
$$
Rotate rows within edges so these are coordinate lists $I,J$ in that order. Normalize columns to an isometry $U$ by a common right factor. For lists $S$ of $(m'-1)N-k$ distinct row indices, in increasing order, one has
$$
 \det P_{I,J}=\sum_S \det U_{I\,S}\ \overline{\det U_{J\,S}} .
$$
For a direct proof expand the two determinants on their first $k$ rows. Summing products of complementary minors over $S$ gives Kronecker deltas by applying determinant multiplication to the corresponding columns of $U^*U$. Repeated rows give zero. In this sum replace the first matrix by its positive tilt and the second by its negative tilt, keeping the same normalizing right factor. Each product gains $\exp(k(m'-1)v)$ because common rows and column weights cancel. Cauchy-Schwarz and the sums of **all** squared maximal minors give (1). Choosing singular directions bounds the product of the first $k$ singular values of $P_{0,m'-1}$. Finally $C_{m'}$ is the cross term between the two endpoint residual maps after applying $I-P$, so $\sigma_k(C_{m'})\le 4000\sigma_k(P_{0,m'-1})$ by projecting away the leading $k-1$ terms. Endpoint penalties contribute no cross term.

Return to the batch cutoff $m$. A superscript zero refers to the matrix at batch start.

At setup obtain, for every dyadic $2\le d\le m$ and every regularization, a factorization of $C_d^0$ to error $W^{-3/2}$ with width at most
$$
 b_d=\min(N,\lceil10^{10}p^{10}N/d\rceil).
$$
Use $b_1=N$. Here are details showing that a *single* radius suffices. Apply the secant search to $f=\sum_{i,d} f_{i,d}/d$ using the functions of this section for each path length. Its slope is between zero and $2p^2N$ since there are at most $p$ lengths. Take a fine grid of $G=2^{\lceil\log_2(10^6 p^2 m)\rceil}$ equal radius steps. Consecutive log spacings are in $[1/(100G),1/G]$. Store an interval of **indices of secants**, initially 1 through $G$. For index difference $D\ge100p$, discard $\lfloor D/(10p)\rfloor$ indices at each end and bisect the remaining index difference as equally as possible, sharing the middle index. Keep the half with smaller estimated endpoint slope increase. Use absolute slope errors $1/100$ as before. Stop when $D<100p$ and take a grid vertex in the retained interval between its extreme secants.

At step $h$ before stopping, the slope increase is at most $2p^2N/2^h+1$ by monotonicity and the halving comparison. The index difference is at least $G/(4\cdot2^h)$ and at most $2G/2^h$. Indeed each retained difference lies between $(1-1/p)D/2$ and $D/2$ while $D\ge100p$, and the depth is less than $p/2$ since $\log_2 G<p/2-2$. The final point has log distance at least $1/(10^5 p\,2^h)$ from the internal ends of both extreme secants of every such ancestor, by the discarded indices and the spacing bound. For each $d$ with $b_d<N$, take $2^h$ the largest power of two at most $d/(10^9 p^6)$. This is an actual nonterminal ancestor by the size of $G$ and the difference lower bound. Put $v=1/(10^5p\,2^h)$. The centered second difference of $f_{i,d}$ is at most $dv(2p^2N/2^h+1)$ by convexity and the weights. In (1), with $m'$ replaced by $d$, for $k>b_d$ we get
$$
 \log\sigma_k(C_d^0)\le \log4000+v\left(d(2p^2N/2^h+1)/(2k)-(d-1)\right)
 \le \log4000-dv/2<-2\log W .
$$
Indeed $d/2^h<2\cdot10^9 p^6$, and since $p \ge 340000$ we have $dv\ge10^4p^5 > 10 (\ln 2) 10^8 p = 10\log W$. Diagonalize the stored $C_d^0(C_d^0)^*$ and project the stored cross block onto the first $b_d$ computed directions. Its squared missed norm for the aligned unitary frame is at most $W^{-4}+W^{-80}$ by Section 2 and the eigenvalue perturbation bound. Use the computed columns and their adjoint times the stored block as factors. The product error is below $W^{-3/2}$ and factor norms are below $2^{18}$. For full width take the block and identity. Retain the uncompressed base pivots as well. This setup costs $\widetilde O(N^a)$, since each step uses only polylogarithmically many order-$N$ operations.

## 4. Adaptive path queries with a fixed precision

Assume the changed edge coefficient equals $G_0+AB^*$ within $u^{1/4}$, for $G_0=[Y^0,-rI]$, with $AB^*=[\Delta Y,0]$, factor norms below $H^{10}$ and a constant number of new columns per freeze, at most $K$ freezes. The notation $A,B$ here is local. Compare first to the exact sum. At the end, its discrepancy changes each full normal matrix by at most $M^3u^{1/4}$ even on the longest cycle by the block shift norm. Thus the bound in Section 3.1 covers the discrepancy without perturbing or recovering any individual factor.

### 4.1. Carrying base loads

On one edge the normal change has the form
$$
 U_1 Z_1 U_1^*,\qquad U_1=[G_0^* A,B],\qquad
 Z_1=\begin{pmatrix}0&I\\ I&A^*A\end{pmatrix}.
$$
On a length-$d$ path, let $U$ contain the embedded columns $U_1$ for every edge, $Z$ the direct sum of their $Z_1$ matrices. Optionally add $d$ probe loads $B_h$, one copy of a chosen coordinate vector at each site $0,\dots,d-1$, zero elsewhere. Write $T=[U,B_h]$. Put the base energy in endpoint/interior order $D$, and form
$$
 L=T_e-D_{ei}D_{ii}^{-1}T_i,\qquad Q=T_i^*D_{ii}^{-1}T_i. \tag{2}
$$
In fact these are the two additional blocks $L,-Q$ in the Schur complement of $\left(\begin{smallmatrix}D&T\\T^*&0\end{smallmatrix}\right)$ on keeping endpoints and free coordinates. At length one use $L=T,Q=0$. On joining two copies, concatenate the embedded $L$ arrays in endpoint and middle rows $L_e,L_i$. Put $P_d=(D_d^0+E_d^0)^{-1}$ and $B_d=[C_d^0;(C_d^0)^*]$. The next pair is
$$
 L'=L_e-B_dP_dL_i,\qquad
 Q'=\operatorname{diag}(Q,Q)+L_i^*P_dL_i. \tag{3}
$$
These are ordinary block elimination, independent of every changed pivot. Permute coordinates as needed to group the seed and probe columns. In particular old seed columns of $L$ are unchanged by appending new seeds or probes.

At setup save for every $P$ among identity and the $P_d$ through $m$ its action on both factors of every compressed base cross block. For each endpoint row of $L$, store its images under the same list. At length one compute new images by dense products on a constant number of columns. At later lengths compute (3) on fresh $O(d)$ columns only, applying the inner compressed factor adjoint to the stored $P_d L_i$, followed by the precomputed outer images. Even classical work per image is $O(N b_d d)=\widetilde O(N^2)$. The $Q$ matrices can be recomputed in full for every query using products with two small dimensions as in Section 3.2. The same applies when the probe index is chosen after all other queries.

Here is a precision detail for the independently rounded images. Use the exact base path as reference and take the stored identity image as the actual $L$. Maintain for each $P$ the discrepancy from $P$ applied to this **actual** $L$. In (3) the copy term just embeds and concatenates earlier discrepancies, with norm at most twice their maximum per endpoint. In the product term the very same stored inner product is used for the identity and every other outer image. Thus its error cancels from the discrepancy except for outer image setup and final grid roundoff, below $W^{-5}$ together, since the base pivots are accurate to $u^{1/5}$ and the stored factors themselves serve as reference in this comparison. With initial discrepancies below $W^{-5}$, after at most $\log_2 m < p$ doublings they are below $2^{p+1}W^{-5} < W^{-4} < W^{-3}$. Reusing old columns gives this same bound by considering the computation on the full final list, since each column is calculated independently with exact dot accumulations and the same rounding.

Consequently each computed pair (3) has local additive error below $W^{-7/5}$ relative to exact base elimination on its stored children, including the $W^{-3/2}$ cross error. For explicit bounds, the full augmented arrays in (2) have norm below $M^5$ by the factor hypotheses, the number of embedded columns and the edge norm. The interior inverse is below $M^3$. Thus exact condensed arrays have norm below $M^{20}$, and the same loose bound holds with local insertions totaling less than $W^{-1}$ by Section 3.1. All images and inner products above are below $M^{100}$, so even $M^{1000}$ times the sum of the cross, discrepancy and grid errors suffices for (3). Insert the local errors as changes on the surviving endpoints and free coordinates in (2), keeping the base-base block exact. Section 3.1 gives total error below $W^{-13/10}$. This proves the bounds by induction, including the intermediate magnitude assumption in the discrepancy estimate.

### 4.2. A single correction at the cutoff

At $m$ write $L=[L_U,L_B]$ and partition $Q$ accordingly. Set
$$
 Z_c=(I+Z Q_{UU})^{-1}Z. \tag{4}
$$
The changed endpoint matrix and changed condensed probe loads are
$$
 S_m^0+L_U Z_c L_U^*,\qquad L_B-L_U Z_c Q_{UB}. \tag{5}
$$
To see this first subtract $D_{ii}^{-1}D_{ie}x_e$ from the interior variable to decouple the base. The updated term becomes $(L_U^*x_e+U_i^*x_i)^*Z(L_U^*x_e+U_i^*x_i)$. With $D'=D_{ii}+U_i Z U_i^*$, multiplication gives
$$
 (I+Z Q_{UU})^{-1}=I-ZU_i^*(D')^{-1}U_i,\qquad
 ZU_i^*(D')^{-1}=Z_c U_i^*D_{ii}^{-1}.
$$
Eliminating $x_i$ proves both formulas, including the negative sign in the load correction. The changed path is still coercive. The inverse in (4) has norm below $M^{30}$ by this identity, even with exact cancellation between updates. The stored $Z$ is rebuilt from the original factors with error below $u^{1/3}$.

Do not form the dense update in (5). Keep its factors, and compute the images of the changed loads by applying (5) with the stored images of $L$. The norms of the exact factors, cores and load images are below $M^{100}$. With a bound of $M^{300}$ on all intermediates, fewer than 50 operations each multiplying errors by at most $M^{610}$ suffice for (4), (5) and these images. Thus errors are below $W^{-6/5}$, including the represented endpoint error. There is no inverse near its perturbation limit.

### 4.3. Long paths without orthogonalization

Put in one array $V$ the two stored endpoint rows of $L_U$ and both stored factors of $C_m^0$. Use these actual columns throughout, retaining $P_m V$. They have width $O(w)$, norm below $M^{30}$. For a segment consisting of $l$ copies of the changed length-$m$ path use the representation
$$
 \operatorname{diag}(D_m^0,E_m^0)+
 \operatorname{diag}(V,V) K_l \operatorname{diag}(V,V)^*. \tag{6}
$$
The base diagonals here are the exact ones for analysis. Initially embed $Z_c$ at the corresponding left and right seed coordinates, copying it into all four matching blocks, and insert identity in the off-diagonal positions pairing the two cross factors and its adjoint in the transpose positions. This gives a Hermitian $K_1$ after symmetrization, with norm below $M^{100}$ and physical edge error below $W^{-1}$ by (5). Zero and repeated columns are allowed.

Join two cores by embedding on three sites and adding. In exterior and middle order let their combined core be $\left(\begin{smallmatrix}A&B\\B^*&D\end{smallmatrix}\right)$ and put $J=(P_m)^{-1}$, $G=V^*P_m V$. The update and inverse formulas are
$$
 K_{2l}=A-B\,G(I+DG)^{-1}B^*,\qquad
 (J+VDV^*)^{-1}=P_m-(P_m V)(I+DG)^{-1}D(P_m V)^*. \tag{7}
$$
They follow by multiplication and elimination of the middle variable. In particular $(I+DG)^{-1}=I-DV^*(J+VDV^*)^{-1}V$. For a twist use the second formula with $D=[I;\zeta I]^* K_l[I;\zeta I]$. At every length compute only the diagonal of the inverse by matching row products after the skinny multiplication. For a final solve at $l=1$, combine the changed endpoint loads as left plus $\bar\zeta$ times right. Their $P_m$ images are available, so applying (7) uses the same work bound.

**Why raw core errors remain bounded.** View the original coarse chain as a sum of the base diagonal forms on physical variables $x_j$ and core forms on $y_j=V^*x_j$. At any merge, insert its additive core error as a further form on $y$ at the two ends of that segment. Do this before eliminating any variables, including all copies when segments repeat. For the two outer ends of the chain only, regard the $y$ variables as free and independent of $x$. Eliminate interior $x$ variables with the interior $y_j=V^*x_j$. The resulting free-free block is exactly the computed core. Indeed at a join one imposes the middle relation on the two formerly free copies and eliminates the middle physical site, which gives (7). This argument controls the entire matrix $K_l$ even on the kernel of the representation in (6).

In detail assume previous local core errors have norm at most $W^{-2}$. The physical chain differs from the intended chain by at most
$$
 2M(W^{-1}+M^{60}W^{-2})<W^{-9/10}
$$
before a possible factor two for a twist. The intended chain is a principal condensation of the regularized path, with lower bound $t^2/2$ and norm below $M^2$. Thus interior, middle and twisted pivot inverses have norm below $M^3$, by minimization or the block inverse identity. With the two free ends, the full array has norm below $M^{170}$ by summing at most $2M$ forms of norm below $2M^{160}$ plus the base diagonals. The interior block is unchanged by freeing the ends. One elimination bounds every computed core by $M^{350}$.

For the next local calculation the inverse in (7) is below $M^{420}$ by its displayed identity. The stored $P_m V$ and $G$ differ from the products on the actual $V$ by less than $W^{-3}$, by the discrepancy bound of Section 4.1. With intermediates below $M^{2000}$, fewer than 100 sums, products and inversions, amplification at most $M^{4100}$ per operation and additive error at most $2u^{1/3}$, this gives local residual below $W^{-2}$ including symmetrization (since $M^{410000} W^{-3} < W^{-2}$ and $M^{410000} u^{1/3} \ll W^{-2}$). This closes the induction. In this calculation the prior core is the **stored** core. Its earlier error has already been inserted as a form, so the factor $M^{410000}$ is paid only once.

Finally on any twisted chain the inverse comparison costs at most $2M^6$ times the physical chain error including identification. Formula (7) therefore returns inverse diagonals to $W^{-4/5}$, also allowing $u^{1/2}$ errors in twists. At $l=1$ the same comparison and (5) give site-zero solutions to $W^{-4/5}$, since load norms are below $M^{100}$ and the last skinny products fit the same 100-operation bound. All widths, setup costs and products here obey Section 3.2. An empty change list skips (4) and uses the base loads directly.

## 5. Exact dyadic binomial filter and cut test

A plain inverse mean can lose a square root on a narrow peak. Instead use the rational filter
$$
 h(x)=\prod_{i=1}^{p}\frac{q_i}{x+q_i}
      =\sum_{i=1}^p \frac{a_i}{x+q_i},\qquad
 q_i=t^2\left(1+\frac{i}{p}\right).
$$
Clearing denominators and evaluating at $x = -q_i$ gives
$$
 a_i=\frac{\prod_{k=1}^p q_k}{\prod_{k\ne i}(q_k-q_i)}
    =(-1)^{i-1} t^2 \frac{\prod_{k=1}^p (p+k)}{p\,(i-1)!(p-i)!}
    =(-1)^{i-1} t^2 \binom{2p}{p} \binom{p-1}{i-1}. \tag{8}
$$
Compute the exact integer $C_0 = \binom{2p}{p}$ iteratively by $c_0 = 1$, $c_k = c_{k-1}(p+k)/k$ for $k = 1, \dots, p$ (exact integer division at each step since $c_k = \binom{p+k}{k}$), and compute $b_i = \binom{p-1}{i-1}$ iteratively by $b_1 = 1$, $b_{i+1} = b_i(p-i)/i$. Every intermediate integer is below $2p \cdot 4^p < M^3$, using at most $3p$ bits, avoiding factorials (which would require $\Theta(p\log p)$ bits) and avoiding products of $p$ denominators. Since $t^2$ is a power of two, each $a_i$ is literally an exact dyadic rational with $|a_i| \le t^2 \cdot 8^p < M^3 < R$, fitting in $4p = O(\log(n)\log(n/e))$ bits with zero rounding error.

Matrix means of $h(F^*F)$ on twisted grids of length at least $m$ use the inverse diagonals of Section 4.3 at cost $\widetilde O(N^2)$ per query, with diagonal error at most $p M^3 W^{-4/5} < W^{-3/4}$. If anywhere on the circle $\sigma_{\min}(F) \le t$, a nearest $M$-grid point has singular value at most $2t$ by angular spacing and $r \le 40$. Its filter trace is at least $5^{-p}$, so the full mean trace exceeds $2^{-4p}$. If the computed trace is below $2^{-4p}$, certify a safe cut. Otherwise split $z^d = \zeta$ into its two equal halves using the signed square roots of Section 2, taking the larger computed mean trace and continuing to length $m$. Each step loses at most $2 N W^{-3/4}$ in true mean trace. At length $m$ choose the largest computed diagonal index $h_0$. Its true mean is at least $2^{-4p}/(2N)$.

To recover column $h_0$ at all $m$ remaining points without top-down midpoint recursion, run Section 4.1-4.3 with the $m$ probe loads $B_h$ (inserting $e_{h_0}$ at site $h$ for $0 \le h < m$) and obtain the $N \times m$ array of site-zero responses $v_h$ at $l = 1$ to error $W^{-4/5}$ each. For every $z^m = \zeta$, the positive-power Fourier sum satisfies
$$
 \sum_{h=0}^{m-1} z^h v_h = (F(z)^* F(z) + q_i I)^{-1} e_{h_0}
$$
in exact arithmetic, since the input load itself supplies the mode $z^h$. Evaluating all $m$ sums directly costs $O(N m^2) = O(N^{1.58})$, using the signed square-root tree of depth $\log_2 m$ (twist errors below $u^{1/2}$). Combining across $1 \le i \le p$ with the exact dyadic coefficients $a_i$ gives total column error below $p M^3 (m W^{-4/5} + m M^{100} u^{1/2}) < W^{-7/10} \ll 2^{-6p}$.

Choose a point maximizing the computed real diagonal in this column. The exact filtered column has norm at least $2^{-5p}$ since $N \le H$ and all comparison errors total less than $2^{-6p}$. Its component on singular directions of $F$ above $16t$ has norm at most $129^{-p}$ (since $q_i/(256 t^2 + q_i) \le 2/258 = 1/129$). Since $\|F\| \le 140$ and $140 (32/129)^p \ll M^{-1/10} \le t$, the normalized computed column has residual below $17t$, including normalization to $u^{1/3}$ and twist errors. This proves the dichotomy.

## 6. Geometry, bottom-up safe splits and backward error

Start with the input rounded on the grid and the square centered at zero with half-width 2. At a square of half-width $s > H^{-3}$ and center $b_0$, take a vertical cut with center $c = b_0 - 16s$ and the selected radius from Section 3.2. Then use a horizontal cut at $b_0 - 16\mathrm{i}s$ on each child, retaining the **same old square center** $b_0$ in that formula. Use a fresh batch for each new node. A full pair of cuts gives four possible squares of half-width $3s/4$, with coordinate centers shifted by $\pm s/4$ independently. In units of $s$ relative to the old center, inside a vertical circle implies $x \le 1/4$, and $x < -1/2$ implies inside since $15.5^2 + 1 < (63/4)^2$. The horizontal calculation is identical with coordinates exchanged. There are fewer than $40L$ individual cuts along any path by $(3/4)^3 < 1/2$. All centers have modulus below 40 and all radii satisfy Section 3.2. A scalar block finishes directly.

**Failed test.** Freeze one column in the current active block using a single Householder reflector $I - 2 w w^*$ sending the unit witness $x$ to a phase times $e_1$, with $w$ proportional to $x + \alpha e_1$, $\alpha = x_1/|x_1|$ (or $1$ if $x_1 = 0$), stored to component error below $u^{1/2}$ and applied in $O(N^2)$ scalar work. The exact comparison reflector leaves a lower first column of norm below $17t$; masking gives error below $20t$ including roundoff. For batch reuse keep order $N$ by replacing the removed row and column in the test matrix only by a dummy scalar $c$ with zero cross entries: its residual modulus is $r \ge H^{-4}$, so its filter contribution per direction is at most $(2 t^2 / r^2)^p < 2^{-10p}$, guaranteeing the maximizing diagonal is active. Explicitly zero any dummy roundoff before normalization. Each freeze changes the test matrix by at most four outer products of norms below 200; over at most $K$ freezes the aggregate discrepancy from stored data is below $1000 K N^2 u^{1/2} < u^{1/4}$ and concatenated factor norms are below $H^{10}$, verifying Section 4's interface. At $K$ failures restart on the remaining active block at the same geometric depth with a fresh radius.

**Successful test via bottom-up two-site Schur complement.** Here we afford dense square-rate work once. For $X = (A - c I)/r$ on the active block let $G(z) = I - z X$. We have $\|G(z)^{-1}\| \le 40/t$ on $|z| = 1$ and $\|X\| \le 100 H^4$. For $1 - \gamma \le |z| \le 1 + \gamma$ with $\gamma = t H^{-8} \ge M^{-1/10}$, $\|G(z)^{-1}\| \le 80/t$ by the inverse identity, so the Laurent coefficients have norms at most $(80/t)\exp(-\gamma |k|/2)$ and the $M$-grid mean of $G(z)^{-1}$ equals the inside spectral projector up to error $R^{-10}$ (since $M\gamma \ge M^{9/10}$).

To compute this $M$-grid mean without any top-down midpoint recursion (which would risk depth-exponential error amplification at $O(p)$-bit precision), consider the length-$M$ cycle ($\zeta = 1$) with energy $\sum_{h=0}^{M-1} \|x_h - X x_{h+1}\|^2$. Its full normal matrix $D$ has eigenvalues in $[t^2/1600, (1 + \|X\|)^2] \subset [M^{-1/4}, M]$. If $F$ denotes the cycle difference operator (row $h$ mapping $x_h \mapsto x_h - X x_{h+1}$), block $(0, 0)$ of $D^{-1} F^*$ is the $M$-grid mean of $G(z)^{-1}$, explicitly
$$
 (D^{-1} F^*)_{0,0} = D^{-1}_{0,0} - D^{-1}_{0,1} X^*. \tag{9}
$$
Start from the single edge $S_1 = [I, -X]^*[I, -X]$ and compute the powers $S_{2^0}, S_{2^1}, \dots, S_{2^{p-1}}$ by $p - 1$ doublings. Then merge those $p$ open subpaths bottom-up (using the general merge formula of Section 3) into the condensed endpoint matrix $S_{M-1} = (D_{M-1}, C_{M-1}; C_{M-1}^*, E_{M-1})$ of the length-$(M-1)$ open path from site $1$ to site $0$. Reordering $S_{M-1}$ to $(x_0, x_1)$ order and adding edge $0$ gives the $2N \times 2N$ Schur complement on sites $(0, 1)$:
$$
 H_{0,1} = S_1 + \begin{pmatrix} E_{M-1} & C_{M-1}^* \\ C_{M-1} & D_{M-1} \end{pmatrix},
 \qquad
 H_{0,1}^{-1} = \begin{pmatrix} D^{-1}_{0,0} & D^{-1}_{0,1} \\ D^{-1}_{1,0} & D^{-1}_{1,1} \end{pmatrix}. \tag{10}
$$
Every pivot inverted across all $2(p - 1)$ merges is a principal Schur complement of a principal submatrix of $D$, so its inverse norm is bounded by $\|D^{-1}\| < M^{1/4} < M^3$, and every endpoint matrix norm is bounded by $\|S_1\| < M$. Counting multiplicity, the full cycle tree has $M$ leaves and $M - 1 < 2M$ internal merges, so Section 3.1 ($h = 5$) bounds the error of $H_{0,1}$ by $u^{1/5}$. One Section 2 inversion of the $2N \times 2N$ matrix $H_{0,1}$ and evaluation of (9) yield the $M$-grid mean to arithmetic error below $u^{1/6} \ll R^{-10}$, hence the inside spectral projector to error below $2 R^{-10}$, in $O(p)$ dense order-$N$ operations ($\widetilde O(N^a)$ bit work).

Every nonzero singular value of the projector is at least one. Diagonalize the computed projector times its adjoint via Section 2, taking values above $1/2$ first. The represented Hermitian matrix is within $R^{-8}$ of the exact one, giving an exact comparison unitary within $R^{-7}$ of the stored one and transformed diagonal children and upper cross block (after masking the lower block) within $R^{-6}$ of exact block upper triangularization. Empty groups are allowed.

**Dimension-scaled inheritance.** At entry to geometric depth $j$ maintain
$$
 \|(zI - A)^{-1}\| \le N_0^{-10} / t_j \qquad\text{outside the assigned closed rectangle.}
$$
At $j = 0$, outside $[-2, 2]^2$ we have $|z| \ge 2$ and $\|A\| \le 1$, so $\|(zI - A)^{-1}\| \le 1 < H^{20} N_0^{-10} = N_0^{-10}/t_0$ (since $H > N_0$). Compare the block at depth entry to the product of exact reflector conjugations keeping the frozen prefix; across all restarts at depth $j$, the discrepancy is at most $20 n t_j$, so $(20 n t_j)(N_0^{-10}/t_j) = 20 n N_0^{-10} < 1/4$ (as $N_0 \ge 2n$). Thus the transformed inverse stays bounded by $2 N_0^{-10}/t_j$, and the active inverse is a diagonal block of it.

At a success, each exact comparison diagonal child inherits that bound outside the old rectangle and $1/t_j$ on the cut, hence $1/t_j$ on the excluded half of the circle by the scalar maximum modulus principle, hence $2/t_j$ outside the new rectangle. Stored child errors of $R^{-6}$ increase this to at most $3/t_j < N_0^{10}/t_j = N_0^{-10}/t_{j+1}$, since $t_{j+1} = t_j N_0^{-20}$ and $N_0 \ge 2$. This closes the induction with only $O(\log n)$ bits lost per geometric depth.

**Terminal squares.** For $s \le H^{-3}$ set $X = (A - b_0 I)/H^{-2}$. Then $G(z) = I - z X = z H^2((b_0 + H^{-2}/z)I - A)$ is analytic for $|z| \le 2$, and on $|z| = 1, 2$ inheritance gives $\|G(z)^{-1}\| \le H^{-2} \cdot 2 N_0^{-10}/t_j < 2/t_j$. Thus $\|X^k\| \le (2/t_j) 2^{-k}$ and the length-$M$ normal cycle has eigenvalues in $[t_j^2/4, (1 + 5 H^2)^2] \subset [M^{-1/4}, M^2]$. Block zero $T_M(1)^{-1}$ computed via Section 3.1 ($h = 5$, error below $u^{1/5}$) differs from the exact Stein matrix $D = \sum_{k \ge 0} X^k (X^*)^k$ ($D - X D X^* = I$, $D \succeq I$) by at most $100 t_j^{-2} 2^{-M} + u^{1/5} \ll R^{-6}$. Diagonalizing via Section 2 with decreasing diagonal $D_0$ gives $Z = V^* X V$ satisfying $Z D_0 Z^* \preceq 4 D_0$, hence $|Z_{ih}| \le 2$ for $h \le i$. Masking the strictly lower triangle in the original scale costs at most $2 n H^{-2}$ in Frobenius norm plus $R^{-6}$ for arithmetic.

**Assembly and cubic work.** Apply reflectors to the full array in $O(n^2)$ each (total $\widetilde O(n^3)$) and apply successful/terminal dense unitaries by $N$-square tiling in $\widetilde O(n N^{a-1})$ per node (total $\widetilde O(n^a)$ per level). There are at most $n(40L + 3)$ changes, so total error from exact comparison conjugation is at most
$$
 2nu + 20 n H^{-20} + 2 n^2 H^{-2} + n(40L + 3) R^{-5} < e/10,
$$
closing the norm bootstrap and giving $\|Q^* Q - I\|, \|A - Q T Q^*\| \le e$. Each batch setup costs $\widetilde O(N^{12/5})$ and each adaptive query costs $\widetilde O(N^2)$ by Section 3.2-4.3. A full batch amortizes $\widetilde O(N^{12/5}/K) = \widetilde O(N^2)$ setup per failure; partial batches and successful splits charge once per node. Summing over at most $n$ failures and $O(L)$ levels gives $\widetilde O(n^3)$ total bit work at $O(\log(n)\log(n/e))$ working bits.

## 7. Pencils

Only cubic additional work and a constant factor in precision are needed. Diagonalize $B^* B$ by Section 2 with $\alpha = H^{-3}$, sorting represented eigenvalues at least $4\alpha^2$ first, normalize $B V_1$, complete to an orthonormal basis via Section 2's projector routine, and form $B'$ replacing small singular values by $2\alpha$. Then $\|B' - B\| \le 6\alpha$, $\sigma_{\min}(B') \ge \alpha$, $\|B'\| < 2$.

Form the contraction $C = (\alpha/2)(B')^{-1} A$ to $W^{-20}$ via Section 2 and call the Schur algorithm of Sections 2 to 6 on $C$ with tolerance $e' = H^{-10}$. Its parameter satisfies $L' \le 11L + 1$ with the same dimension $n$, so $p' \le 16p = O(\log(n)\log(n/e))$. Let $V, T$ be the returned Schur factors. Compute $B' V \approx U J$ to error $W^{-10}$ with upper triangular $J$ by $O(n^2)$ adjacent two-row Givens rotations (dividing integer numerators by length via squared comparisons and rounding within $2u$, giving Frobenius error at most $100 n^3 u$). Return $U, V$ and upper triangular factors $(2/\alpha) J T, J$. Then $\|A - U((2/\alpha)JT)V^*\| \le 20 H^{-10}/\alpha < e$ and $\|B - U J V^*\| \le 6\alpha + 4 H^{-10} < e$, with both Gram defects at most $e$. No regular pencil assumption enters.

## 8. Scope of verification

Run `python3 -IB verify.py`. The script rejects both `-O` and `-OO`. It uses exact rational and integer arithmetic to verify tilted projection minors, path updates, Section 4's base-load condensation `(2)-(3)`, single cutoff correction `(4)-(5)`, and raw dependent cores `(6)-(7)` (including zero/repeated columns and exact cancellation), the exact dyadic binomial filter `(8)` computed iteratively without factorials, the bottom-up $(0,1)$ two-site spectral projector `(9)-(10)` on a defective matrix, all-site loads with positive Fourier sign, singular pencil repair, 160-bit rounded merges at a defective pole, shared-radius trimmed search with concentrated jumps, all $O(\log(n)\log(n/e))$ numerical scale inequalities, and the $a = 12/5$ Coppersmith-Winograd seed Laurent coefficients through degree zero and entropy inequality. The finite checks exercise exact identities and error recurrences rather than implementing an end-to-end high-dimensional solver. The proof uses large constant guard factors and gives no practical crossover.

## 9. Elementary square multiplication at exponent 12/5

For self-containment we include the elementary first-power [Coppersmith-Winograd construction](https://doi.org/10.1016/S0747-7171(08)80013-2) with slack. No contemporary exponent record or rectangular multiplication theorem is needed.

Use three sets of variables $x,y,z$ indexed $0,1,\ldots,6,7$, of types $0,1,2$ respectively (indices 1 through 6 have type 1). Writing $\prod$ for multiplying the indicated linear forms in $x,y,z$:
$$
 t^{-2}\sum_{i=1}^{6}\prod(x_0+t x_i)
 -t^{-3}\prod(x_0+t^2\sum_{i=1}^6 x_i)
 +(t^{-3}-6t^{-2})\prod(x_0+t^3 x_7).
$$
All negative powers cancel, and the constant term consists of the three permutations of $\sum_{i=1}^6 x_0 y_i z_i$ and of $x_0 y_0 z_7$. Interpolating the $s$-fold tensor power from $9s+1$ positive integers decomposes its constant term into at most $r = (9s+1) 8^s$ exact rational rank-one products.

Take $s$ a multiple of 60 and retain type strings with counts $(21, 38, 1)s/60$, forming a regular tripartite hypergraph with $V = s!/((21s/60)!(38s/60)!(s/60)!)$ vertices per part and positive degree $D \le 3^{2s}$, where each edge is square matrix multiplication of order $d = 6^{19s/60}$. Take odd $P = 12D + 1$ and construct a deterministic 3-AP-free set $S \subset \mathbb{Z}/P$ of size at least $P \exp(-O(\sqrt{\log P}))$ by Behrend's sphere slice in base $2b$ ($k = \lfloor \sqrt{\log P} \rfloor$, $b = \lfloor (P/4)^{1/k}/2 \rfloor$, choosing the most populated squared Euclidean length). Enumerating all $w \in (\mathbb{Z}/P)^s$ and offsets $a, b' \bmod P$ with labels $a + w \cdot i$, $b' + w \cdot j$, $(a + b' + w \cdot (\mathbf{2} - k'))/2 \bmod P$ and keeping vertices labeled in $S$, the union bound over at most $3(D - 1)$ colliding neighbors (nonzero differences $\pm 1, \pm 2$ are units mod $P$) gives a deterministic first assignment with at least $h \ge (1 - 3(D - 1)/P) V D |S|/P^2 \ge V \exp(-O(\sqrt{s}))$ isolated retained edges (an induced matching).

Stirling's integral bounds give $\log V = s(\log 60 - (21\log 21 + 38\log 38)/60) + O(\log s)$, and the exact integer inequality
$$
 8^{300} 21^{105} 38^{190} < 60^{300} 6^{228}
$$
implies $r/h + 1 < d^{12/5}$ for a fixed sufficiently large multiple $s$ of 60 found by finite search independent of $n$. Recursive block regrouping of $h$-tuples of order-$d^j$ products satisfies $T_{i+1} \le (r/h) T_i + r$, giving $O((j+1)(r/h)^j)$ scalar operations. Clearing a fixed common denominator per transformation and dividing at the end adds only $O(\log n)$ bits to operand widths, keeping every integer strictly within the $O(\log(n)\log(n/e))$ working-bit budget.
