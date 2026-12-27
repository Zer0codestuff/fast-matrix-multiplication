# Deterministic cubic-time Schur and QZ up to logarithmic factors

Research draft, 27 December 2026. Base revision 88f494b79. This is a proposed proof, without independent review or a priority claim.

## 1. Statement and comparison

**Main claim.** Deterministic backward Schur and QZ on all complex contractions take $\widetilde O(n^3)$ bit work at $O(\log^{24}(n/e))$ working bits per real component. This is the bound of Section 9. Sections 2 through 7 give a simpler intermediate algorithm and the error analysis common to both. Section 10 supplies the square multiplication bound for Section 9.

The key quantity is the numerical rank of the coupling between the two ends of a path. A single chosen circle makes that rank at most $\widetilde O(N/d)$ at all dyadic path lengths $d$ up to $N^{0.29}$ on a batch of order $N$. A new deflation adds only $O(d)$ columns at that length. Their product in the work estimate is $\widetilde O(N)$, permitting $\widetilde O(N^2)$ work per failure. The bookkeeping in (6) keeps previous columns fixed. Equation (9) avoids applying a dense inverse separately to every point of the final grid.

Let $2<a\le3$ be a fixed available exponent for exact integer square matrix multiplication with logarithmic words and polylogarithmic overhead. For complex contractions of order $n$ and $0<e<1/2$, there is a deterministic algorithm with bit cost
$$
 \widetilde O(n^{a+2/a}),\qquad \text{working bits per real component }\operatorname{polylog}(n/e).
$$
The tilde hides powers of $\log(n/e)$. Charge separately for reading and initially rounding longer data. One may supply the tolerance rounded down dyadically within a factor two. For one matrix it returns dyadic $Q,T$ with $T$ literally upper triangular and both $\|Q^*Q-I\|,\|A-QTQ^*\|\le e$. For arbitrary $A,B$ it returns dyadic $U,V,S,T$ with both triangular factors upper triangular, both Gram defects at most $e$, and $\|A-USV^*\|,\|B-UTV^*\|\le e$, including singular pencils. Norms are Euclidean operator norms unless specified.

The intermediate saving over $a+1$ is $1-2/a>0$. Even $a=\log_2 7$ gives an elementary instance. This first bound alone is supercubic for $a>2$. Neither algorithm gives shattering or a conditioned eigenbasis. The result does not settle [Simons Problem 3.1](https://arxiv.org/abs/2602.05394v3). [Colbrook's deterministic regularization](https://arxiv.org/pdf/2611.28614v2) gives cubic times logs in an exact real-field model allowing long integers. [Colbrook's logarithmic-precision Schur algorithm](https://arxiv.org/abs/2611.29923v1) is randomized. See also [Demmel, Dumitriu and Schneider](https://arxiv.org/abs/2310.00193v4) on fast deflating subspaces, [Banks, Garza-Vargas and Srivastava](https://arxiv.org/abs/2205.06810) on conditioned shifted QR, and [Bini, Massei and Robol](https://arxiv.org/abs/1608.01567) on decay for quasiseparable cyclic reduction. The last comparison concerns off-diagonal submatrices of structured blocks. Here the cross block of a whole condensed path becomes compressible by choosing a radius, with arbitrary dense coefficients.

The local predecessors are the [one-column algorithm](../deterministic-logarithmic-precision-nonnormal-schur-and-qz/PROOF.md), the [confined algorithm](../deterministic-confined-nonnormal-schur-and-qz/PROOF.md), and the [Hermitian solver](../deterministic-logarithmic-precision-hermitian-eigendecomposition/PROOF.md). We reuse cyclic elimination, circle splitting, the terminal Stein argument and Hermitian ideas, giving the needed proofs below. The new strategy keeps a cut fixed during several failed splits. A determinant estimate makes its long paths cheap, even after adaptive changes. No perturbation menu is built.

## 2. Scales and elementary arithmetic

Write $L=\lceil\log_2(2^{32} n/e)\rceil$, $H=2^L$, $p=10000 L^2$, $M=2^p$, $R=2^{p^2}$, $W=2^{p^5}$, $u=2^{-p^{12}}$. Conservative powers here serve only to separate error budgets. At geometric depth $j\le40L$ use
$$
 t=H^{-20(j+1)},\qquad M^{-1/10}\le t\le H^{-20}.
$$
All comparisons may break exact ties by the first index. Non-dyadic regularizations and divisions in formulas below are rounded on input to the grid, with their roundoff included in the first local update. The estimates use the unrounded regularizations in the reference calculation. A failed cut costs at most $20t$ in backward error and removes one column at the same depth. A successful cut has least singular value at least $t$ on its whole circle. Subsequent depths spend much smaller errors. All large loops over a symbolic path of length $M$ will be eliminated.

Use nearest absolute grid $u$ on components, enforcing Hermitian symmetry where appropriate. Matrix products on stored operands use exact integer numerators then round, with norm error at most $2du$ for dimensions at most $d$. Scalar dot accumulations add $O(\log d)$ bits to product widths. Polylogarithmic words split into logarithmic limbs with all limb pairs multiplied. For an explicit subcubic choice, on blocks $(a,b;c,d),(f,g;h,i)$ take
$(a+d)(f+i),(c+d)f,a(g-i),d(h-f),(a+b)i,(c-a)(f+g),(b-d)(h+i)$.
Expansion gives the outputs $1+4-5+7,3+5,2+4,1-2+3+6$ by product indices. Padding and constant growth per level add $O(\log n)$ bits. A product with all three dimensions at most $N$ and one at most $s\le N$ costs $\widetilde O(N^2 s^{a-2})$ by tiling in squares of side $s$.

We record elementary implementation details to fix the numerical model.

* Scalar ratios and square roots to grid accuracy use integer comparison and bisection. Logs of positive scalars use binary scaling to $[1,2]$ and $2\sum_{k\ge0} y^{2k+1}/(2k+1)$ for $y=(x-1)/(x+1)$, including $x=2$. The tail after $p^{12}$ terms is below $u$. The accumulated roundoff is below $u^{1/2}$ for arguments between $2^{-p^9}$ and $2^{p^9}$ by geometric summation. Twists of modulus one are tracked by successive signed square roots starting at one. Use $x=\sqrt{(1+\Re z)/2}, y=\Im z/(2x)$ for nonnegative real part, otherwise $y=\pm\sqrt{(1-\Re z)/2}, x=\Im z/(2y)$, taking both global signs. For the selected formula the large component exceeds $1/2$ even on exact inputs within $1/8$ of the stored data. The difference of squares and quotient bounds give error recurrence $20d+100u$ for previous error $d$. Thus $p$ choices and polynomially many in $n$ ordinary powers below give errors below $u^{1/2}$. There is no branch sensitivity since both signs are available.
* Matrices with norm and inverse norm at most $2^{p^8}$ can be inverted to $u^{1/3}$ at the square rate. For $D$ use $E=I-D^*D/2^{2p^8+2}$ and multiply $I+E^{2^i}$ for $0\le i<8p^8$, followed by $D^*/2^{2p^8+2}$. The exact finite product is $(I-E^{2^{8p^8}})D^{-1}$. The exponential tail is below $u$. Power errors obey $d'\le3d+2Nu$ at order $N$ while $d<1/4$. Exact partial products have norm at most $2^{8p^8}$. Propagating factor errors with multiplier at most three gives total roundoff below $u^{1/3}$. For a positive matrix, a log determinant follows also by bisecting the coordinate set, adding logs of determinants of a principal half and the complementary Schur complement. All exact eigenvalue bounds persist by minimizing quadratic forms. An input error $v$ changes an inverse by at most $2\|D^{-1}\|^2v$ if $v\|D^{-1}\|\le1/2$. Thus each determinant level amplifies errors by at most $2^{20p^8}$ and adds at most $2^{20p^8}u^{1/3}$. At depth $O(L)$ with scalar logs at leaves the error is below $u^{1/4}$, and the work sums geometrically.
* We need Hermitian diagonalization at square rate for norms at most $W^{10}$, to additive representation and basis errors $W^{-100}$, with an exactly unitary comparison basis. The following construction also works with any of the fixed constant powers below. Scale to norm at most $1/2$. For a shifted, scaled Hermitian input in $[-1,1]$ iterate $f(x)=(3x-x^3)/2$. It preserves this interval, increases absolute values below $1/2$ by a factor at least $11/8$ and then squares the error to the chosen sign up to a factor $3/2$. At distance $g=W^{-300}$ from a threshold, $10000p^5$ steps after division by 4 give sign error below $W^{-1000}$. On matrices the product difference identity gives roundoff recurrence $d'\le10d+100Nu$ while $d<1/4$, so actual error is below $W^{-900}$. The rounded trace of half of identity plus half of sign counts values above the threshold to within a buffer $g$ on either side. Indeed all other contributions are within $W^{-900}$ of zero or one and the ambiguous ones lie within that error of $[0,1]$.
* To cut an interval of width at least $W^{-200}$, start with its middle half. Within a current interval take the two subintervals at fractions $[1/8,2/8]$ and $[6/8,7/8]$. Difference the counts taken $g$ outside each end. These upper bounds count at most the points in the respective $2g$ enlargements, disjoint and internal. Choose the smaller bound, at most half the previous bound. In at most $\lceil\log_2(N+1)\rceil$ steps one has an empty interval of width above $100g$. Thus sign gives an orthogonal projector to $W^{-890}$ at the midpoint. The same procedure works in any fixed subinterval, in particular inside $[1/3,2/3]$.
* Here are details of converting such a projector to a frame. For an exact projector $P=(A,C;C^*,B)$ on two coordinate halves, take the eigenspaces $A>h,B>1-h$ for $1/3<h<2/3$ separated by the preceding search (use both spectra, reflecting the second). Project these two coordinate frames by $P$. They have mutually orthogonal images since $AC=C(I-B)$, and minimum singular value at least $1/\sqrt3$. A missed range vector lies in the two low halves, where the cross term also vanishes by the same identity, so its Rayleigh quotient is at most $2/3$, impossible. Recursively extract frames of the two threshold projectors by coordinate halving. At each call interpret its stored Hermitian input by its exact half-threshold projector. If the input is within $W^{-880}$ of a projector, this interpretation is within $2W^{-880}$ of the input by scalar eigenvalue rounding. To avoid a gap loss at each level, choose thresholds on the **stored** principal halves. The interpreted halves still have the gaps up to $2W^{-880}$. Their selected projectors differ from the stored-half exact selections by at most $10N W^{-880}/g$ by taking matrix elements of the difference of the two eigenvalue equations between opposite groups and dividing by the gap. The next recursive inputs are sign evaluations on the stored halves, again within $W^{-890}$ of projectors. For equal-rank projectors at distance $v<1/4$, projecting a frame and multiplying by its inverse Gram square root moves it by at most $3v$, since the Gram loss is at most $v^2$. Normalize the union of projected frames by this same operation. On Gram spectra in $[1/4,2]$ use the binomial series of $(1-x)^{-1/2}$ at $I-G/2$, divided by $\sqrt2$. Coefficients start at one with ratio $(2k+1)/(2k+2)$, so $100000p^5$ terms suffice to $W^{-900}$ with rounded Horner evaluation by contraction. The power difference bound sums to at most $\sum_{k\ge1} k(7/8)^{k-1}=64$, giving a frame error recurrence bounded by $10^5$ times the child maximum plus $W^{-570}$. At scalar leaves use rounding to zero or one. Over coordinate depth $O(L)$ this gives error below $W^{-550}$. Extract the complementary frame as well. This recursion uses only sign and normalization, no recursive spectral diagonalization of principal halves.
* Split the Hermitian matrix by those frames, masking the off-diagonal blocks. With exact comparison frames aligned to the selected spaces the computed children differ from the exact blocks by at most $W^{-540}$. Enlarge retained spectral intervals by that amount per side (ordered eigenvalues change by at most the norm error by the subspace Rayleigh quotient characterization). Start at $[-1,1]$, stop at width $W^{-200}$, and use interval midpoints. The shrinkage is at most $3/4$ plus $2W^{-540}$, giving $O(p^5)$ levels. Errors of unitary changes and masked blocks add by telescoping with the maximum over disjoint children per level. After undoing scaling this proves the claimed tolerances. The Hermitian spectral theorem used here follows by maximizing a real Rayleigh quotient on the sphere and repeating on its orthogonal complement. Coordinate recursion halves dimension, spectral levels have total order at most the parent order, and all other loops here are polylogarithmic. This proves the square-rate assertion.

## 3. The path estimate

At a node of order $N$ let $Y=A-cI$, $\|Y\|\le100$, and $0<r\le40$. For $1\le i\le p$ put $q_i=t^2(1+i/p)$. On a path of $d$ edges take the energy
$$
 \sum_{h=0}^{d-1}\left(\|Y x_h-r x_{h+1}\|^2+
 \tfrac{q_i}{2}(\|x_h\|^2+\|x_{h+1}\|^2)\right).
$$
Minimize over interior sites. Write its endpoint matrix as $S_d=(D_d,C_d;C_d^*,E_d)$. We suppress $i$. Its spectrum stays in $[t^2/2,2^{16}]$ by minimization and by setting all interior sites to zero. Merge two identical paths at their common site. With $J=E_d+D_d$,
$$
 D_{2d}=D_d-C_dJ^{-1}C_d^*,\quad
 E_{2d}=E_d-C_d^*J^{-1}C_d,\quad C_{2d}=-C_dJ^{-1}C_d.
$$
The log determinant of the interior normal matrix doubles with an added $\log\det J$, starting at zero. These are block elimination identities. For $x_d=\zeta x_0$, $|\zeta|=1$, the inverse of
$$
 T_d(\zeta)=D_d+E_d+\zeta C_d+\bar\zeta C_d^*
$$
is the mean of $(F(z)^*F(z)+q_i I)^{-1}$ over $z^d=\zeta$, $F(z)=Y-rzI$. Indeed the twisted shift has orthonormal columns of modes $(1,z,\ldots,z^{d-1})/\sqrt d$ by the geometric series, and block zero of the inverse is the inverse Schur complement. This includes $d=1,2$.

**Choice of radius.** Fix a power of two $2\le m\le\max(2,N)$ and an interval $[63s/4,65s/4]$ where $s$ is a dyadic rational of $O(L)$ bits with $H^{-4}\le s\le2$. At the cost of polylogarithmically many order-$N$ operations one can choose a dyadic $r$ in this interval such that simultaneously for all $i$ the entire block $C_m$ is within $W^{-2}$ of rank
$$
 b=\min\{N,\lceil 10^6(p+1)^6 N/m\rceil\}.
$$

Here is the proof. Let $B(r)$ map the $m-1$ interior sites to the $m$ edge residuals with endpoints zero and to $\sqrt{q_i}$ times each interior site. Give edge row $h$ weight $h$ and penalty row $h$ weight $h$. Then $B(re^v)$ is obtained by multiplying each row by $e^{-hv}$ and each site column by $e^{hv}$. Thus $f_i(x)=\log\det(B(e^x)^*B(e^x))$ is convex, with slopes between zero and $2(m-1)N$. Indeed the determinant is the sum of squared maximal minors by determinant expansion. Each minor is a single monomial of degree between zero and the column count by the scaling, and the log of the sum has second derivative the weighted variance of the powers.

Take $P=B(B^*B)^{-1}B^*$ at the central radius. For $k$ orthonormal row directions on edge zero and $k$ on edge $m-1$, let $Z$ be their $k$ by $k$ cross compression of $P$. For every $v>0$,
$$
 |\det Z|\le \exp\left(\tfrac12[f_i(x+v)+f_i(x-v)-2f_i(x)]-k(m-1)v\right). \tag{1}
$$
Rotate rows within edges so these are coordinate lists $I,J$ in that order. Normalize columns to an isometry $U$ by a common right factor. For lists $S$ of $(m-1)N-k$ distinct row indices, in increasing order, one has
$$
 \det P_{I,J}=\sum_S \det U_{I\,S}\ \overline{\det U_{J\,S}} .
$$
For a direct proof expand the two determinants on their first $k$ rows. Summing products of complementary minors over $S$ gives Kronecker deltas by applying determinant multiplication to the corresponding columns of $U^*U$. Repeated rows give zero. In this sum replace the first matrix by its positive tilt and the second by its negative tilt, keeping the same normalizing right factor. Each product gains $\exp(k(m-1)v)$ because common rows and column weights cancel. Cauchy-Schwarz and the sums of **all** squared maximal minors give (1). Choosing singular directions bounds the product of the first $k$ singular values of $P_{0,m-1}$. Finally $C_m$ is the cross term between the two endpoint residual maps after applying $I-P$, so $\sigma_k(C_m)\le 4000\sigma_k(P_{0,m-1})$ by projecting away the leading $k-1$ terms. Endpoint penalties contribute no cross term.

When $m<10^5p^5$ the advertised rank is full and any radius works. Otherwise let $l$ be the largest power of two at most $m/(10^5p^5)$. Use $2l$ equal linear radius steps across the interval. In log coordinates each spacing lies in $[1/(100l),1/l]$. Evaluate secant slopes of $f=\sum_i f_i$ on demand to additive $1/100$ by the path recursion and scalar logs. Of the consecutive slope indices from 1 to $l+1$, bisect their index difference, retaining the half with smaller estimated endpoint slope increase. The true increase is at most half the old one plus $1/10$. The final slope difference is now at most $2pmN/l+1$, and we take $v=1/(100l)$ at the common endpoint $x$ of the two remaining secants. Convexity bounds the centered second difference of each $f_i$ by that of $f$, at most $v(2pmN/l+1)$. For $k>b$,
$$
 \log\sigma_k(C_m)\le \log4000+v\left(\frac{2pmN/l+1}{2k}-(m-1)\right)
 \le \log4000-mv/2<-2\log W .
$$
Here $m/l<2\cdot10^5p^5$. This proves the claimed rank with this search. All sampled log determinants use paths of length $m$. No search over $m$ points occurs.

## 4. Reusing the path after adaptive changes

Use $m$ the power of two immediately below or equal to $N^{1/a}$, $K=\max(1,\lfloor N^{1-2/a}\rfloor)$. Orders with $m<2$ can use $m=2$, full rank. Rounding these parameters by constant factors is harmless (one may specify a fixed rational exponent or use $m$ by integer comparisons for Strassen). The following costs are per batch and per changed matrix respectively:
$$
 \widetilde O(N^a),\qquad \widetilde O(N^2 s_0^{a-2}),\qquad
 s_0=\min(N,\,O((p+1)^6 N/m+Km)).
 \tag{2}
$$
In (2) use an upper bound with a sufficiently large absolute coefficient. Even when $s_0=N$ the bound by $O((p+1)^6 N^{1-1/a})$ holds. The base point and each changed matrix have order $N$. A change from the base is given as a product of width $O(K)$ plus error $\le u^{1/4}$, factors of norm at most $H^{10}$. Changes are allowed to depend on every earlier result.

At setup choose the radius, store $S_d$ and all merge pivot inverses at the base for powers $d\le m$, including $J_m^{-1}$. Compress $C_m$ once by Hermitian diagonalization of $C_m C_m^*$, keeping the $b$ largest directions and projecting onto them. Its error is below $W^{-3/2}$ by Section 3 and the eigenvalue perturbation bound (the squared discarded norm is at most $W^{-4}+O(W^{-90})$). The stored factors are bounded by $2^{18}$. If full rank, simply store the original block and identity.

For clarity the next formulas describe exact updates before rounding.

1. For one edge the change of its two-site energy matrix has width $O(K)$ by expanding $G'^*G'-G^*G=G'^*(G'-G)+(G'-G)^*G$ with $G=[Y,-rI]$. Stack two child changes on the merged three sites by zero embedding, concatenating the factors. If the combined change is $UV^*$ and the old and new energy matrices in endpoint/interior order are $D,D'$, then
$$
 S'-S=[I,-D'_{ei}(D'_{ii})^{-1}]\ U V^*\ [I;-D_{ii}^{-1}D_{ie}]. \tag{3}
$$
Multiply out using the cancellation on the left for $D'$ and on the right for $D$. The width only doubles. Compute the new pivot inverse by
$$
 (J+U_i V_i^*)^{-1}=J^{-1}-J^{-1}U_i(I+V_i^*J^{-1}U_i)^{-1}V_i^*J^{-1}. \tag{4}
$$
The small inverse equals $I-V_i^*(J+U_i V_i^*)^{-1}U_i$ by multiplication. No lower bound on the singular values of either factor is needed. In (3) apply all dense matrices to skinny matrices, never compute an updated dense by dense product. Save updated blocks and inverse corrections at each size through $m$. Their widths are $O(Km)$. Use the base compressed cross block plus its change only at size $m$ for the continuation. Keep uncompressed child data for reconstruction.

2. At size $m$ write $C=UV^*$ with the concatenated base and change factors, and $J=D_m+E_m$ with inverse obtained by (4). In subsequent doublings the cross block is $U Z V^*$ with initial $Z=I$ and update $Z'=-Z V^*J^{-1}U Z$. The diagonal sum changes by $-CJ^{-1}C^*-C^*J^{-1}C$. It suffices to retain this sum, its inverse and the cross factors. For numerical safety **orthogonalize the fixed spans first**, as detailed below. Then $Z$ remains bounded. Update the inverse by (4), or recompute it from the size-$m$ inverse and the accumulated correction supported on the same two spans. A twisted endpoint inverse uses (4) with the additional cross terms. No per-step operator here requires more than width $O(s_0)$ besides preexisting dense factors. If a width reaches $N$, dense direct evaluation of the rest at the per-change price in (2) is allowed, including all path lengths and all twists queried below.

3. To orthogonalize a skinny matrix $U$ (likewise $V$), diagonalize $U^*U$ by Section 2, retain squared values greater than $W^{-1}$ and form $U$ times the retained columns divided by their indicated square roots. The result is within $W^{-80}$ of an isometry, since its Gram defect is below $W^{-85}$ (see the upper size bounds below). The norm of the component missed by its exact polar frame is below $2W^{-1/2}$ by splitting the computed eigencoordinates into retained and discarded and bounding the discarded Gram norm. Thus projecting the two sides of $C$ into the frames loses below $W^{-1/3}$, including rounding. Empty frames mean zero. Compute the initial core by projection, using skinny products. In exact arithmetic with orthonormal frames the core norm equals the cross-block norm, even when the spans overlap.

**Error ledger for (2).** The following loose bounds also specify how much precision is needed where a low-rank representation undergoes cancellation. Use the stated grid throughout. On exact data every path, merged pivot, endpoint sum and twisted pivot has norm and inverse norm below $R$ by the energy bounds. Uncompressed dense path recursion through $p$ levels amplifies local errors by at most $R^{20}$ per level by the inverse difference bound and three-factor expansion, adding at most $R^{20}u^{1/4}$ (also for the log determinant update with coefficient two). This is below $u^{1/5}$ in total, so the inverse bounds hold with a factor two. Log spacings in the search cost at most an additional $H^{10}$ in the division including numerator size and scalar errors, well within the slope allowance.

In the exact early update each of the two skinny factors in (3) grows by at most $10R^3$ per level including duplication. Thus up to size $m$ both are below $R^{10p}$, and the small matrices and their inverses in (4) below $R^{30p}$ by the displayed inverse identity. Treat the given input change error as a perturbation of $Y$ (or propagate it through the one-edge formula). The merge formulas are evaluated in factored form, so they can be compared to the exact formulas on this perturbed base change. To make this explicit the reference new matrix is the exact sum of the base and the supplied product. It differs from the intended stored matrix by at most $u^{1/4}$. The one-edge discrepancy for that comparison is at most $R^3u^{1/4}$. The exact formulas on the reference have the same energy bounds. A product, sum, extraction or inverse on operands and inverses below $R^{40p}$ multiplies small absolute errors by at most $R^{100p}$ and adds at most $u^{1/3}$ for a single rounded operation or inverse. A level uses fewer than 200 such operations on any dependency path, from forming embedded factors to applying (4) and (3). Hence even $R^{30000p^2}u^{1/5}<u^{1/6}$ covers the early computation and the dense comparison to the intended input. All comparisons remain within half the inverse margins. These estimates use no recurrences across different adaptive calls.

After projection at $m$ the only larger error is below $2W^{-1/3}$, using $R^{10p}\ll W^{1/10}$. For the exact continuation start with the true endpoint blocks at $m$ and the projected, compressed cross block, using exact polar frames of the computed spans. One can choose the initial core by projecting the computed block onto the exact frames. The resulting path differs by at most $3W^{-1/3}$ at $m$, so the dense recurrence through $p$ levels costs below $W^{-1/4}$, preserving all energy bounds with a factor two. In the actual skinny continuation keep the correction to the size-$m$ sum as two separate cores on the two orthonormal spans, each accumulating its own terms. Their norms are below $10pR^3$ by direct summation. The inverse in (4) for this combined correction, including any twist, has small inverse norm at most $R^{12}$ by the same identity. The cross core is bounded by $2R$. With at most 200 elementary operations per level and operands bounded by $R^{20}$, the preceding error argument with multiplier $R^{10000}$ per level gives a further error below $W^{-1/4}$ from grid errors, initial inverse errors and frame discrepancies $W^{-80}$. Thus all returned twisted inverses for lengths at least $m$ differ from the true means by less than $W^{-1/5}$. The ledger permits forming them as ordinary dense arrays by skinny products. Every stored magnitude, including intermediate small inversions and arithmetic in Section 2, fits $O(p^{12})$ bits with the grid and guard bits. Integer products may use a constant multiple of that width.

## 5. A cut test with a constant ratio of tolerances

A plain inverse mean can lose a square root on a narrow peak. Instead use the scalar filter
$$
 h(x)=\prod_{i=1}^{p}\frac{q_i}{x+q_i}
      =\sum_i \frac{a_i}{x+q_i},\qquad
 a_i=\frac{\prod_h q_h}{\prod_{h\ne i}(q_h-q_i)}.
$$
This follows by clearing denominators and evaluating at the distinct poles. Compute coefficients by exact rational arithmetic of polynomial in $p$ bit size then round. Their magnitudes are at most $t^2(2p)^p<R$. Matrix means of $h(F^*F)$ on twisted grids of length at least $m$ now cost (2) and have norm error below $W^{-1/6}$ by linear combination.

If anywhere on the circle $\sigma_{\min}(F)\le t$, a nearest $M$-grid point has singular value at most $2t$ by angular spacing and $r\le40$. Its filter trace is at least $5^{-p}$. Thus the full mean trace exceeds $2^{-4p}$. If the computed trace is below $2^{-4p}$, certify a safe cut. Otherwise split $z^d=\zeta$ into its two equal halves using the square roots of $\zeta$, taking the larger computed mean trace and continuing to length $m$. Each step loses at most $2NW^{-1/6}$ in true mean trace. At length $m$ choose the largest computed diagonal index $h_0$. Its true mean is at least $2^{-4p}/(2N)$.

Recover just column $h_0$ for every remaining point. For each regularization, solve the twisted path with right hand side the coordinate vector at site zero. The initial solution there is $T_m(\zeta)^{-1}e_{h_0}$. Set $x_m=\zeta x_0$ and fill in midpoints of intervals of length $2d$ by
$$
 x_{h+d}=-J_d^{-1}(C_d^*x_h+C_d x_{h+2d}).
$$
Use the stored updated child data. At each level all right hand sides are evaluated by shared matrix products of width at most $m$. The Fourier sums $\sum_{h=0}^{m-1}z^{-h}x_h$ equal $(F(z)^*F(z)+q_i I)^{-1}e_{h_0}$ by the normalized modes. Even direct sums cost $O(Nm^2)\le O(N^2)$ up to constants. These points are obtained by continuing the signed square roots on the whole remaining tree, with only $O(m)$ nodes. The exact solution norm on the entire cycle is at most $t^{-2}$. The midpoint error multiplier per level is below $R^{10}$ and the initial error below $W^{-1/5}$, so even after summation and partial fractions all column errors are below $W^{-1/7}$. This step avoids an uncharged dense inverse for a new twist of short length.

Choose a point maximizing the computed real diagonal in this column. The exact filtered column has norm at least $2^{-5p}$ since $N\le H$ and all comparison errors total less than $2^{-6p}$. Its component on singular directions of $F$ above $16t$ has norm at most $129^{-p}$. Since $\|F\|\le140$, the normalized computed column has residual below $17t$, including normalization to $u^{1/3}$ and the twist errors. This proves the claimed dichotomy.

## 6. Geometry, safe splits and backward error

Start with the input rounded on the grid and the square centered at zero with half-width 2. At a square of half-width $s>H^{-3}$ and center $b_0$, take a vertical cut with center $c=b_0-16s$ and the selected radius from Section 3. Then use a horizontal cut at $b_0-16\mathrm i s$ on each child, retaining the original coordinate center in the horizontal direction of measurement. More precisely, for the second cut use the **same old square center** $b_0$ in that formula. Use a fresh batch for each new node. A full pair of cuts gives four possible squares of half-width $3s/4$, with coordinate centers shifted by $\pm s/4$ independently. In units of $s$ relative to the old center the inside part of a vertical circle has $x\le1/4$, and in the old square $x<-1/2$ implies inside since $15.5^2+1<(63/4)^2$. Thus the left interval $[-1,1/2]$ and right interval $[-1/2,1]$ suffice. The horizontal calculation is identical with the coordinates exchanged. The intermediate rectangles keep the old vertical extent. There are fewer than $40L$ individual cuts along any path by geometric shrinkage. All centers have modulus below 40 and all radii meet Section 3's bounds. A scalar block may always finish directly.

**Failed test.** Freeze one column in the current active block. A unit witness $x$ can be sent to a phase times the first coordinate by a single reflector $I-2ww^*$ with $w$ proportional to $x+\alpha e_1$, $\alpha=x_1/|x_1|$ or one for zero. This follows by multiplication, with denominator norm at least one. Use the actual dyadic vector interpreted at unit length. The phase can be computed to grid accuracy by dividing the integer pair by its length using squared comparisons, even near zero. Store $w$ to component error below $u^{1/2}$ and use the explicit rank-one formula in $O(N^2)$ scalar work. The exact comparison reflector leaves a lower first column of norm below $17t$. Masking gives error below $20t$ including roundoff. Frozen columns are left alone by later basis changes.

For reuse within a batch, keep the same order $N$, replacing the removed row and column in the **test matrix only** by a dummy scalar $c$ with all its cross entries zero. The dummy residual modulus is $r\ge H^{-4}$ and its filter contribution per direction is at most $(2t^2/r^2)^p<2^{-10p}$. Thus the maximizing diagonal at length $m$ is active. The exact filtered column has zero dummy part. Explicitly drop any such roundoff before normalization. Safe tests apply to the active block as well. Each two-sided reflector changes the matrix by at most two outer products (apply each side successively) and erasing a row and column and inserting the dummy takes at most two more. Use the computed outer products as change factors. Their individual norms are bounded by 200 by the active norm bound below and the dummy bound. For each of at most $K$ updates the discrepancy from stored data is below $1000N^2u^{1/2}$ by dot-product rounding, hence the aggregate error is below $u^{1/4}$, and the concatenated factor norms are below $H^{10}$. This verifies Section 4's interface on the actual adaptive trajectory. At $K$ failures restart from the remaining active block at the same geometric depth with a fresh radius. If no active block remains, stop that branch.

**Successful test.** Here we can afford dense square-rate work once. We detail how to split without any condition on individual roots. For $X=(A-cI)/r$ on the active block let $G(z)=I-zX$. We have $\|G(z)^{-1}\|\le40/t$ on the unit circle. Use $M$ nodes as before. For $1-\gamma\le |z|\le1+\gamma$, $\gamma=t H^{-8}$, the bound is at most $80/t$ by the inverse identity since $\|X\|\le100H^4$. The grid mean of $G^{-1}$ equals the inside spectral projector up to error $R^{-10}$.
Indeed the Laurent coefficients have norms at most $(80/t)\exp(-\gamma |k|/2)$ by taking Fourier coefficients on the outer and inner circles. The Laurent expansions follow by partial fractions and geometric series on the annulus. Only multiples of $M$ survive, and $M\gamma> M^{4/5}$. For the constant coefficient split the characteristic polynomial into inside and outside factors. The two kernels of these factors evaluated at $X$ are complementary by the polynomial Euclidean algorithm and Cayley-Hamilton (compare coefficients in the adjugate identity). On the inside part the inverse has ordinary power series with constant identity. On the outside part it is regular at infinity with value zero. This identifies the coefficient even for defective matrices. Polynomial factorization here needs only the elementary minimum modulus argument for a complex polynomial, whose modulus tends to infinity at infinity and cannot have a positive minimum by choosing a small increment whose first nonconstant Taylor term points against the value.

For the actual computation take the twisted path $\zeta=1$ with energy $\sum\|x_h-X x_{h+1}\|^2$. The full normal matrix has eigenvalues in $[t^2/1600,(1+\|X\|)^2]$ by the Fourier modes. All interior eliminations are principal eliminations of this cycle, so have pivot and inverse norms below $R$. Endpoint blocks of an open subpath are bounded above by setting interior variables to zero, even though the open path need not be positive definite. The same merge formulas therefore apply with $Y=I$, forward coefficient $-X$ and zero penalty. Solve the cycle with right side at site zero equal to identity, using the endpoint inverse and midpoint formula. Only site zero and its predecessor are needed, found by following the last subinterval at each level. If $D$ denotes the normal matrix and $F$ the cycle operator, block zero of $D^{-1}F^*$ is the desired mean in the sense of its $(0,0)$ block. Explicitly it is $D^{-1}_{00}-D^{-1}_{01}X^*$, and $D^{-1}_{01}=D^{-1}_{M-1,0}$ by translation. The dense recurrence of Section 4, with multiplier $R^{20}$ also for each midpoint, gives arithmetic error below $u^{1/6}$ (the exact solution norm is below $R$). Thus the projector error is below $2R^{-10}$.

Every nonzero singular value of the projector is at least one since it acts identically on its range. Diagonalize the computed projector times its adjoint, taking values above $1/2$ first. The represented Hermitian matrix is within $R^{-8}$ of the exact one. Rank agrees and the selected orthogonal projector differs from the true range projector by at most $10N R^{-8}$ by the opposite-group eigenvalue equation argument of Section 2. Project both frame groups onto the true spaces and normalize for an exact comparison unitary within $R^{-7}$ of the stored one. With this comparison the transformed active matrix is block upper triangular with the intended spectra, since the first space is invariant. Compute both diagonal children and the upper cross block, masking the lower one. Error relative to that exact transform is below $R^{-6}$ including rounding. Empty groups are allowed.

**Inheritance.** At entry to depth $j$ maintain the following bound on the current block outside its assigned closed rectangle.
$$
 \|(zI-A)^{-1}\|\le H^{-10}/t\quad\text{outside at entry}.
$$
It holds initially by the geometric series. Compare the entire block at depth entry to the product of the exact reflector conjugations, keeping the frozen prefix, with actual stored active blocks and ideal updates of older upper cross blocks. Through all restarts at that depth the discrepancy is at most $20nt$ by adding the one-column bounds. This gives $20nt\cdot H^{-10}/t<1/4$. Thus the whole transformed inverse is bounded by $2H^{-10}/t$, and the active inverse is a diagonal block of that inverse. This comparison uses ideal transformations on old upper cross blocks, without needing accuracy information from older tests.

At a success each exact comparison diagonal child inherits that bound outside the old rectangle and $1/t$ on the cut. In the excluded half of the circle (exterior for the inside child, interior for the outside child) the latter bound follows by the maximum principle on each unit bilinear form of its resolvent. These rational functions have no poles there, tend to zero at infinity and admit no strict interior maximum in modulus by the first nonconstant Taylor term argument. Consequently everywhere outside the new rectangle the inverse is bounded by $1/t$, by the geometry above. Stored child errors of $R^{-6}$ increase this to at most $2/t$, less than $H^{-10}/t_{j+1}$ since $t_{j+1}=t H^{-20}$. This proves the induction. No confinement of the original matrix has been assumed.

**Terminal squares.** For $s\le H^{-3}$ set $X=(A-b_0I)/H^{-2}$. The square contains the spectrum and $G(z)^{-1}$ is analytic for $|z|\le2$. On $|z|=1,2$ it has norm below $2/t$ by applying inheritance at $b_0+H^{-2}/z$. Thus $\|X^k\|\le(2/t)2^{-k}$ by Fourier coefficients on radius two. Block zero of the same inverse normal cycle gives the mean of $G^{-1}G^{-*}$. It differs from
$$
 D=\sum_{k\ge0} X^k(X^*)^k,\qquad D-XDX^*=I
$$
by at most $100t^{-2}2^{-M}$, summing all unequal pairs with difference divisible by $M$. Dense errors are as before. With the comparison basis $V$ and decreasing diagonal $D_0$ of its Hermitian decomposition we have $D/2\preceq V D_0 V^*\preceq 2D$ since $D\succeq I$. Consequently $Z=V^*XV$ satisfies $Z D_0 Z^*\preceq4D_0$. Row $i$ gives $|Z_{ih}|\le2$ for every $h\le i$. Masking the strictly lower triangle in the original scale costs at most $2nH^{-2}$ in Frobenius norm plus $R^{-6}$ for arithmetic. These terminal blocks are disjoint.

**Assembly and work.** For an explicit implementation keep the whole transformed array and accumulated basis. A reflector uses rank-one applications to the full array. At a successful split or terminal change on $N$ active coordinates apply the dense changes to the corresponding rows and columns and basis, tiling into $N$-squares at cost $\widetilde O(n N^{a-1})$. Mask only the new lower entries. The exact comparison changes are unitary. Each successful or terminal application contributes less than $R^{-5}$ outside the stated masking budgets by two-product expansion including any $\sqrt n$ loss from masking. The number of all changes is at most $n(40L+3)$ since each geometric level has total block order at most $n$ and there are at most $n$ freezes. Even summing terminal costs separately the total difference from exact comparison conjugation is at most
$$
 2nu+20n H^{-20}+2n^2 H^{-2}+ n(40L+3)R^{-5}<e/10.
$$
This closes the induction that active norms stay below two. For the accumulated basis the per-change distance increment is below $R^{-5}$ while its norm is below two by one product expansion, closing this bootstrap as well. Both Gram and reconstructed residual errors are therefore below $e$.

At a node initially of order $N_0$, a batch starting with order $N\le N_0$ that consumes $K$ failures charges setup $\widetilde O(N^{a-1+2/a})$ per failure. At most one unfinished batch per node costs $\widetilde O(N_0^a)$. Each changed test in (2) costs at most
$$
 \widetilde O(N^{2+(1-1/a)(a-2)})=\widetilde O(N^{a-1+2/a}).
$$
A successful test is charged to its node. Sum over failures and levels. Full-array reflector work is $\widetilde O(n^3)$ and full-array dense changes sum to $\widetilde O(n^a)$ by total order per level. This proves the first assertion.

## 7. Pencils

Only cubic additional work is needed. Diagonalize $B^*B$ by Section 2. Take $\alpha=H^{-3}$. Sort the represented eigenvalues at least $4\alpha^2$ first. For those columns of the comparison basis $V_1$, divide $BV_1$ by the indicated singular values. The Gram defect is below $W^{-90}$ by the representation estimate. For the other columns $V_2$, $\|BV_2\|\le3\alpha$. Complete the normalized large columns by applying the projector routine of Section 2 to identity minus those columns times their adjoints. The exact comparison large columns are their polar normalization, which moves them by at most $2W^{-90}$. The stored complementary projector is within $10W^{-90}$ of the intended one. For the frame routine here use its half-threshold sign first (the gap is at least $1/3$), then align to the intended complement using the opposite-group estimate. Thus stored bases are within $W^{-70}$ of the indicated exact bases. This includes empty or full groups. Form $B'$ with the large singular values and $2\alpha$ on the complement, rounding to the grid. Then $\|B'-B\|\le6\alpha$, $\sigma_{\min}(B')\ge\alpha$, $\|B'\|<2$.

Compute the contraction $C=(\alpha/2)(B')^{-1}A$ to $W^{-20}$ by Section 2 and apply the proved Schur algorithm with tolerance $H^{-10}$ to the stored contraction. Its own $L$ is $O(L)$ in the original parameter. Write its answer $V,T$. Compute $B' V\approx U J$ by ordinary QR to $W^{-10}$ with upper triangular $J$. To specify this last elementary implementation, eliminate entries by adjacent two-row unitaries whose first column is the current pair divided by its norm, second column $(-\bar y,\bar x)$ for normalized pair $(x,y)$, using identity for zero. Divide integer numerators by their length by squared comparisons. Round entries within $2u$, accumulate the unitary and mask the eliminated entries. Each exact comparison rotation annihilates the actual stored pair. The two updated rows incur Frobenius error at most $100nu$ while norms stay below four, and the same bound holds for the two columns of the accumulator. Summing at most $n^2$ steps proves the claim and closes the norm bounds. The two output factors are $(2/\alpha)JT,J$ with bases $U,V$. Indeed $A=(2/\alpha)B'C$. Since $\|T\|\le2$ by the Schur guarantee and near unitarity, the error for $A$ is below $20H^{-10}/\alpha$ including rounding. For $B$ the error is below $6\alpha+4H^{-10}$ by $\|VV^*-I\|\le H^{-10}$. Initial rounding of both inputs fits the margins. No regular pencil assumption enters.

## 8. Scope of verification

Run `python3 -IB verify.py`. The script rejects both optimization flags. It uses exact fractions for the tilted minors, determinant recurrence, inverse updates, filter and complex twists, deflation, projected solves, the two opposite Fourier conventions, hidden Stein metric and singular chart repair. It checks (6) and (7) on dependent updates that cancel exactly, (8) with singular cores, and (9) against independent non-real shifted solves. It compares a 160-bit rounded recurrence to exact arithmetic at a defective pole, checks the seed Laurent coefficients and entropy inequality with integers, and tests the trimmed search against concentrated secant jumps. The logarithmic secants on actual paths use 100-digit Decimal arithmetic without interval certification. The finite checks exercise identities used by the proof. They do not establish the asymptotic estimates, implement fast matrix multiplication, or constitute an end-to-end high-dimensional solver. The proof uses very large guard powers and gives no practical crossover. The exponent improvement comes from reusing work during sequential deflation. It gives no worst-case guarantee that a cut itself splits off many columns.

## 9. Cubic refinement by caching the endpoint maps at every scale

This section strengthens the bound to $\widetilde O(n^3)$ with the same word budget. It replaces the batch parameters, radius search, update implementation and last grid reconstruction. It leaves the filter, splitting, geometric induction, assembly and pencil reduction unchanged. We use $a=12/5$, justified independently in Section 10. Throughout this section a superscript zero refers to the batch base. Use
$$
 m=2^{\lfloor(29/100)\log_2 N\rfloor},\qquad
 K=\lfloor N^{2/5}\rfloor .
$$
Take $m=2$ if smaller. For the finitely many very small orders direct dense operations suffice. All powers for parameter choices can use integer comparisons. In particular
$$
 Km=O(N^{0.69}),\qquad N/m=O(N^{0.71}).
$$
A wide array below has at most $w=O(p^{12}N^{0.71})$ columns. A fresh array at path length $d\le m$ has $O(d)$ columns. These are size bounds, independent of any linear independence. Products of three dimensions at most $O(N)$ with **two** dimensions at most $w$ cost $\widetilde O(N w^{a-1}+w^a)=\widetilde O(N^2)$ by square tiling, since $1+0.71(1.4)=1.994$. This bound still applies if a dimension is a polylogarithmic multiple of $N$. A dense $N$ by $N$ times a wide array is **not** included. We specify every place where a dense operator is needed.

### 9.1. Simultaneous compression

At setup obtain, for every dyadic $2\le d\le m$ and every regularization, a factorization of $C_d^0$ to error $W^{-3/2}$ with width at most
$$
 b_d=\min(N,\lceil10^{10}p^{10}N/d\rceil).
$$
Use $b_1=N$. Here are details showing that a *single* radius suffices. Apply the secant search to $f=\sum_{i,d} f_{i,d}/d$ using the functions of Section 3 for each path length. Its slope is between zero and $2p^2N$ since there are at most $p$ lengths. Take a fine grid of $G=2^{\lceil\log_2(10^6 p^2 m)\rceil}$ equal radius steps. Consecutive log spacings are in $[1/(100G),1/G]$. Store an interval of **indices of secants**, initially 1 through $G$. For index difference $D\ge100p$, discard $\lfloor D/(10p)\rfloor$ indices at each end and bisect the remaining index difference as equally as possible, sharing the middle index. Keep the half with smaller estimated endpoint slope increase. Use absolute slope errors $1/100$ as before. Stop when $D<100p$ and take a grid vertex in the retained interval between its extreme secants.

At step $h$ before stopping, the slope increase is at most $2p^2N/2^h+1$ by monotonicity and the halving comparison. The index difference is at least $G/(4\cdot2^h)$ and at most $2G/2^h$. Indeed each retained difference lies between $(1-1/p)D/2$ and $D/2$ while $D\ge100p$, and the depth is less than $p/2$ since $\log_2 G<p/2-2$. The final point has log distance at least $1/(10^5 p\,2^h)$ from the internal ends of both extreme secants of every such ancestor, by the discarded indices and the spacing bound. For each $d$ with $b_d<N$, take $2^h$ the largest power of two at most $d/(10^9 p^6)$. This is an actual nonterminal ancestor by the size of $G$ and the difference lower bound. Put $v=1/(10^5p\,2^h)$. The centered second difference of $f_{i,d}$ is at most $dv(2p^2N/2^h+1)$ by convexity and the weights. In (1), with $m$ replaced by $d$, for $k>b_d$ we get
$$
 \log\sigma_k(C_d^0)\le \log4000+v\left(d(2p^2N/2^h+1)/(2k)-(d-1)\right)
 \le \log4000-dv/2<-2\log W .
$$
This uses $d/2^h<2\cdot10^9 p^6$ and $dv\ge10^4p^5$. Section 4's projection gives the factors. If $b_d=N$ use the dense block itself. All searches and factorizations together take $\widetilde O(N^a)$ at setup. The compression is used for applying maps. We retain dense uncompressed base pivots and diagonal blocks as well.

### 9.2. Fixed maps and small cores

For each length $d\le m$ put $P_d=(D_d^0+E_d^0)^{-1}$. In setup store these dense operators, and for each operator $P$ in the list $\mathcal P=\{I,P_1,P_2,\ldots,P_m\}$ (dyadic subscripts) store its action on the left and right factors of every compressed $C_d^0$. This costs $\widetilde O(N^a)$ by padding. We call the arrays $PX$ for all these $P$ the stored images of $X$. Images are kept separately on each endpoint. Given the images of $X$, images of $X Z$ follow by ordinary right multiplication. All subsequent operations with wide cores use the two-small-dimension rule above.

Write the current one-edge coefficient as $G_0+AB^*$ with $G_0=[Y^0,-rI]$ and $AB^*=[Y-Y^0,0]$ up to the input discrepancy of Section 6. The width increases by a constant per freeze. Its normal matrix change is
$$
 U_1 Z_1 U_1^*,\qquad U_1=[G_0^* A,B],\qquad
 Z_1=\begin{pmatrix}0&I\\ I&A^*A\end{pmatrix}.
$$
Only the newly appended constant number of columns require fresh dense products for their images. Recompute the small core for the whole current list each time. The exact length-$d$ endpoint change is represented as $U_d Z_d U_d^*$ with width $O(Kd)$. On joining two copies, concatenate their embedded $U_d$ in endpoint and middle-site order as $[U_e;U_i]$ and use $Z=\operatorname{diag}(Z_d,Z_d)$. Put $B_0=[C_d^0;(C_d^0)^*]$, the base coupling from the middle to the two endpoints. Then
$$
 U_{2d}=U_e-B_0 P_d U_i,\qquad
 Z_{2d}=(I+Z U_i^*P_d U_i)^{-1}Z. \tag{6}
$$
This is obtained by first shearing the middle variable by minus its base minimizer coefficient $P_dB_0^*$ times the endpoints, decoupling the base. The updated middle inverse is
$$
 P_d-P_d U_i Z_{2d} U_i^* P_d .
$$
Expansion of the remaining Schur complement gives (6), also for singular $Z$. In particular the change of endpoint **columns** is completely independent of any updated pivot. Ordering the concatenated columns by original edge and seed makes the old columns unchanged by appending seeds.

Compute the images in (6) only on the fresh $O(d)$ columns. The images of $U_e$ are copies or zeros. $P_d U_i$ is already available. For each of the two cross products, multiply by the inner compressed factor adjoint and then by each precomputed outer image. Even classical work is $O(N b_d d)=\widetilde O(N^2)$ per image. Keep the images of old columns. The core calculation in (6) is redone from the one-edge core through all levels at each query. It only uses stored images and products with two small dimensions. Thus no dense operator is applied afresh to a growing list.

Here is a useful exact bound for the core recursion. On the full length-$d$ path, let $U$ be the concatenated original embedded edge columns, $Z_*$ their block diagonal original core, $U_I$ the restriction to all interior sites, $D_I$ the base interior matrix and $D'_I=D_I+U_I Z_* U_I^*$. Then the recursively obtained core is
$$
 Z_d= Z_*-Z_* U_I^*(D'_I)^{-1}U_I Z_* . \tag{7}
$$
To verify this without cancellation of a deficient matrix, adjoin free coordinates $y$ and use the update quadratic form $(U^*x+y)^* Z_*(U^*x+y)$ on all sites $x$. Eliminate interior sites holding endpoints and $y$ fixed. The $y,y$ block gives (7) in one elimination. At a merge the same shear gives (6) with the two sets of $y$ retained, so its $y,y$ block is exactly the same core. Strict positivity of the interior block suffices even for an indefinite augmented matrix. Equation (7) bounds all exact cores by $R^{10}$, since embedded edge arrays have norm at most $2H^{12}$ and the new path remains coercive. The small inverse in (6) equals $I-Z U_i^*(J')^{-1} U_i$ with $J'$ the true changed middle pivot. All exact propagated columns are bounded by $R^{10p}$ by (6)'s first equation. These estimates replace any assumption of stable multiplication of the successive cores.

### 9.3. Continuing past the cache

At length $m$ write the changed sum as $J=J^0+L Z L^*$ by juxtaposing the two endpoint rows of $U_m$ with two copies of its core. Its cross block is the compressed base cross block plus $U_{m,1}Z_m U_{m,2}^*$. Put all their left and right columns into one wide array $V$, including $L$. Its images are available. Orthogonalize the union by the Gram method of Section 4, retaining values above $W^{-1}$ and using the explicit right multiplier also on each image. Denote the resulting frame by $F$. Form cores by projection, for instance $F^*L Z L^* F$. Discarded components have norm below $2W^{-1/2}$ before the small core factors, costing less than $W^{-1/3}$ per represented change. Use
$$
 J_d=J_m^0+F A_d F^*,\qquad C_d=F B_d F^*\qquad(d\ge m).
$$
For any core $D$ needed at that level, including $A_d+\zeta B_d+\bar\zeta B_d^*$, use
$$
 (J_m^0+F D F^*)^{-1}
 =P_m-(P_m F)(I+D F^*P_m F)^{-1}D(P_m F)^*. \tag{8}
$$
For $D=A_d$ let $T$ be the compression of this inverse by $F$. Doubling subtracts $B_d T B_d^*+B_d^* T B_d$ from $A_d$ and replaces $B_d$ by $-B_d T B_d$. Computations use only small matrices, the images and $F^*P_m F$. For trace or diagonal queries in Section 5 never materialize the second term of (8). Multiply the skinny factor by its core and take matching row inner products in $O(Nw)$ additional work. The diagonal of $P_m$ is stored. No dense by wide operation occurs. An empty frame just gives $P_m$.

### 9.4. Final grid by an entire family of loads

The midpoint reconstruction of Section 5 could cost too much here. After selecting the diagonal index $h_0$, take **one independent load column per site**, with $e_{h_0}$ inserted at that site only. On a path of length $d$ use sites $0,\ldots,d-1$, excluding the right endpoint. Condense these $d$ columns to its two endpoints under the current matrix. Keep all their images. At $d=1$ the two rows are $e_{h_0},0$, and their images are just dense columns. Merge two copies by zero embedding and concatenation. With endpoint and middle loads $b_e,b_i$ the new endpoint loads equal
$$
 b_e-\begin{bmatrix} C_d\\ C_d^*\end{bmatrix}
 (D_d+E_d)^{-1} b_i . \tag{9}
$$
Indeed this is ordinary right-hand-side elimination. Use (6)'s changed middle inverse and the available $P_d b_i$. The base cross part and every requested image of it use the setup factors at cost $O(N b_d d)$ per image. The changed cross part uses the images of $U_d$ with its core and products having two small dimensions. Thus all load images are available through $m$ at the same quadratic times logs price.

At $m$ combine loads as $b_{\rm left}+\bar\zeta b_{\rm right}$ and apply (8) for the twist, using the available $P_m$ images of the loads. The resulting $N$ by $m$ array contains site-zero responses $v_h$. For every $z^m=\zeta$,
$$
 \sum_{h=0}^{m-1} z^h v_h=(F(z)^*F(z)+q_i I)^{-1} e_{h_0},
$$
where $F(z)=Y-rzI$ as in Section 3, distinct from the frame in (8). This time the sign of the Fourier power is **positive**, since the input load itself is the mode. These sums cost $O(Nm^2)$. Combine the regularizations and select and normalize as in Section 5.

### 9.5. Precision and total cost of the refinement

Here are explicit margins for the extra factored calculations. Compare the early computation to the exact path for the exact sum of the supplied seed products as in Section 4. In (6) and (9) first use the **exact uncompressed** base blocks for comparison. The dense base arithmetic and inputs have errors below $u^{1/6}$ as before. Each stored compressed factor pair has product error below $W^{-3/2}$ and individual norms below $2^{18}$. Using its precomputed images introduces at most $R^5 W^{-3/2}$ operator error per base cross map, including the dense setup rounding. The reference loads in (9) equal one-shot condensed loads, with norm below $R^4$ by the original energy and inverse bounds. Exact load images, seed images, all early products and small inverses are bounded by $R^{100p}$ by (6), (7) and the displayed inverse identities. Compute each image on **the same original columns** throughout the batch. Older columns are never remapped after a new seed arrives. Thus a dependency path for their numerical errors has at most $p$ merge levels, regardless of the number of freezes. In particular early cached images can be computed alongside each level’s cores and loads in the order of the dyadic lengths. In each level the images, cores, inverse corrections and loads take fewer than 500 successive product, sum, extraction or inverse steps. Take the max error over all arrays, allowing a factor $R$ for concatenations. A single step amplifies it by at most $R^{300p}$ by the product and inverse rules, adding at most $W^{-7/5}$ for grid and base compression errors. Therefore the errors through all early levels are below
$$
 R^{200000p^2} W^{-7/5}<W^{-6/5}.
$$
Here parallel concatenation of previously cached columns can be charged once at each level, since their individual exact targets are independent of later appends. This comparison also bounds the error between the stored $P_m V$ and $P_m$ applied to the stored $V$, up to a factor $2R$. No inverse of a tall factor is used.

In Section 9.3 take the exact polar frame of the computed normalized columns for reference. On the stored $V$, the Gram computation and eigensolver have errors below $W^{-90}$, so the frame estimates of Section 4 apply even at threshold ties. The right multiplier of the retained columns has norm below $2W^{1/2}$. Consequently the error on its $P_m$ image, including the last comparison to a polar frame, is below $W^{-1/2}$. The projection errors on the sum change and the cross block are below $3W^{-1/3}$ by the preceding bounds. For the exact continuation, both cores are bounded by $10R$ because they are orthogonal compressions of the cross block and the difference of two sums. This holds inductively by comparison to dense doubling as in Section 4, costing at most $R^{20p}$ in amplification. The inverse in (8) is bounded in the small coordinates by $1+\|D\|\|(J_m^0+FDF^*)^{-1}\|$ by the inverse identity. With operands below $R^{20}$, the $R^{10000}$ per-level bound of Section 4 applies, including the final application to the loads. Altogether the errors in inverse diagonals and site-zero responses are below $W^{-1/5}$, leaving the same $W^{-1/7}$ after Fourier summation and filtering. The estimates are smaller than the inverse margins throughout, closing the perturbation induction. All numerical steps still fit the original grid and magnitude budgets. For clarity $p\ge 10000\cdot34^2$, so $200000p^4<p^5/5$, as used in the early ledger. The perturbation of a supplied seed product by the small discrepancy from the tested matrix is charged by comparing dense path recurrences on the two nearby inputs, never by trying to recover individual seed factors from a rounded matrix.

Setup is $\widetilde O(N^{12/5})$ and each test costs $\widetilde O(N^2)$. A full batch charges $\widetilde O(N^2)$ setup per failure. Charge the last partial batch and a successful split once per node as in Section 6. With at most $n$ failures, the full work for either problem is $\widetilde O(n^3)$. This refinement is deterministic on every branch and never calls a rectangular multiplication theorem.

## 10. Elementary square multiplication at exponent 12/5

For self-containment this is a derivation of the classical first-power [Coppersmith-Winograd construction](https://doi.org/10.1016/S0747-7171(08)80013-2) with slack. No contemporary exponent record or uniform rectangular algorithm is needed. Constants can be enormous.

Use three sets of variables $x,y,z$ indexed $0,1,\ldots,6,7$, of types $0,1,2$ respectively (indices 1 through 6 have type 1). In the following expression $\prod$ means take the indicated linear form in each of $x,y,z$ and multiply the three:
$$
 t^{-2}\sum_{i=1}^{6}\prod(x_0+t x_i)
 -t^{-3}\prod(x_0+t^2\sum_{i=1}^6 x_i)
 +(t^{-3}-6t^{-2})\prod(x_0+t^3 x_7).
$$
All negative powers cancel. The constant term consists of the three permutations of $\sum_{i=1}^6 x_0 y_i z_i$ and of $x_0 y_0 z_7$, by expansion. Hence the $s$-fold tensor power of this constant term has an exact rational decomposition into at most $(9s+1)8^s$ products of three linear forms. Indeed take the tensor power of the polynomial and interpolate its constant term from $9s+1$ positive integer values (multiply each value by the product of the linear root factors of the other points evaluated at zero, normalized to one at its own point). Each value has eight terms per tensor factor.

Take $s$ a multiple of 60. Retain only type strings on each leg with counts $(21,38,1)s/60$. Each allowed triple sums to two coordinatewise. The positions of each type two force the two other entries to be zero. Thus each permutation of $(2,0,0)$ occurs $s/60$ times and each permutation of $(0,1,1)$ occurs $19s/60$ times. Conversely all these arrangements are present. They form a regular tripartite hypergraph, by coordinate permutations and symmetry of the legs, of positive degree $D$ with
$$
 V=s!/((21s/60)!(38s/60)!(s/60)!)
$$
vertices per part. Any two vertices in different parts determine at most one edge. Each edge represents the trilinear form for three square matrices of dimension $d=6^{19s/60}$, because the three groups of matched indices on the pairs of legs supply the three independent summation indices of $\sum X_{ij}Y_{jk}Z_{ki}$.

We detail the deterministic extraction of an induced matching. Use an odd modulus $P=12D+1$. There is a subset $S$ of the residues of size at least $P\exp(-O(\sqrt{\log P}))$ containing no nonconstant three-term arithmetic progression. For large $P$ take $k=\lfloor\sqrt{\log P}\rfloor$, $b=\lfloor(P/4)^{1/k}/2\rfloor$. Use $k$ digits in base $2b$ from $0,\ldots,b-1$ and select the most common squared Euclidean length. This gives at least $b^k/(kb^2+1)$ points, with the stated bound by taking logs. There is no wrap or carry in pair sums or doubles. Equality of a midpoint and two endpoints on a sphere forces equality by the squared distance identity. Small moduli use a singleton with a larger absolute constant.

Enumerate all weights $w\in(\mathbb Z/P)^s$ and offsets $a,b'$ modulo $P$. For type strings $i,j,k'$ use the three labels
$$
 a+w\cdot i,\qquad b'+w\cdot j,\qquad
 (a+b'+w\cdot(\mathbf 2-k'))/2
$$
modulo $P$. Retain vertices labeled in $S$. On any retained edge all three labels coincide. The fraction of assignments retaining a fixed edge is $|S|/P^2$, since for each $w$ the offsets specify any desired first two labels uniquely. Conditional on retaining that edge the weights are uniformly enumerated. An additional edge meeting it requires the same common label, imposing a nonzero difference dot product equal to zero on one of the other legs. A nonzero coefficient is $\pm1$ or $\pm2$, invertible modulo $P$. Thus the fraction with this collision is at most $1/P$. At most $3(D-1)$ neighbors exist. By summing the counts some assignment gives at least
$$
 (1-3(D-1)/P)VD|S|/P^2 \ge V\exp(-O(\sqrt s))
$$
isolated retained edges, since $D\le 3^{2s}$. Keep only vertices of those isolated edges. No other edge can survive. Enumeration and taking the first assignment meeting the average is deterministic. Denote the number kept by $h$.

The restricted tensor computes $h$ independent order-$d$ products with at most $r=(9s+1)8^s$ bilinear products by treating the third linear forms as output coefficients. From integral bounds on $\sum_{j=1}^b\log j$ between the integrals of $\log x$ from 1 to $b$ and 1 to $b+1$, one gets
$$
 \log V=s\left(\log60-(21\log21+38\log38)/60\right)+O(\log s).
$$
Consequently $r/h<d^{12/5}$ for sufficiently large fixed $s$. The strict limiting inequality is exactly
$$
 8^{300}21^{105}38^{190}<60^{300}6^{228}.
$$
We can enumerate multiples of 60 until $r/h+1<d^{12/5}$, since the ratio to $d^{12/5}$ tends to zero. This finite preprocessing is independent of the problem size. Also $r/h\ge d^2$ since the independent outputs span that many dimensions per copy (put identity on one side).

For completeness start with one padded order-$d^j$ task and fill a group of $h$ with zero tasks. Apply the fixed decomposition in blocks, recursively regrouping all resulting products of the same size into batches of $h$, padding the last. The number of products at depth $i$ satisfies $T_{i+1}\le(r/h)T_i+r$, hence $T_i=O((r/h)^i)$ with fixed constants. Additions at each depth cost $O(T_i d^{2(j-i)})$ up to fixed factors, giving $O((j+1)(r/h)^j)$ scalar operations. The scheme is valid on ordered block products by expansion. Clear a fixed common denominator in the two input transformations and output transformation and track the common scale at each level. Integer magnitudes grow by fixed factors per descending linear transformation, are multiplied once at leaves and grow by fixed factors per ascending linear transformation. The total scale is a fixed constant to $O(j)$ powers, removable by exact division. This adds only $O(\log n)$ bits to the original product widths. The seed can be fixed in the program, or found by the indicated constant search. This completes the elementary bit-cost proof.
