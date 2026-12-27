# Normal spectral matching below 1.49 and two sharp lattice constants

Let $A,B$ be complex normal matrices of the same finite order. Let $d_\infty$ be the minimum over bijections between the eigenvalue lists, with multiplicities, of the largest paired distance. Write $E=A-B$, use the Euclidean operator norm and set

```math
w(E)=\max_{\Vert x\Vert=1}|x^*Ex|,\qquad
J(E)=\left\Vert \frac{E^*E+EE^*}{2}\right\Vert^{1/2}.
```

Writing $E=X+iY$ with Hermitian parts gives $J(E)^2=\Vert X^2+Y^2\Vert$. By Cauchy-Schwarz on the two expectations and the triangle inequality, $w(E)\le J(E)\le\Vert E\Vert$.

**Theorem 4 (universal matching).** In every finite order, for positive matching distance,

```math
\boxed{d_\infty(A,B)<\frac{148999}{100000}J(E)
\le\frac{148999}{100000}\Vert E\Vert.}
```

Thus $C_{\rm normal}\le 1.48999<1.49<\pi/2$. A stronger statement gives an explicit Schur multiplier supported on admissible matches whose output on the unitary change of eigenbasis has smallest singular value greater than $10^{-5}$ at the threshold in Section 1.

**Theorem 3 (parity lattice).** Suppose selected labels of $A$ are even sites and selected labels of $B$ are odd sites of $\mathbb Z+i\mathbb Z$, with parity the sum of the two coordinates modulo two. Use the fixed unit of separation. If the spans of the selected orthonormal eigenvectors intersect nontrivially, the best $C$ in $1\le Cw(E)$, $1\le CJ(E)$ and $1\le C\Vert E\Vert$ is $\sqrt2$ in each case. The first is attained in order two. The other two are strict for finite matrices and approached by finite pairs with exact intersections.

For the selected projections $P,Q$, the best constant in

```math
\Vert PQ\Vert\le C\max\{\Vert PEQ\Vert,\Vert QEP\Vert\}
```

is $\pi/\sqrt2$. It stays sharp with a one-label Hall deficit and $d_\infty=1$. The same constant holds for the corresponding two simultaneous rectangular Sylvester differences. These statements also hold if the minimum selected cross distance is required to equal one. No rescaling by a possibly larger actual gap is asserted.

**Scope.** Theorem 4 improves the supplied $1.882$ operator bound and goes below the supplied scalar relaxation barrier $1.865$. It does not improve the $1.882$ numerical-radius bound or the supplied lower bound above $1.0373$ for $C_{\rm normal}$. The exact matching constant remains open. Sections 1 to 5 prove Theorem 4. Sections 6 to 8 independently prove Theorem 3. Run `python3 -IB verify.py` for the integer and rational certificate. No external data or search package is needed.

## 1. Filter the whole unitary before choosing a vector

Set

```math
D=\frac{100000}{148999},\qquad a=\frac{29}{125},\qquad
W(z)=(1-a)(1-|z|^2)_+^{3/2}+a(1-|z|^2)_+^{5/2}.
```

Use $\widehat W(u)=(2\pi)^{-1}\int_{\mathbb R^2} W(z)e^{-iu\cdot z}\,dz$. Write $k(t)=t\widehat W(t,0)$. Section 3 verifies $k\in L^1(0,\infty)$. The following vector estimate is the central step.

**Vector lemma.** Let $y$ be a smooth map from the plane to the unit sphere of a finite-dimensional real or complex Hilbert space, with

```math
\Vert\partial_1 y\Vert^2+\Vert\partial_2 y\Vert^2\le D^2.
```

Write $m(t)$ for the mean of $y(t\cos\theta,t\sin\theta)$ with normalized circle measure. Then

```math
\left\Vert\int_0^\infty k(t)m(t)\,dt\right\Vert>10^{-5}. \tag{1}
```

To apply this, write $H_A(u)=u_1\operatorname{Re}A+u_2\operatorname{Im}A$ and similarly for $B$. Suppose $J(E)\le D$. For **every** unit $x$ use

```math
y(u)=e^{iH_B(u)}e^{-iH_A(u)}x.
```

The two Hermitian parts of each normal matrix commute. The two partial derivatives of $y$ are $-i e^{iH_B(u)}X e^{-iH_A(u)}x$ and the same expression with $Y$ in place of $X$. Their squared norms sum to at most $J(E)^2$.

Let $F,G$ have orthonormal eigenvectors of $A,B$ as columns, with lists $\alpha,\beta$. In output coordinates $G$ and input coordinates $F$, the operator sending $x$ to the integral in (1) has matrix

```math
M_{ji}=W(\beta_j-\alpha_i)(G^*F)_{ji}.
```

Indeed Fourier inversion in polar coordinates gives this identity entrywise, with the angular average absorbing the inverse factor $1/(2\pi)$. Thus $\sigma_{\min}(M)>10^{-5}$ by compactness. A nonzero determinant term supplies a permutation with every paired distance strictly below one.

Equivalently, if Hall gives index sets $I,J$ of total size greater than the order with all cross distances at least one, the $J\times I$ block of $M$ vanishes. The columns in $I$ must be dependent. This would produce a unit input whose **entire vector integral** is zero. A common vector of two selected subspaces alone would only give a vanishing scalar matrix element. This difference is essential to the argument.

For positive matching distance divide both matrices by that distance. The filtered determinant would contradict the normalized distance one if the scaled $J(E)$ were at most $D$. This proves Theorem 4 from the lemma.

## 2. A discrete energy inequality on circles

Use $H=48$, $b=1/H$, $T=900$, $N=TH=43200$ and $I_i=[ib,(i+1)b]$, $0\le i<N$. Regard the restriction to radius $t$ as a unit vector $v(t)$ in the Hilbert space of square integrable vector functions on the circle with normalized measure. Its orthogonal decomposition into constant and mean-zero parts is $v(t)=m(t)+h(t)$. Use $v_i,m_i,h_i$ for their means over $I_i$ with respect to $dt/b$.

The angular derivative has squared norm at least $\Vert h(t)\Vert^2$ by the circle Fourier series, since every nonconstant mode has squared frequency at least one. Transforming the derivative energy to polar coordinates and averaging gives

```math
\Vert v'(t)\Vert^2+t^{-2}\Vert h(t)\Vert^2\le D^2\qquad(t>0).
\tag{2}
```

In particular both $v$ and $m$ are $D$-Lipschitz. The variance equals half the mean squared distance between two independent values of $v$ in a cell, giving

```math
1-D^2b^2/12\le\Vert v_i\Vert^2\le1. \tag{3}
```

Here the mean squared difference of two uniform parameters in a cell is $b^2/6$.

Choose positive edge weights $q_0,\ldots,q_{N-2}$. Let $q(t)$ interpolate linearly with values $q_i$ at $(i+1)b$ and extend constantly to each outer endpoint. On $I_i$ let $\ell_i,r_i$ be the left and right endpoint values. Define

```math
\begin{aligned}
A_i&=\left(\frac{6i^2+4i+1}{12\ell_i}
               +\frac{6i^2+8i+3}{12r_i}\right)^{-1},\\
L_q&=\sum_{i=0}^{N-2}q_i+\frac{q_0+q_{N-2}}2 .
\end{aligned}
```

We claim

```math
\sum_{i=0}^{N-2}q_i\Vert v_{i+1}-v_i\Vert^2+
\sum_{i=0}^{N-1}A_i\Vert h_i\Vert^2\le D^2 b^2 L_q. \tag{4}
```

For the first term, the difference of adjacent means equals $\int \phi_i v'\,dt$ for the triangular function of height one at $(i+1)b$, zero outside $[ib,(i+2)b]$ and linear on each half. Its integral is $b$. Cauchy-Schwarz and $\sum q_i\phi_i\le q(t)$ bound the first term by $b\int_0^T q(t)\Vert v'\Vert^2dt$. For the second, Cauchy-Schwarz on $t=b(i+s)$ gives

```math
\Vert h_i\Vert^2\le
\left(\int_0^1\frac{(i+s)^2}{(1-s)\ell_i+sr_i}\,ds\right)
 b\int_{I_i}q(t)t^{-2}\Vert h(t)\Vert^2dt .
```

By convexity of the reciprocal, the first factor is at most $1/A_i$ by integrating $(i+s)^2$ against $1-s$ and $s$. These two estimates, (2) and $\int_0^T q(t)dt=bL_q$ prove (4).

## 3. Converting the integral to one finite vector constraint

The first-coordinate marginal of $W$ divided by $2\pi$ on $[-1,1]$ is

```math
P(z)=\frac3{16}(1-a)(1-z^2)^2+\frac5{32}a(1-z^2)^3 .
```

Scale the second coordinate by $\sqrt{1-z^2}$ and use $\int_{-1}^1(1-s^2)^{3/2}ds=3\pi/8$ and $\int_{-1}^1(1-s^2)^{5/2}ds=5\pi/16$, by the cosine power integrals. Thus $k(t)=t\int_{-1}^1P(z)\cos(tz)\,dz$. Integration by parts gives $k=-f'$ with

```math
f(t)=\frac1{125}\left(-\frac{288\cos t}{t^2}
-\frac{147\sin t}{t^3}-\frac{1305\cos t}{t^4}
+\frac{1305\sin t}{t^5}\right). \tag{5}
```

The removable values are $k(0)=0$ and $f(0)=1$ by Taylor expansion. Write $c_j$ for the four signed numerators. In the corresponding expansion of $k$ use $\sin t$ for even $j$, $\cos t$ for odd $j$, and numerators $d_j$ for $2\le j\le6$. The checker compares differentiation of (5) with $d_j/125=2(-1)^{\lfloor j/2\rfloor}P^{(j)}(1)$ and checks the two missing terms vanish. In particular $k$ is absolutely integrable.

**Tail.** Integrating by parts and bounding $\Vert m\Vert\le1$, $\Vert m'\Vert\le D$ gives the following bound on the norm of the integral from $T$ to infinity,

```math
B_T=\sum_{j=2}^5\frac{|c_j|}{125T^j}+
D\left[\frac{|c_2|}{125}\left(\frac{637}{1000T}+\frac2{T^2}\right)
+\sum_{j=3}^5\frac{|c_j|}{125(j-1)T^{j-1}}\right]
<\frac{1102}{10^6}. \tag{6}
```

Indeed $|\cos t|-2/\pi$ has integral zero over a period $\pi$, and its integral starting at $T$ up to any point is at most 2 in absolute value by removing whole periods and bounding the two nonnegative integrals separately. Integration against $t^{-2}$ thus costs at most $2/T^2$ beyond the mean contribution. The checker verifies $2/\pi<637/1000$.

**Variation.** Put $M_P=\int_{-1}^1P\le1/5$. On $[0,5]$, $|k''(t)|\le(t+2)M_P$ by differentiation under the integral. On $[5,\infty)$ use the elementary expansion. The resulting bound is

```math
\int_0^\infty |k''(t)|dt\le V_2=
\frac{45}{2}M_P+\sum_{j=2}^6\sum_{l=0}^2
\frac{|d_j|\binom2l(j+l-1)!}{125(j-1)!(j+l-1)5^{j+l-1}}<10.
```

On each cell the difference between $k'$ and its mean is bounded by the integral of $|k''|$ there. Consequently $\int_0^T |k'|$ is bounded by the total variation of the endpoint samples plus $bV_2$.

**Endpoint arithmetic.** With $K=10^{17}$ the code computes integers $F_i,C_i$ within two units of $Kf(ib),Kk(ib)$, respectively, including exact values at zero. Use $B=10^{48}$ and the cosine and sine series through degree 32 at $b$. Each Taylor error is at most $b^{33}/33!<1/B$. Truncation to multiples of $1/B$ produces complex rotation error below $3/B$. From the exact initial value one, successive multiplications by this rounded rotation with both components floored at scale $B$ incur at most $8/B$ additional error per step. Indeed the current modulus stays below two by induction, using $8N<B$. The checker verifies

```math
\frac{8N}{125B}\sum_j |c_j|H^j<1/K
```

and the same for $d_j$. This bounds error amplification even at the first positive endpoint before the final flooring. Hence the checker obtains

```math
\int_0^T|k'|\le V=\frac{\sum_{i=0}^{N-1}|C_{i+1}-C_i|+4N}{K}+bV_2<11/10.
```

**Cell means.** Put $\kappa_i=(F_i-F_{i+1})/K$. On a cell $I$ the error in using the mean $m_I$ times the exact kernel integral has norm at most

```math
\frac{D}{2b}\int_I\int_I |s-t|\,|k(s)-k(t)|\,ds\,dt
\le\frac{Db^2}{8}\int_I|k'|.
```

The first bound follows by symmetrizing the covariance. For the second, insert the integral of $|k'|$ between $s,t$ and exchange integrals. At position $u$ measured from the left endpoint the factor is $Du(b-u)/2$. Replacing kernel integrals by $\kappa_i$ adds at most $4N/K$ overall.

Thus if (1) fails,

```math
\left\Vert\sum_i\kappa_i m_i\right\Vert\le 10^{-5}+\mathcal E
<\epsilon,\qquad
\mathcal E=B_T+Db^2V/8+4N/K,\qquad
\epsilon=115/100000. \tag{7}
```

The integer result is $\lfloor10^9\mathcal E\rfloor=1136455$.

## 4. Two tridiagonal tests and the contradiction

Use the lists `P` and `Q` at the end of [verify.py](verify.py), divided by $S=10^{11}$, as $p_i$ and $q_i$, respectively. These integers are part of the proof. Only the $q_i$ are required to be positive. Define the real symmetric tridiagonal $L$ by

```math
z^TLz=\sum_{i=0}^{N-2}q_i(z_{i+1}-z_i)^2+\sum_{i=0}^{N-1}p_i z_i^2.
```

The checker certifies, for $R=392$,

```math
\begin{aligned}
L+\operatorname{diag}(A_i)&\succ0,\\
L+R\kappa\kappa^T&\succ0,\\
\Delta&=-\sum_i p_i-R\epsilon^2-
D^2b^2\left(L_q-\frac1{12}\sum_i\min(p_i,0)\right)>8/10^6. \tag{8}
\end{aligned}
```

Apply the first form to the mean-zero components $h_i$ and the second to the constant components $m_i$. This works coordinatewise on the real spans of the finitely many vectors. By orthogonality their sum is

```math
\sum_i q_i\Vert v_{i+1}-v_i\Vert^2+
\sum_i A_i\Vert h_i\Vert^2+
\sum_i p_i\Vert v_i\Vert^2+
R\left\Vert\sum_i\kappa_i m_i\right\Vert^2\ge0,
```

where the edge sum ends at $N-2$. But (4), (3) and (7) bound it above by $-\Delta<0$. For negative $p_i$ the lower norm bound in (3) is used. This contradiction proves the vector lemma.

## 5. Replaying the signs in (8)

Here are details of the linear-time check. The lists were found by numerical semidefinite optimization of a discretized energy problem and adjusted before integer rounding. The search, its convergence and its objective values play no role in the certificate.

For the first form, use the tridiagonal elimination pivots of $S(L+\operatorname{diag}(A_i))$. Set $e_i=S q_i$ for edges, with missing edges assigned zero. With $d_i^*=S p_i+e_{i-1}+e_i$ the recurrence is

```math
a_i=d_i^*+S A_i-e_{i-1}^2/a_{i-1},
```

omitting the last term initially. The checker rounds $S A_i$ down and the subtracted quotient up on a grid of spacing $1/U$, $U=10^{70}$. Each resulting pivot lower bound is positive, which inductively justifies the direction of rounding. The endpoint values used in $A_i$ repeat the nearest actual edge, as specified in Section 2.

For $SL$ alone use pivots $b_i^*$ and transformed right hand side $z_i$ given by

```math
b_i^*=d_i^*-e_{i-1}^2/b_{i-1}^*,\qquad
z_i=K\kappa_i+e_{i-1}z_{i-1}/b_{i-1}^*,
```

again dropping the previous terms initially. These are simultaneous symmetric elimination and forward substitution. The code encloses both recurrences on the same grid, taking the extrema over interval endpoints for division and checking every denominator interval avoids zero. For squares it includes zero when the interval crosses zero. The only negative pivot is at zero-based index 117. The checker also eliminates in reverse order, reversing the angular diagonal with the other entries. It finds one negative radial pivot at zero-based step 43137 and all angular pivots positive again. The upper endpoint for

```math
1/R+\kappa^TL^{-1}\kappa
=1/R+\frac{S}{K^2}\sum_i z_i^2/b_i^*
```

has floor $-79522$ after multiplication by $10^9$. To see why this suffices, eliminate first $L$, then alternatively the last entry, in

```math
\begin{pmatrix}L&\kappa\\\kappa^T&-1/R\end{pmatrix}.
```

The first Schur complement is strictly positive, so the block matrix has one negative eigenvalue and no zero eigenvalue by congruence. Eliminating $-1/R$ leaves $L+R\kappa\kappa^T$ positive definite. Finally the checker finds $\lfloor10^9\Delta\rfloor=8997$ by rational arithmetic. This finishes the certificate for Theorem 4.

## 6. The parity lattice upper bounds

Return to the hypotheses of Theorem 3. If $x$ is a common unit vector, consider the spherical path

```math
s\longmapsto e^{isH_B(e)} e^{-isH_A(e)}x,\qquad
0\le s\le \pi\sqrt2,\qquad e=(1,\pm1)/\sqrt2 .
```

At the last point the second exponential fixes $x$ and the first negates it, by parity. The path length on the real unit sphere is at least $\pi$. Its speed is at most $\Vert H_E(e)\Vert\le w(E)$ by the Hermitian variational principle. This proves $1\le\sqrt2\,w(E)$.

If $J(E)=1/\sqrt2$, both paths must have speed $1/\sqrt2$ everywhere by continuity. At zero the sum of their squared speeds is $\Vert Xx\Vert^2+\Vert Yx\Vert^2\le J(E)^2=1/2$, contradicting a sum of one. This proves strictness for $J$ and the operator norm.

For equality in numerical radius let $Z=\operatorname{diag}(1,-1)$, $X_0$ the two-coordinate swap, and $c=(1+i)/2$. Use

```math
A=cI+cZ,\qquad B=cI+\overline c X_0.
```

The spectra are $\{0,1+i\}$ and $\{1,i\}$, so all four distances are one. Since $Z,X_0$ anticommute and square to the identity, $H_E(e)^2=I/2$ for every real unit $e$. Hence $w(E)=1/\sqrt2$. This is the unit-square version of the supplied order-two example.

For the compressed bound, let $D_0,D_1$ be diagonal lists of even and odd sites and let $V$ be any compatible rectangular matrix. Define

```math
C=D_0 V-V D_1,\qquad C'=D_0^* V-V D_1^*,\qquad
M=\max(\Vert C\Vert,\Vert C'\Vert).
```

With $e=(1,1)/\sqrt2$ the curve $e^{isH_{D_0}(e)} V e^{-isH_{D_1}(e)}$ goes from $V$ to $-V$ over the same interval. Its derivative has norm at most $M$, since the middle difference is $(e^{-i\pi/4}C+e^{i\pi/4}C')/2$. Integrating gives

```math
2\Vert V\Vert\le\pi\sqrt2\,M. \tag{9}
```

In fact equality for nonzero $V$ is impossible in finite dimensions. Take the real matrix element between top left and right singular vectors with initial value $\Vert V\Vert$. Equality would force a constant derivative $-M$ throughout the interval, hence everywhere by real analyticity, contradicting boundedness.

For selected eigenvector isometries $F_0,F_1$ put $V=F_0^*F_1$. Then $\Vert V\Vert=\Vert PQ\Vert$, $C=F_0^* E F_1$ and $C'=F_0^* E^*F_1$. Their norms are exactly $\Vert PEQ\Vert,\Vert QEP\Vert$. This identifies the two formulations.

## 7. A common finite section for both sharpness constructions

On the circle of period $2\pi$ put $\tau(t)=\pi/2-|t|$ for $|t|\le\pi$. Its constant coefficient vanishes, and direct integration gives coefficient $2/(\pi k^2)$ at every odd integer $k$ and zero at every nonzero even integer. On the two-dimensional torus with normalized measure put

```math
g(s,t)=\tau(s)+\tau(t).
```

Use the orthonormal exponentials $e^{i(js+lt)}$, $0\le j,l<n$, $n\ge2$. Let $G_n$ be the compression of multiplication by $g$ to their span. Its entries are $2/(\pi k^2)$ for shifts by odd $k$ on one coordinate axis and zero otherwise. In particular it is Hermitian and maps each parity into the opposite one. Let $Z_n$ be diagonal with labels $j+il$ and put $\gamma_n=\Vert G_n\Vert$.

We have

```math
\Vert[Z_n,G_n]\Vert,\ \Vert[Z_n^*,G_n]\Vert\le\sqrt2,\qquad
\frac8\pi\sum_{\substack{1\le k<n\\k\ {\rm odd}}}
\frac{1-k/n}{k^2}\le\gamma_n\le\pi. \tag{10}
```

Indeed $Z_n$ represents $-i\partial_s+\partial_t$ on the chosen modes. The commutator is the compression of multiplication by $-i\tau'(s)+\tau'(t)$, as follows entrywise by integration by parts for periodic Lipschitz functions. Its modulus is $\sqrt2$ almost everywhere. The adjoint difference has the same norm. The upper bound on $\gamma_n$ follows from $|g|\le\pi$. The lower bound tests the vector with all $n^2$ entries $1/n$, counting $4n(n-k)$ ordered shifts at positive odd distance $k$. The sum converges to $\pi$ after the factor $8/\pi$ by absolute convergence and the Fourier series of $\tau$ at zero. Thus $\gamma_n\to\pi$.

Order even sites before odd sites and write

```math
G_n=\begin{pmatrix}0&T_n\\T_n^*&0\end{pmatrix}.
```

Choose unit left and right singular vectors $u,v$ with $T_nv=\gamma_n u$ and $T_n^*u=\gamma_n v$, regarding them as vectors in the respective coordinate subspaces.

**Full norm and exact intersection.** Set

```math
U_n=\exp\left(\frac{i\pi}{2\gamma_n}G_n\right),\qquad
A=Z_n,\qquad B=U_n Z_n U_n^* .
```

On the span of $u,v$, $G_n/\gamma_n$ swaps them, so $U_nv=iu$. The even $A$-span and odd $B$-span both contain the line through $u$ for every $n$. Select all those sites, giving minimum gap one. Differentiating $e^{itG_n} Z_n e^{-itG_n}$ and integrating, (10) gives

```math
\frac{1}{\sqrt2}\le \Vert A-B\Vert\le\frac{\pi\sqrt2}{2\gamma_n}\longrightarrow\frac1{\sqrt2}.
```

The lower bounds of Section 6 give the same limit for all three quantities. The spectra coincide here and $d_\infty=0$. No matching lower bound follows.

**Compressed norms.** Take $V=T_n/\gamma_n$ and the even and odd restrictions of $Z_n$ for $D_0,D_1$. We have $\Vert V\Vert=1$ and both differences in (9) have norm at most $\sqrt2/\gamma_n$ by (10). Their quotient $\Vert V\Vert/M$ therefore tends to $\pi/\sqrt2$ by (9).

## 8. A compressed example with a genuine Hall deficit

Let $r,s$ be the two parity counts. Any $r\times s$ contraction $V$ of norm one is the cross Gram matrix of two isometries into dimension $r+s-1$. Indeed

```math
\begin{pmatrix}I_r&V\\V^*&I_s\end{pmatrix}
```

is positive semidefinite by the Schur complement and singular because $V$ has singular value one. Factor the Gram matrix, padding by zero rows if necessary. Its column groups give the desired isometries. Complete each separately to an orthonormal basis and specify the selected eigenvalues as in Section 7. The two selected dimensions sum to one more than the order, forcing a selected cross pair in every permutation.

For exact distance one, reserve one adjacent even and odd pair. Assign the $s-1$ unselected $A$ labels the other odd values and the $r-1$ unselected $B$ labels the other even values. This permits matching all the unreserved labels at distance zero and the reserved pair at distance one. The compressed matrices are unchanged. Hence even with this count and genuine matching distance, a bound using only the two compressed differences in (9) must allow $\pi/\sqrt2>1.882$. Information about the full difference is essential to Theorem 4.

For an explicit finite comparison, at $n=100000$ the terms through $k=1999$ in (10) already give $\gamma_n>3.14$. The resulting full intersection quotient exceeds $1.41$ and the compressed quotient exceeds $2.22$. These are finite formulas with no numerical eigensolver assumption. The checker verifies the partial sum and $2.22144<\pi/\sqrt2<2.22145$ using $3.1415926<\pi<3.1415927$. It obtains the latter enclosure from 12 and 13 terms of the alternating arctangent series in $\pi=16\arctan(1/5)-4\arctan(1/239)$. The tangent doubling and subtraction formulas give tangent one at the indicated quarter angle in the first quadrant.

## 9. Context and limits of the check

[Bhatia, Davis and McIntosh (1983)](https://doi.org/10.1016/0024-3795%2883%2980007-X) established dimension-independent spectral matching via spectral subspaces and Sylvester estimates. [Holbrook (1992)](https://doi.org/10.1016/0024-3795%2892%2990047-E) refuted constant one. The exact example due to G. Krause gives $\sqrt{28/27}$ in order three, as recorded by [Bhatia, Chapter 9, Section 33](https://epubs.siam.org/doi/10.1137/1.9780898719079.ch9) and [Tang, version 2](https://arxiv.org/html/2609.09177v2). These sources establish the attribution. I could not verify a separate 1994 publication of that example.

For $r=\lfloor(n+1)/2\rfloor$ and decreasing singular values of $E$, [Tang, Theorem 1.1](https://arxiv.org/html/2609.09177v2) bounds the squared distance by the sum of the first $r$ squared singular values. The [November 28 SP-07 update](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/eigenvalues-and-inverse-problems/SP-07/README.md) retains the first term and halves the remaining terms, and lists the sharp problem as partially resolved. [Holden's September 14 continuation](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-sp-continuations-2026-09-14/SP-07/report.tex) distinguishes a compressed polygon example and a stationary two-line model from a finite matching lower bound.

The supplied local work separately gives the finite two-line transfer, the order-three classification, the $941/500$ numerical-radius estimate and a $373/200$ obstruction for a scalar Fourier-gap relaxation. None is used as a premise of Theorems 3 or 4. In particular the vector lemma imposes no Fourier gap on $y$ and uses the full norm of a single filtered vector. Replacing it by a scalar overlap would lose the rank argument of Section 1.

The literature search found no earlier proof of the displayed universal bound or both sharp lattice constants. This is a bounded search, with no claim of historical priority. The arithmetic checker verifies the quantitative certificate and auxiliary identities. The analytic proofs above have not been formalized in a proof assistant.
