# Normal spectral matching, a two-term 32/17 bound, and a sharp 373/200 scalar relaxation barrier

For equal-size complex normal matrices let $d_\infty$ be the minimum over bijections between the eigenvalue lists, with multiplicities, of the largest paired distance. Write $w(E)=\max_{\Vert x\Vert=1}|x^*Ex|$ and use the operator norm throughout.

**Theorem 1.** In every finite dimension, if $d_\infty(A,B)>0$, then

```math
\boxed{d_\infty(A,B)<\frac{32}{17}\,w(A-B)
\le \frac{32}{17}\Vert A-B\Vert.}
```

The same strict estimate holds for the distance between two nonempty selected sets of spectral labels whose orthonormal eigenbasis spans intersect nontrivially, when the distance is positive.

**Theorem 2.** Retain just the real scalar overlap, its angular speed bound, its initial value one and its planar Fourier gap. The optimal constant $C_{\rm sc}$ of this relaxation satisfies

```math
\boxed{\frac{373}{200}\le C_{\rm sc}<\frac{32}{17}.}
```

The bracket has width $59/3400$. Section 5 gives an exact dual characterization and a procedure converging from both sides. A single signed radial test suffices at every strictly feasible exclusion threshold. The optimal constant is unchanged if one requires finite plane-wave sums and uses the full nonradial speed constraint. In particular even that version cannot reach $\pi/2$. This obstruction concerns a relaxation, not the sharp matching constant.

The exact all-dimension matching problem remains open. No lower bound on $C_{\rm normal}$ is inferred from Theorem 2. Together with the companion [1.882 elementary half-integer upper bound](../normal-spectral-matching-tight-sandwich/README.md), Theorem 2 narrows the entire nonradial planar and finite-sum scalar relaxation constant to $373/200 = 1.865 \le C_{\rm sc} \le 941/500 = 1.882$.

## 1. Hall's theorem and the scalar problem

Normalize the positive distance to one. In the bipartite graph joining labels at distance strictly below one there is no perfect matching. By Hall's theorem there are selected subsets of combined size greater than the order, with all cross distances at least one. Their spans in orthonormal eigenbases share a unit vector $x$. This is the only use of the dimension inequality in Theorem 1.

Identify complex numbers with points of the real plane. Put $H_A(u)=u_1\operatorname{Re}A+u_2\operatorname{Im}A$, using the two Hermitian parts, and similarly for $B$. Consider

```math
F(u)=\operatorname{Re}\langle x,e^{iH_B(u)}e^{-iH_A(u)}x\rangle.
```

It is real, lies in $[-1,1]$ and has $F(0)=1$. On any line of unit direction $e$ the vector in the second slot has speed at most $\Vert H_B(e)-H_A(e)\Vert\le w(A-B)$, by differentiation and commutation of each normal matrix's two parts. Spherical distance to $x$ on the real unit sphere is $\arccos F$. Thus this function is $w(A-B)$-Lipschitz. Expansion in the two eigenbases gives a finite trigonometric sum with frequencies among the signed cross differences of the selected labels. All frequencies have length at least one.

More generally say a bounded continuous real $F$ has **gap one** if its distributional Fourier transform vanishes on the open unit disk, with phases $e^{iu\cdot z}$. Equivalently it integrates to zero against the Fourier transforms of all smooth tests compactly supported there. Define $d_*$ as the infimum of $\operatorname{Lip}(\arccos F)$ over such $F$ with range in $[-1,1]$ and $F(0)=1$, and $C_{\rm sc}=1/d_*$. This class is nonempty by $F(u)=\cos u_1$.

For a Lipschitz scalar field the speed condition at level $d>0$ is equivalent to

```math
F^2+|\nabla F|^2/d^2\le1\quad\text{almost everywhere}. \tag{1}
```

The forward implication follows by the chain rule on the angle. For the reverse, apply the chain rule to $\arccos((1-\epsilon)F)$, whose weak gradient is bounded by $d$, and pass to the uniform limit. The Euclidean Lipschitz bound follows, for example, by mollification. The constraint is convex by the unit ball in (1). Rotation averaging preserves it and the gap. Thus the same infimum results from radial $F(u)=h(|u|)$. For the matrix problem the average is a signed sum of $J_0(t|a_i-b_j|)$ by the angular integral defining $J_0$. Neither positivity of the coefficients nor positivity of any Fourier kernel is assumed.

The infimum is attained in the bounded continuous class. Use compactness on bounded sets, a diagonal subsequence, and dominated convergence against Schwartz tests. Sections 2 and 3 exclude speed $17/32$, so attainment gives $d_*>17/32$ and Theorem 1.

## 2. A two-term test with elementary Fourier transform

On $[-1,1]$ let

```math
P(z)=\frac3{16}\left[\frac{179}{200}(1-z^2)^2+
\frac7{80}(1-z^2)^3\right],\qquad
k(t)=t\int_{-1}^1P(z)\cos(tz)\,dz.
```

The first-coordinate marginal of $(1-|u|^2)_+^{m-1/2}$ is a positive constant times $(1-z^2)_+^m$, by scaling the other coordinate. Hence $k(t)/t$ is the planar Fourier transform at radius $t$ of a continuous radial function supported on the closed unit disk, vanishing on its boundary. Integration by parts gives

```math
k(t)=\sum_{j=2}^{6} c_j t^{-j}
\begin{cases}\sin t&j\text{ even},\\\cos t&j\text{ odd},\end{cases}
\quad c_j=2(-1)^{\lfloor j/2\rfloor}P^{(j)}(1),\quad c_2=-537/200. \tag{2}
```

The missing two endpoint coefficients vanish. Thus $k$ is integrable. For every radial field with gap one,

```math
\int_0^\infty k(t)h(t)\,dt=0. \tag{3}
```

Indeed shrink the physical support slightly and mollify inside the disk. In Fourier space the dilation converges in planar $L^1$ by continuity of dilation there, and mollification converges by dominated convergence. This justifies (3) even for a distributional gap.

Here are all bounds used for the test. Write $M=\int_{-1}^1P\le1/5$. For $l=1,2$ differentiation under the integral gives $|k^{(l)}(t)|\le(t+l)M$. On $t\ge5$ differentiate (2) instead. Hence

```math
\int_0^\infty |k^{(l)}|\le V_l=
(25/2+5l)M+
\sum_{j=2}^6\sum_{a=0}^l
\frac{|c_j|\binom la(j+a-1)!}{(j-1)!(j+a-1)5^{j+a-1}} .
```

The checker obtains $V_1<6,V_2<8$. For $|h|\le1$ with $|h'|\le d$, integrate the leading sine in (2) by parts. The boundary and the derivative of $t^{-2}$ each cost $T^{-2}$. The absolute tail of the **integral** is at most

```math
B_{\rm tail}=|c_2|(d/T+2/T^2)+\sum_{j=3}^6\frac{|c_j|}{(j-1)T^{j-1}}. \tag{4}
```

## 3. A second-order certificate for all angle paths

Set $d=17/32$, $H=40$, $b=1/H$, $T=1600$, $N=TH$, $\eta=db$. Assume $\theta=\arccos h$ is $d$-Lipschitz with $\theta(0)=0$. Write $m_i=(i+1/2)b$ and $a_i$ for the **mean angle** on the cell $[ib,(i+1)b]$. Then $a_0\le\eta/2$ and $|a_{i+1}-a_i|\le\eta$.

First replace $k$ on each cell by $k(m_i)$. For the constant $h(m_i)$ part the midpoint error is bounded by $b^2/8$ times the cell integral of $|k''|$, by the integral Taylor remainder on the two half cells and cancellation of the linear term. For the other part integrate $d|t-m_i|\,|k(t)-k(m_i)|$ on each half, bounding the difference by the integral of $|k'|$ on that half. This costs at most $db^2/8$ times the cell integral of $|k'|$.

The variance of $\theta$ on a cell is at most $\eta^2/12$, by the formula with half the mean squared difference of two independent copies. Taylor expansion at $a_i$ bounds the error between the mean cosine and $\cos a_i$ by $\eta^2/24$. Next use **one shared** uniform $U$ on $[0,1)$ for every cell and put

```math
j_i=\lfloor a_i/\eta+U\rfloor.
```

These states have adjacent differences at most one, lie between zero and $J=\lceil(22/7)/\eta\rceil$, and $j_0$ is zero or one with probability of one at most $1/2$. The angle $\eta j_i$ has mean $a_i$ and variance at most $\eta^2/4$, so the second cosine error is at most $\eta^2/8$. No sampling is required. This argument bounds the signed loss for every path with second-order mesh error.

Take $Q=10^{14}$. The checker computes integers $w_i,C_j$ approximating $Qk(m_i),Q\cos(j\eta)$ within two units. In detail the degree-32 cosine and degree-31 sine polynomials at $1/(2H)$ and $1/H$ have errors below $1/R$ for $R=10^{40}$ by Taylor through degree 32. Flooring at scale $R$ gives complex errors below $3/R$. Advancing by this rounded rotation and flooring both coordinates costs at most $8/R$ per step, since each current vector has norm below two by induction. Multiplication by $\sum |c_j|(2H)^j$ bounds amplification in (2), even at the first midpoint, and the checker verifies the propagated error below $1/Q$ before final flooring. For the angle bank use $J\eta<16/5$ and Taylor through degree 33, with remainder at most $(16/5)^{34}/34!<1/Q$.

Define $V_N(j)=0$ and compute backwards

```math
V_i(j)=w_i C_j+\min_{0\le l\le J,\ |l-j|\le1}V_{i+1}(l).
```

This is the exact minimum suffix cost conditional on the current state by induction. The expectation of the rounded cost divided by $HQ^2$ is at least

```math
L=\frac{\min(2V_0(0),V_0(0)+V_0(1))}{2HQ^2}.
```

With $M_b=\sum |w_i|/(HQ)+2T/Q<3/2$, the result is

```math
\begin{aligned}
\int_0^\infty k h&\ge L-E-B_{\rm tail}>1/2500,\\
E&=\frac{V_2+dV_1}{8H^2}
+\left(\frac{\eta^2}{24}+\frac{\eta^2}{8}\right)M_b
+4T/Q+2M_b/Q .
\end{aligned} \tag{5}
```

Here $M_b$ bounds the absolute midpoint mass. The last two terms cover replacing the two factors by their integer banks, since $|C_j/Q|<2$. The 64,000 cells and 238 states give $\lfloor 10^9(L,E,B_{\rm tail},L-E-B_{\rm tail})\rfloor=(2005946,644205,894867,466874)$ componentwise. The positive sign contradicts (3).

## 4. A certified high-pass obstruction

Let $r_j$ be the 141 integers in increasing order from `frequencies()` in [verify.py](verify.py). Let $w_j$ be the corresponding entries of `WEIGHTS` divided by $10^9$. This finite list is part of the certificate. Set

```math
\rho_j=r_j/80,\quad h(t)=\sum_j w_j J_0(\rho_j t),\qquad d=200/373.
```

The radii are in $[1,8)$, the weights sum to one and $\sum|w_j|<17$. Thus $h(0)=1$ and the radial lift has gap one, since $J_0$ is the circle average of a plane wave. We verify $h^2+(h'/d)^2\le1$ everywhere. This proves the claimed lower bound on $C_{\rm sc}$ without making any matrix realization assumption.

### The compact interval

Write $J_0(x)=\sum_{k\ge0}(-1)^k(x/2)^{2k}/(k!)^2$ and $J_1=-J_0'$. Their power series give $J_1'=J_0-J_1/x$. For each label, on $t=(i+s)/2$, $0\le s\le1$, $0\le i<1800$, the target pair $u=J_0(\rho_j t),v=J_1(\rho_j t)$ obeys

```math
u'=-a v,\qquad v'=a u-v/(i+s),\qquad a=r_j/160,
```

where prime now means $s$ derivative. Approximate both by degree $D=36$ polynomials, with coefficients rounded down to multiples of $1/B$, $B=10^{40}$. Start at $(1,0)$ and carry each polynomial endpoint to the next cell. For the coefficients of degree $n=1,\ldots,D$ use the following expressions before rounding, with $u_{-1}=0$ and all earlier coefficients already rounded,

```math
u_n=-a v_{n-1}/n,\qquad
v_n=\begin{cases}
[a(i u_{n-1}+u_{n-2})-n v_{n-1}]/(i n),&i>0,\\
a u_{n-1}/(n+1),&i=0.
\end{cases}
```

This is a residual certificate. For the first equation the residual coefficients below degree $D$ cost at most $\sum n/B$. For the second, multiply by $i+s$ when $i>0$ and divide the final bound by $i$. The degrees below $D$ again cost at most $\sum n/B$. At $i=0$ work directly with the divided equation and use $\sum(n+1)/B$. Thus $3(D+1)^2/B$ suffices for all rounding terms. The remaining terms cost at most

```math
4(|v_D|+|u_D|)+
\mathbf1_{i>0}\left[4(|u_{D-1}|+|u_D|)+(D+1)|v_D|\right],
```

by collecting degrees $D,D+1$ and using $a<4$. The checker certifies the total below $\epsilon=10^{-12}$ for each label and cell.

The homogeneous system is dissipative, since the derivative of the squared norm is $-2v^2/(i+s)$. The error norm therefore increases by at most the integral of the residual norm. This follows by differentiating the norm or its regularization, and taking a limit from positive $s$ at the singular origin. After all steps the per-label error is at most $1800\epsilon$. The weighted pair approximating $(h,-h'/d)$ therefore has norm error below $10^{-6}$ by $17\cdot8\cdot1800\epsilon/d<10^{-6}$.

At the first cell the pointwise error is at most $s\epsilon$ per label. The first equation's residual also vanishes at zero and is bounded by $s\epsilon$ by the same coefficient estimate. Integrating that equation gives first-component error at most $3s^2\epsilon$. Thus for the combined pair the errors are at most $10^{-9}s^2,10^{-9}s$. The computed second polynomial has zero constant and absolute coefficient sum below 100, hence magnitude at most $100s$.

For the two computed polynomials $H,G$ approximating $h,-h'/d$, the checker proves

```math
1-H^2-G^2>10^{-5}
\begin{cases}s^2&i=0,\\1&i>0\end{cases}
```

away from $s=0$ in the first cell, where equality holds. It uses exact integer squaring, cancels $s^2$ on the first cell and certifies strict positivity after subtracting the margin. A polynomial is positive if its constant plus all negative nonconstant coefficients is positive. Otherwise bisect by the two substitutions $s/2,(s+1)/2$ and clear common positive denominators. All 1,800 intervals pass in 3,442 subintervals. The error in squared norm is at most $2\cdot10^{-6}+10^{-12}$ on ordinary cells and $(202\cdot10^{-9}+2\cdot10^{-18})s^2$ on the first. This establishes (1) through $t=900$.

### The infinite interval

For $y=\sqrt{x}J_0(x)$ one has $y''+(1+1/(4x^2))y=0$. Consequently $y'^2+(1+1/(4x^2))y^2$ is nonincreasing. At two it is below $7/10$ by ten terms of each alternating series and the next-term bounds. Since $\sqrt x J_1=y/(2x)-y'$, for $x\ge2$,

```math
\sqrt{x}\,\Vert (J_0(x),J_1(x))\Vert\le (1+1/(2x))\sqrt{7/10}.
```

The checker rounds each square root upwards by integer square root on a $10^{-8}$ grid, giving $\sum |w_j|\sqrt{\rho_j}<19$. As $\rho_j/d>1$, for $t\ge900$ the squared norm in (1) is at most $(7/10)(1+1/1800)^2 19^2/(900d^2)<1$.

## 5. The sharp scalar threshold and completeness of signed tests

There are three equivalent ways to specify $d_*$. The first is the minimum over continuous gap fields in Section 1. The second is

```math
d_* = \sup\left\{d>0:\ \exists K\in C_c^\infty(\{|z|<1\}),\ K\text{ real radial},\quad
\min_{\theta}\int_0^\infty t\widehat K(t)\cos\theta(t)\,dt>0\right\}. \tag{6}
```

Here $\widehat K$ uses the negative exponential convention without prefactor, and $\theta$ ranges over $[0,\pi]$-valued $d$-Lipschitz paths starting at zero. The third is the infimum of angular speed over **finite real trigonometric sums on the plane** with frequencies of length at least one, range in $[-1,1]$ and value one at zero. It also equals the infimum over finite signed radial $J_0$ sums, by rotation averaging and inclusion in the continuous class.

**Proof of (6).** The radial fields obeying all the scalar conditions except the gap form a compact convex set in the topology of local uniform convergence, by (1) and equicontinuity. Testing against each $\widehat K$ is continuous there by dominated convergence. For radial fields the radial tests suffice by averaging, including taking real parts. If $d<d_*$ the gap conditions have empty intersection in this compact set. Finitely many already have empty intersection. The joint image under those linear tests is compact convex and misses zero. Strict separation from zero gives a single real linear combination of the tests with positive minimum. If $d\ge d_*$ the minimizing field defeats every test. This proves (6).

**Passage to a torus.** Begin with an even radial minimizing field $F$. For large $L$ put

```math
p(x)=\prod_{j=1}^2\operatorname{sinc}(\pi x_j/L),\qquad
H(x)=\sum_{n\in\mathbb Z^2} p(x+Ln)^2 F(x+Ln),
\qquad \operatorname{sinc}(t)=\sin(t)/t .
```

The continuous extension at zero is used. Write $p_n=p(x+Ln)$ and likewise $F_n$. The $p_n$ are Fourier coefficients on $[-1/2,1/2]^2$ of the unit-modulus plane wave with frequency $2\pi x/L$, up to index reflection. Parseval gives $\sum p_n^2=1$ and $\sum (\partial_e p_n)^2=\pi^2/(3L^2)$ for every unit direction $e$ by integration of the squared linear coordinate. Thus $H$ is even periodic, has range in $[-1,1]$ and $H(0)=1$. Series for the weighted mean and its weak derivatives converge locally by the sinc decay and Cauchy-Schwarz, or by the uniform smallness on compact sets of the $\ell^2$ tails of $p_n$ and their derivatives via Parseval and continuity.

Write $V=\sum p_n^2(F_n-H)^2$. Differentiation, subtraction of $H\sum 2p_n\partial_e p_n=0$, and Cauchy-Schwarz give

```math
|\partial_e H|\le d_*\sqrt{1-H^2-V}+\frac{2\pi}{\sqrt3 L}\sqrt V
\le\sqrt{d_*^2+4\pi^2/(3L^2)}\sqrt{1-H^2}.
```

The Fourier coefficients of $H$ are the samples of the Fourier transform of $p^2 F$ at $2\pi n/L$ divided by $L^2$, by unfolding. Since $p^2$ has Fourier support in $[-2\pi/L,2\pi/L]^2$, the samples vanish for frequency length below $g_L=1-2\pi\sqrt2/L$. To see this directly, multiply the modulated $p^2$ by a Schwartz factor $\psi(x/R)$ with $\psi(0)=1$ and compact Fourier support. For large $R$ this is a valid gap test at any strictly interior sample. Pass to the limit by integrability of $p^2$.

**Finite sums on the torus.** Fix $L$ with $g_L>0$, and allow an arbitrarily small increase in the last speed bound. Only finitely many Fourier coefficients are forbidden. Here are details ensuring that approximation preserves both the maximum and the angle near it.

1. Clip the angle $\Theta=\arccos H$ by replacing it with $\max(0,\Theta-\epsilon)$, then smooth by a nonnegative even periodic mollifier of sufficiently small support. The result is zero near the origin and retains the speed bound. Its cosine converges uniformly to $H$ as $\epsilon$ and the support radius tend to zero.
2. On some nonempty even open set $|H|<1-\delta$ for a fixed $\delta>0$, since $H$ is continuous, has mean zero and equals one at the origin. Restore the forbidden coefficients using only smooth even corrections supported there. In fact for the real cosine basis of forbidden modes, including the constant and one mode per opposite pair, its Gram matrix with an even nonnegative smooth weight supported there and positive on a smaller open set is invertible. A trigonometric polynomial vanishing on an open set vanishes identically. Weighted basis functions thus correct all the errors with size tending to zero in $C^1$. The angle derivative on that set changes by arbitrarily little since the values stay away from both endpoints. Outside it the field is unchanged.
3. Mix the resulting smooth field with a small positive proportion of the average of $\cos(mz_j),\cos((m+1)z_j)$ for $j=1,2$, where $z=2\pi x/L$ and $m$ is large enough that these modes are allowed. This average equals one only at zero on the torus, never equals minus one, and has negative definite Hessian at zero. Its angular speed is finite by convexity of (1). For a mixture with weights $1-\lambda,\lambda$ and speed bounds $a,b$, the squared speed is at most $(1-\lambda)a^2+\lambda b^2$ by Cauchy-Schwarz applied to the two gradient bounds. The cost can therefore be arbitrarily small.
4. Take even Fourier truncations converging in $C^2$ and normalize at zero. With any strictly larger speed $D$, the smooth mixture $f$ has $1-f^2-|\nabla f|^2/D^2$ bounded below by a positive constant times $1-f^2$, hence by a positive constant times squared distance to zero. The same strict inequality away from zero persists for large truncations. Indeed the value error is $o(1)|x|^2$ near zero and gradient error $o(1)|x|$ by evenness and normalization. This proves admissibility by (1).

Rescale the argument by $1/g_L$ to get gap one and let $L$ grow. This proves the third characterization, including the full two-dimensional angular constraint.

**Effective meaning.** The characterizations determine the threshold to arbitrary accuracy in principle. For the upper approximations to $d_*$ in the last construction, increase the frequency scale slightly so every frequency strictly clears the gap. Approximate the common scale and cosine coefficients by rationals preserving the sum one. On the fixed angle torus the same strict quadratic margin persists. Enumerate these rational polynomials and rational speed bounds. A positive definite Hessian of the deficit at zero certifies a neighborhood by Taylor bounds, and strict positivity on its compact complement can be certified by refining rational interval boxes. This succeeds for the strict approximants constructed above.

For lower approximations in (6) one can enumerate physical tests $(1-|z|^2)_+^5 q(|z|^2)$ with rational polynomials $q$. They vanish to sufficient order at the boundary for the same dilation argument as (3). They approximate every smooth compact radial test in $C^4$ by dividing out the weight and approximating the resulting smooth function of $|z|^2$ and its first four derivatives. Smoothness at zero follows by even Taylor expansion. Polynomial approximation of the fourth derivative and four integrations suffice. The Fourier transforms converge in planar $L^1$ by the uniform bound on the disk of frequencies of radius one and the $|u|^{-4}$ estimate from two Laplacians outside it. Thus strict positive minima persist. The same estimates give effective tail bounds by integrating absolute polynomial coefficients. On compact intervals Taylor series of $J_0$ with factorial remainder from the cosine integral and the procedure of Section 3 give convergent rational certificates. For clarity, in the converse direction for convergence of the grid minima, even a grid path starting at state one can be linearly interpolated from the first midpoint, extended constantly to zero and beyond the last point, shifted down by its initial angle and clipped to $[0,\pi]$. This changes midpoint angles by at most $2\eta$ and yields an admissible path. Hence any strict positive minimum is eventually detected. Dovetailing the two searches encloses $d_*$ in arbitrarily short rational intervals. No claim of an elementary closed form is needed.
