# The leading constant in the continuous Kreiss theorem

Let $R(z)=(zI-A)^{-1}$, $K_A=\sup_{x>0,y\in\mathbb R}x\Vert R(x+iy)\Vert$
and $M_A=\sup_{t\ge0}\Vert e^{tA}\Vert$. Use induced norms on complex
$n$-space ($n\ge1$) and require $K_A<\infty$, including invertibility throughout the
open right half-plane. Then $K_A\ge1$ by taking $x\to\infty$.
Write $C_+(n)$ for the supremum of $M_A/K_A$ over matrices and norms,
and $C_{+,2}(n)$ for the Euclidean version.

## Results

1. **Sharp leading coefficient, even for any prescribed sequence of norms.**
   For either constant, and even for the supremum in any one norm in
   each dimension,

```math
   en-O(\sqrt{n\log n})\ \le\ C(n)\ \le\ en.
```

   Thus the limit of $C(n)/n$ is $e$. The lower examples can be diagonalizable
   with simple eigenvalues on a single vertical line strictly in the left
   half-plane. The norms of their resolvents can be large.
2. **Arbitrary norms at a fixed cap.** For $K\ge1$ put
   $F_n(K)=\sup_{K_A\le K} M_A/(nK)$ over all norms.
   Then $F_n(K)\to e$ for every $K\ge4/e$, including equality. For $1\le K<4/e$,

```math
   F_n(K)\le e\left[1-\tfrac18(1/e-K/4)^2\right].
```

   The same dichotomy holds with $K_A$ in the denominator. Every fixed
   $K>1$ permits growth linear in $n$ in suitable norms.
3. **Euclidean norm at a fixed cap.** If $K_A\le K$, put
   $B=4098$, $q=\sqrt{1-1/(16K^2)}$, $\eta=\log(1/q)/\log(B/q)>0$. Then

```math
   M_A\le eK(q^{-1}+4K/\pi)n^{1-\eta}.
```

   In particular a sequence realizing the leading constant in Euclidean
   norm must have $K_A/\sqrt{\log n}\to\infty$. Section 6 gives a discrete-time corollary.

The argument determines a leading term, not the finite-dimensional optima.
The main idea is to approximate a delayed impulse by a periodic trigonometric
polynomial. The first peak lies just before the end of one period. The previous
peak lies outside the time domain. Damping suppresses later peaks. A long
flat part of the Fourier coefficients keeps almost the entire dimension,
while short convolutions control the error uniformly in the spectral parameter.

## 1. Inversion, the upper bound and a necessary cap

It suffices to treat time one by replacing $A$ by $tA$ for $t>0$,
which preserves $K_A$. Time zero is immediate. Choose a unit vector $v$
and a norm-one linear functional $\phi$ with $\phi(e^A v)=\Vert e^A\Vert$.
For any $K\ge K_A$ put $f(z)=\phi(R(z)v)/K$, $g(y)=f(1+iy)$ and
$D(y)=-f'(1+iy)$. Then $|g|\le1$ and

```math
\frac{\|e^A\|}{eK}=\frac1{2\pi}\int_{\mathbb R} e^{iy}D(y)\,dy. \tag{1}
```

Indeed $-R'(z)=R(z)^2$. Close the vertical integral of $e^z R(z)^2$
to the left by a semicircle centered at 1. The arc tends to zero by
$R(z)^2=O(|z|^{-2})$. The sum of residues is the coefficient of $z^{-1}$
on a circle of radius exceeding $\Vert A\Vert$, namely
$\sum_{k\ge0}(k+1)A^k/(k+1)!=e^A$. This also proves absolute convergence.

Write the eigenvalues with multiplicity as $-a_j+i b_j$, $a_j\ge0$, and put

```math
b(y)=\sum_j\frac{2(1+a_j)}{(1+a_j)^2+(y-b_j)^2},\qquad
d\mu=\frac{b(y)}{2\pi n}\,dy.
```

This is a probability measure. We first prove the ellipse bound

```math
|D|+|D-bg|\le b. \tag{2}
```

Indeed, for $|w|>1$, $w+f$ has numerator of degree $n$ over the
characteristic polynomial, with all numerator roots strictly to the left
of the line $\Re z=1$ since $|f(z)|\le1$ on and to its right.
Logarithmic differentiation on the line gives
$\Re(-D/(w+g))>-b/2$. Equivalently $|D|<|bw+bg-D|$.
Taking the infimum over $|w|>1$ gives (2) by distance to the exterior
of a disk. Equations (1) and (2) imply $M_A\le enK$.

Let $d=D/b$, $u=e^{-iy}$ and $\Delta=1-\Vert e^A\Vert /(enK)$.
Since $|g-d|\le1-|d|$, we have
$1-\Re(\bar u g)\le2(1-\Re(\bar u d))$. Thus

```math
\int |g-u|^2\,d\mu\le4\Delta. \tag{3}
```

For $P_s(y)=s/[\pi(s^2+y^2)]$ we have
$P_s*g=f(1+s+i\,\cdot)$, $P_s*u=e^{-s}u$ and $P_s*P_t=P_{s+t}$.
For the first two identities integrate in the shift variable $r$ with
argument $y-r$ and close above, where the functions are bounded, picking
the sole kernel pole $is$. The third follows by taking real parts with
boundary function $1/(t+iy)$ and dividing by $\pi$.
Differentiation at $s=1$ is justified by an integrable multiple of $P_1$
and $|\partial_sP_s|_{s=1}\le P_1$. Also $P_1*b\le2b$ by the third identity
and $1+a_j\ge1$. Consequently

```math
\begin{aligned}
(1/e-K/4)_+^2
&\le\int |f'(2+iy)+e^{-1}u|^2\,d\mu\\
&\le\int (P_1*|g-u|^2)\,d\mu\le 8\Delta,
\end{aligned}
```

using $|f'(2+iy)|\le\Vert R(2+iy)\Vert^2/K\le K/4$.
This proves the claimed obstruction, also with $K=K_A$.

## 2. A finite polynomial with a delayed peak

Take integers $m\ge4$, $p=4\lceil\log_2 m\rceil$, $H=mp$ and
$L=n-p(m-1)-2(H-1)\ge1$. Write

```math
D_s(u)=\sum_{k=0}^{s-1}e^{2\pi iku},\quad
W(u)=D_L(u)(D_m(u)/m)^p(D_H(u)/H)^2
    =\sum_{k=0}^{n-1}w_k e^{2\pi iku}.
```

Every $0<w_k\le1$ by convolution with probability vectors, and
$\sum w_k=L$. Set $\tau=1-1/m$, $a=\log m$,
$\lambda_k=-a+2\pi ik$, $c_k=e^{a\tau}w_k e^{-2\pi ik\tau}$.
For $A_0=\operatorname{diag}(\lambda_k)$, $v_0=(1,\ldots,1)^T$,
$\ell(v)=\sum c_k v_k$ we have

```math
\ell(e^{tA_0}v_0)=e^{-a(t-\tau)}W(t-\tau),\quad
\ell(v_0)=0,\qquad \ell(e^{\tau A_0}v_0)=L. \tag{4}
```

The zero follows from $D_m(1/m)=0$.

For $T_z=(\Re z)(zI-A_0)^{-1}$ and $j\ge1$ the key uniform estimate is

```math
\left|\ell(T_{z_1}\cdots T_{z_j}v_0)\right|
\le B_j\left(1+\frac{8+j}{m}\right),\qquad
B_j=\frac{j^j e^{-j}}{(j-1)!}. \tag{5}
```

All $\Re z_i>0$ are allowed. First reduce to $z_i=z=x+iy$.
For $\Re d_i>0$,

```math
\prod_i d_i^{-1}=(j-1)!\int_{\Sigma}(\textstyle\sum s_i d_i)^{-j}\,ds
```

where $\Sigma$ is $s_i\ge0$, $\sum s_i=1$ with measure in the first
$j-1$ coordinates (a unit mass for $j=1$). Integrate
$\exp(-\sum t_i d_i)$ on the positive orthant, put $t_i=r s_i$
with Jacobian $r^{j-1}$, and integrate $r$ by parts.
Apply this entrywise to $d_i=z_i-\lambda_k$ and multiply by $\prod x_i$,
$x_i=\Re z_i$. This expresses the product as an average of
$T_{\sum s_i z_i}^j$ with nonnegative weights
$(j-1)!\prod x_i/(\sum s_i x_i)^j$ of integral one by the same identity.

For the repeated factor, (4) and the elementary gamma integral give

```math
\ell(T_z^j v_0)=\int_0^\infty h(t)e^{-a(t-\tau)-iyt}W(t-\tau)\,dt,
\quad h(t)=\frac{x^jt^{j-1}e^{-xt}}{(j-1)!}.
```

Here $\int h=1$, $h(t)\le B_j/t$, $|h'(t)|\le(j+1)B_j/t^2$ for $t>0$.
Indeed maximize $s^j e^{-s}$ at $j$, and note that
$t^2 h'(t)=(j-1)\,t h(t)-j\cdot\frac{(xt)^{j+1}e^{-xt}}{j!}$ is the difference
of two nonnegative terms bounded by $(j-1)B_j$ and $j B_{j+1}$, respectively,
with $j B_{j+1}=(j+1)e^{-1}(1+1/j)^j B_j<(j+1)B_j$.
Moreover $B_{j+1}/B_j=e^{-1}(1+1/j)^{j+1}\le4/e<2$, and the ratios decrease to 1 because
$\log(1+1/j)-1/j<0$ is the derivative of $(j+1)\log(1+1/j)$.

On $|u|\le1/2$, the geometric sum gives $|D_s(u)|\le\min(s,1/(2|u|))$
by concavity of sine. Two consequences are

```math
\sup_{1/m\le |u|\le1/2}|W(u)|\le(m/2)2^{-p}\le1/(2m^3),
\qquad
\int_{-1/2}^{1/2}|uW(u)|\,du\le1/(2H). \tag{6}
```

The latter follows by dropping the $m$ factors and using orthogonality
for $|D_H/H|^2$. The intervals $|t-T|\le1/m$, $T=\tau+l$, $l=0,1,\ldots$,
cover all the peaks on $t>0$. The preceding interval ends precisely at zero.
Outside these intervals (6) bounds the total integral in modulus by
$1/(2m^2)$ since $e^{a\tau}\le m$.

Choose $k\in\mathbb Z$ nearest to $y/(2\pi)$ and $\theta=y-2\pi k$.
On a peak write $u=t-T$, extract $e^{-iyT}$, and keep
$W(u)e^{-2\pi iku}$ unchanged. Replace the remaining factor
$h(T+u)e^{-a(l+u)-i\theta u}$ by its central value $m^{-l}h(T)$.
Since $t\ge1/2$, $e^{a/m}\le2$ and $|\theta|\le\pi$, its derivative
has modulus at most
$m^{-l} B_j[8(j+1)+4(a+\pi)]$.
By (6) the integral error is at most this bound divided by $2H$.
Extending the constant-factor integral to the full period costs at most
$m^{-l}h(T)/(2m^3)$, and the full-period integral of the retained factor
is $w_k\in[0,1]$ (zero off the support). Summing gives

```math
\frac{|\ell(T_z^jv_0)|}{B_j}
\le \frac{1+1/(2m^3)}{\tau^2}
+\frac{8(j+1)+4(a+\pi)}{2mp\tau}+\frac{e}{2m^2}.
```

Here $B_j\ge B_1=1/e$. To see (5), use $\tau^{-2}\le1+4/m$,
$1/(2m^2\tau^2)\le1/12$, $p\ge8$, $a/p\le1/4$, $\pi<4$ and $e<3$.
The coefficient of $1/m$ is then at most
$4+1/12+2(j+1)/3+2+3/8\le8+j$.

## 3. Realization in a prescribed norm

There is a particularly simple similarity. Set $N=v_0\ell$, so
$N^2=0$ and $S_s=I+sN$ has inverse $I-sN$. For every diagonal $D$,

```math
S_s D S_s^{-1}=D+s(ND-DN)-s^2\ell(Dv_0)N. \tag{7}
```

For fixed $n$ the $T_z$ are uniformly bounded in any chosen norm,
since their diagonal entries have modulus at most 1. The first two terms
of (7) divided by $s^2$ therefore tend uniformly to zero. Apply (7)
both to $e^{\tau A_0}$ and to all $T_z$. With $A_s=S_s A_0 S_s^{-1}$,

```math
\lim_{s\to\infty}\frac{\|e^{\tau A_s}\|}{K_{A_s}}
=\frac{L}{\sup_z |\ell(T_zv_0)|}\ge \frac{eL}{1+9/m}. \tag{8}
```

The denominator is positive since the scalar rational function has
nonzero residues. This cancellation of $\Vert N\Vert$ requires no uniform
equivalence of norms in varying dimension. For an explicit Euclidean
choice take $s=m$. Indeed $\Vert N\Vert_2=\sqrt n\Vert c\Vert_2\ge L$,
$\Vert T_z\Vert_2\le1$ and $\Vert e^{\tau A_0}\Vert_2\le1$, so (8) at finite $s$
holds with numerator $L-2/s-1/(s^2 L)$ and denominator
$(1+9/m)/e+2/s+1/(s^2 L)$ as a lower bound for the ratio.
For all sufficiently large $n$ choose $m=\lfloor\sqrt{n/\log_2 n}\rfloor$.
Then $n-L\le3mp=O(\sqrt{n\log n})$ and $n/m=O(\sqrt{n\log n})$.
This proves result 1. Centering the frequencies at $(n-1)/2$ changes
only a scalar phase and translates $y$. In fact the Euclidean examples
may be made real by pairing conjugate coordinates after this centering
and removing the common phase in $c$ before forming $N$. Symmetry
$w_{n-1-k}=w_k$ makes the diagonal and $N$ commute with conjugate
reversal. Its fixed real subspace has the orthonormal basis consisting
of symmetric sums and imaginary differences of each coordinate pair
divided by $\sqrt2$, plus the middle vector when present.

## 4. A fixed cap in arbitrary norms

For $K>1$ let

```math
D_K=\sup_{j\ge1} B_j/K^j,\qquad E_K=\sup_{j\ge1}(8+j)B_j/K^j.
```

Both are finite by the ratio limit in Section 2. Define

```math
\|v\|_*=
\max\left\{D_K\|v\|_\infty,\quad
\sup_{j\ge0,\ \Re z_i>0}K^{-j}|\ell(T_{z_1}\cdots T_{z_j}v)|\right\}.
```

Include the empty product. The second entry is a finite seminorm
bounded by $\Vert c\Vert_1\Vert v\Vert_\infty$, and the first ensures definiteness.
Appending a factor shows $\Vert T_z\Vert_*\le K$. By (4) and (5),
$\Vert v_0\Vert_*\le D_K+E_K/m$ and $\Vert e^{\tau A_0}v_0\Vert_*\ge L$.
Thus $\liminf F_n(K)\ge1/(K D_K)>0$.
When $K\ge4/e$ the ratio test above gives $D_K=1/(eK)$.
In fact $E_K\le10D_K$ since after $j=2$ the ratios of
$B_j/K^j$ are at most $27/32$ and $(j+9)/(j+8)\le11/10$.
This proves result 2 with the same error order as in result 1.
For the ratio with actual $K_A$ use $K_A\le K$ for the lower bound
and Section 1 with $K_A$ for the upper bound. When $K=1$ the backward
Euler formula gives $M_A=1$ directly.

## 5. A Hilbert space selection lemma

The proof below controls large scalar resolvent values at many separated
frequencies. A bound on all partial sums in their natural order is essential
to make the errors decrease at each stage. The lemma also works on an arc
for the corollary below.

On the line set $z(s)=1+is$ and $V_s=R(z(s))v/K$.
For the arc version let $R$ be the resolvent of a matrix with
$(|z|-1)\Vert R(z)\Vert \le K$ for $|z|>1$ and put
$z(s)=r e^{i\delta s/r}$, $\delta=r-1>0$, $V_s=\delta R(z(s))v/K$.
Restrict $s$ to any interval of length $\pi r/\delta$ in the arc case.
Throughout, $\Vert v\Vert_2=1$, $K\ge1$ and $\Vert V_s\Vert_2\le1$.

**Lemma.** Given $2 B^d$ points separated by at least 1, with arbitrary
unit complex phases $\gamma_s$, there are probability weights $p_s$ on
these points such that $U=\sum p_s\gamma_s V_s$ has norm at most $q^d$
and every initial partial sum in increasing $s$ has norm at most $2q^d$.

For $d=0$ choose one point. At depth $d\ge1$ set $J=2B^{d-1}$.
Take a shortest closed interval $[c-\rho,c+\rho]$ containing $J$ points.
Then $\rho\ge(J-1)/2$. The open interval $|s-c|<4096\rho$ contains at
most $4096J$ points. Indeed partition it into 4096 intervals of length
$2\rho$ with disjoint interiors, each containing at most $J$ points
even with its endpoints, since $J+1$ would contradict minimality.
Hence on one side at distance at least $4096\rho$ there are $J$ more
points. Apply the induction separately to the near and far sets of
$J$ points, getting averages $U_1,U_2$ with norms at most $S=q^{d-1}$
and partial sums bounded by $2S$.

Put $h=64\rho$. On the line let $w=1+h+ic$, $P=hR(w)$, and
$\alpha(s)=h/(h+i(c-s))$. On the arc take
$w=(r+\delta h)e^{i\delta c/r}$, $P=\delta h e^{i\delta c/r}R(w)$ and

```math
\alpha(s)=\frac h{h+(r/\delta)(1-e^{i\delta(s-c)/r})}.
```

In each case $\Vert P\Vert \le K$ and the resolvent identity gives

```math
P V_s=\alpha(s)(V_s-V_w),\qquad \|V_w\|\le1/(1+h),
```

where $V_w$ uses the same normalization as $V_s$ at spectral point $w$.
In both cases $|\alpha|\le1$. On the near interval
$|1-\alpha|\le1/64$, $|\alpha'|\le1/h$, so the total variation
is at most $2/64$. On the far interval $|s-c|\ge64h$ on a single side,
$|\alpha|\le2/64$ and the variation is at most $3/64$.
Indeed the modulus of the denominator is at least $2|s-c|/\pi$
on either geometry by the chord bound (the arc subtends at most $\pi$).
Integrate $|\alpha'|\le(\pi^2/4)h/|s-c|^2$ along that side.

For vectors with partial sums bounded by $2S$, summation by parts
bounds a weighted sum by $2S$ times the last coefficient modulus plus
$2S$ times the coefficient variation. Use this on the near set with
$\alpha-1$ and on the far set with $\alpha$. The $V_w$ terms cost at
most $2/(1+h)$ by the probability weights. Thus

```math
\|P(U_1-U_2)-U_1\|\le 2S(3+5)/64+2/(1+h)\le5S/16.
```

Indeed $h\ge32(J-1)\ge32 B^{d-1}$ and $q\ge1/B$.

If $\Vert (U_1+U_2)/2\Vert >qS$, the parallelogram identity gives
$\Vert U_1-U_2\Vert <2S\sqrt{1-q^2}=S/(2K)$, while
$\Vert U_1\Vert >(2q-1)S>13S/16$. This contradicts the preceding display.
Average the two probability measures equally. The sets are ordered in
disjoint intervals, so a partial sum has norm at most $(S+2S)/2\le2qS$,
including if the far set comes first. This proves the lemma.

## 6. From selection to a power saving in dimension

For a unit functional let $G(s)=\phi(V_s)$.
The set $|G|>q^d$ cannot contain $2B^d$ points separated by 1
on the line or on any one semicircle. Otherwise use phases making
$\gamma_s G(s)>q^d$ and apply the lemma. Greedily selecting separated
points therefore covers that set by fewer than $2B^d$ intervals of
radius 1 per piece. On both geometries $|G'|\le K$ by differentiating
the resolvent, since $|z'|=1$ or $\delta$, respectively.

For completeness the complementary estimate for $0\le u\le1$ is

```math
\int_{|G|\le u}|G'(s)|\,ds\le2\pi n u \tag{9}
```

on the whole line or one full circle. For each angle $\theta$ project
to $H=\Re(e^{i\theta}G)$. On the line, $H=t$ after clearing denominators
is a polynomial equation of degree at most $2n$. On the circle it is
a trigonometric polynomial equation of degree at most $n$ (multiply
by the squared modulus of the characteristic polynomial), again at most
$2n$ solutions per period unless constant. On the finitely many
monotonicity intervals of a nonconstant projection, change variables
to $H$. This gives $\int_{|H|\le u}|H'|\le4nu$ by counting level
preimages. A constant projection contributes zero. Integrate in
$\theta\in[0,2\pi]$ and use $\int |\Re(e^{i\theta}G')|d\theta=4|G'|$.
The subset $|G|\le u$ is included for every projection, proving (9).

With $d=\lfloor\log n/\log(B/q)\rfloor$, we have
$n q^d\le q^{-1}n^{1-\eta}$ and $B^d\le n^{1-\eta}$.
Thus $\int |G'|\le 2\pi n q^d+8K B^d$ even counting two semicircles.
On the line use $|G'|=|D|$ in (1). This proves result 3.

**How large must the Euclidean Kreiss constant be?** The preceding
variation bound holds for every integer $d\ge0$. Use $K=K_A$ and
$d=\lfloor\log n/(8\log B)\rfloor$ to obtain

```math
\frac{M_A}{enK_A}\le \exp[-d/(32K_A^2)]+2K_A n^{-7/8}.
```

Here $q^d\le\exp[-d/(32K_A^2)]$ and $B^d\le n^{1/8}$.
Thus $M_A/(enK_A)\to1$ forces $K_A/\sqrt{\log n}\to\infty$,
since on any subsequence with bounded quotient the second term vanishes
and the first stays bounded below 1. More strongly, to achieve
$1-M_A/(enK_A)=O(\sqrt{\log n/n})$ requires
$K_A=\Omega((n\log n)^{1/4})$. Indeed on the indices where
$K_A\le(n\log n)^{1/4}$ the second term is $o(\sqrt{\log n/n})$,
so $1-\exp[-d/(32K_A^2)]=O(\sqrt{\log n/n})$. Taking logarithms gives
$d/K_A^2=O(\sqrt{\log n/n})$, as required.

**Discrete corollary.** For a Euclidean matrix $T$ of dimension $n$ with
$\sup_{|z|>1}(|z|-1)\Vert (zI-T)^{-1}\Vert \le K$ and spectrum in the closed disk,

```math
\sup_{k\ge0}\|T^k\|\le eK(q^{-1}+4K/\pi)n^{1-\eta}.
```

For $k\ge1$ use $r=1+1/k$. By expanding the resolvent on a larger
circle and moving the contour to radius $r$, the scalar coefficient
$\phi(T^kv)$ is $Kr^{k+1}/\delta$ times the normalized integral
of $G$ against $e^{i(k+1)\theta}$ in the angular variable.
Integration by parts gives an extra factor $1/(k+1)$ and the total
variation divided by $2\pi$. Since $r^{k+1}/((k+1)\delta)=r^k\le e$,
the displayed bound follows. The case $k=0$ is immediate.

## 7. Literature and scope

[LeVeque and Trefethen (1984), pp. 588 to 589](https://people.maths.ox.ac.uk/trefethen/publication/PDF/1984_22.pdf#page=5)
gave a $2en$ continuous-time estimate and a square-root-order example
using a Jordan block. [Spijker (1991)](https://www.researchgate.net/publication/227228151_On_a_conjecture_by_le_Veque_and_Trefethen_related_to_the_kreiss_matrix_theorem)
proved the sharp rational length bound. See also
[Wegert and Trefethen (1994)](https://people.maths.ox.ac.uk/~trefethen/publication/PDF/1994_59.pdf)
for the integral geometry behind the projection proof of (9).
[Eisner and Zwart (2006), p. 2](https://www.math.uni-leipzig.de/~eisner/kreiss.pdf#page=2)
credit the $en$ continuous estimate to
[van Dorsselaer, Kraaijevanger and Spijker (1993)](https://www.cambridge.org/core/journals/acta-numerica/article/abs/linear-stability-analysis-in-the-numerical-solution-of-initial-value-problems/AF482B56235DB71170EEBF7739D50A93).

The [Kraaijevanger (1994) abstract](https://link.springer.com/article/10.1007/BF01935020)
states sharpness in order at fixed resolvent bound. The publisher provided
only a preview. The explicit continuous maximum-norm lower ratio
$(2n-1)/(\pi+1)$ is reported by
[Eisner and Zwart, p. 2](https://www.math.uni-leipzig.de/~eisner/kreiss.pdf#page=2).
[The Borovykh and Spijker survey (2000), §3](https://pub.math.leidenuniv.nl/~spijkermn/Borovykh-Spijker%282000%29-JCAM.pdf#page=6)
gives the corresponding discrete example. Their
[other paper that year](https://www.sciencedirect.com/science/article/pii/S0024379500000859)
treats more general resolvent conditions.

Here is a direct check of the continuous lower ratio. Conjugate
$\operatorname{diag}(ij)_{0\le j<n}$ by the matrix of prefix sums.
For a diagonal multiplier $d_j$, after this similarity the row indexed
by $k$ has entries $d_j-d_{j+1}$ for $j<k$, then $d_k$, then zeros,
as the inverse takes successive differences. At $t=\pi$ the maximum
absolute row sum is $2n-1$. For $d_j=x/(x+i(y-j))$ it is bounded by
$1+\int_{\mathbb R}x/[x^2+(y-s)^2]\,ds=1+\pi$ by total variation.

[Nikolski (2013)](https://www.mathnet.ru/eng/aa1336)
studied sublinear dimension dependence for discrete matrices including
the unimodular-spectrum case. [Chalmoukis, Tsikalas and Yakubovich (2025)](https://arxiv.org/pdf/2512.10025)
study lower bounds for powers at small fixed Kreiss constants.
[Arnold (2026)](https://arxiv.org/pdf/2608.13397) obtains polynomial
savings in elapsed time and power index. Result 3 concerns dimension,
uniformly over all elapsed times, with the analogous distinction in the
discrete corollary. I did not locate the leading-coefficient theorem
or the fixed-cap threshold above in this search. Priority has not been
independently established.

## 8. Experiments, checks and formalization

Run `python3 -B verify_continuous.py`. The exact part uses integers and rational
arithmetic to check finite instances of the polynomial construction,
cancellation modulo $X^m-1$, similarities, resolvent identities and
constant inequalities. It evaluates a rigorous lower bound from (8)
with $s=m$ using Taylor bounds for $e$. For example, $m=64$, $p=24$,
$n=98304$ gives $M_A/(nK_A)>2.114589$. The checks exercise the proof.
They do not formally certify the analytic arguments.

For exploratory small matrices the verifier uses $\lambda_k=-a+2\pi ik$
and $c_k=e^{-2\pi ikt}-n^{-1}\sum_l e^{-2\pi ilt}$ in (7) with
$s=5000$. It searches the scalar half-plane on a mesh and locally refines
the peaks. The matrix norms use a subsample including those refined
points, with power iteration for the Euclidean norms and row sums for
the maximum norm. The numerator is taken at the chosen time only.

| $n$ | $t$ | $a$ | scalar estimate | Euclidean estimate | maximum-norm estimate |
|---:|---:|---:|---:|---:|---:|
| 2 | .50 | 0 | 2.00000 | 2.00000 | 2.00000 |
| 3 | .61 | .5 | 3.86953 | 3.86948 | 3.86936 |
| 4 | .70 | .5 | 5.78551 | 5.78544 | 5.78435 |
| 5 | .78 | .5 | 6.66472 | 6.66469 | 6.66340 |
| 6 | .78 | .5 | 7.99276 | 7.99266 | 7.99248 |

These are numerical estimates for particular examples. A search can
miss the global resolvent peak. The verifier also tests mixed products,
shifted phases, the near and far multipliers and several failures such
as loss of cancellation or using a full circle in the selection lemma.

For a future Lean development under `formalization/kreiss/`, the local
audit copy in `.cache/kreiss-opus-audit/lean/Kreiss/` supplies
`HalfPlane` and `exp_bound` in `Exponential.lean`. Result 1 needs only
that existing upper bound and the $j=1$ case of Sections 2 and 3.
A feasible division is finite convolution and root cancellation,
orthogonality and the two estimates (6), repeated-period integration
with geometric summation, then the square-zero similarity. The
fixed-cap extension needs a product gauge in the style of `Gauge.lean`,
simplex integration and the half-plane version of `Ellipse.lean`.
The selection lemma is a separate finite induction, followed by (9).
The target directory was absent from this checkout. No Lean files were
created or checked for these new results.
