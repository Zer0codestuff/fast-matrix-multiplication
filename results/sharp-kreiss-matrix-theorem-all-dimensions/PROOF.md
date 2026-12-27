# The sharp Kreiss matrix theorem in every dimension

## 0. Result and status

Let $A$ be a complex $n\times n$ matrix, fix a norm on $\mathbb C^n$ and use its operator norm (taking $K(A)=\infty$ if the spectrum of $A$ meets $|z|>1$). Put

```math
K(A)=\sup_{|z|>1}(|z|-1)\,\|(z-A)^{-1}\|,\qquad C^*(n)=\frac{n^n}{(n-1)^{n-1}}\ \ (n\ge2),\qquad C^*(1)=1 .
```

**Main result.** For every $n$, every norm on $\mathbb C^n$ and every $A$ with $K(A)<\infty$,

```math
\sup_{k\ge0}\|A^k\|\le C^*(n)\,K(A),
```

and $C^*(n)$ is the best possible constant for every $n$ and every norm. The sharp constants are $4,\ 27/4,\ 256/27,\ 3125/256,\dots$ for $n=2,3,4,5,\dots$. They all lie below Spijker's $en$. The proof below is complete and does not use a computer.

**Context.** Spijker (1991) proved $C(n)\le en$ for the spectral norm, and van Dorsselaer, Kraaijevanger and Spijker (1993) [DKS] extended it to arbitrary norms. The matching lower bound $C(n)\ge C^*(n)$ is due to [DKS] and Kraaijevanger (1994) [K], with the arbitrary-norm form given in Nikolski (2013) [N]. In December 2026, [TM] settled the low-dimensional cases $C(2)=4$ and $C(3)=27/4$ (with $n=3$ depending on an external C++ interval certificate) and left the upper bound for $n>3$ open. This note settles $C(n)=C^*(n)$ for all $n\ge1$ and all norms with a direct, computer-free proof. Companion results in [IMPROVEMENTS.md](IMPROVEMENTS.md) sharpen the attainment threshold of Theorem 1(c) to the exact if-and-only-if value $K_0(n)=4(n/(n+1))^{n+1}$, give the explicit uniform gap $\delta_n=(6n-11)/(66n(2n-1))$, and extend the method to the continuous-time matrix exponential $e^{tA}$.

Write $C(n)$ for the best constant over all norms on $\mathbb C^n$.

| Statement | Status |
|---|---|
| $C(n)\le en$ | Spijker 1991 (spectral norm), van Dorsselaer, Kraaijevanger and Spijker 1993 [DKS] (all norms) |
| $C(n)\ge C^*(n)$, for every norm | van Dorsselaer, Kraaijevanger and Spijker 1993 [DKS], Kraaijevanger 1994 [K], Nikolski 2013 [N, 2.10.4(4)], short proof in 9.1 |
| $C(2)=4$ and $C(3)=27/4$ | announced in [TM], December 2026. For $n=3$: Lean, conditional on a hypothesis that is discharged by a large interval computation in C++. [TM] calls the upper bound for $n>3$ an open question |
| $C(n)\le C^*(n)$ for all $n$ | **proved here**. I found no earlier proof for any $n\ge4$, nor a computer free one for $n=3$ |
| Equality for suitable norms, never for smooth norms | **proved here** |

**Idea.** The coefficient $\varphi(A^kx)$ is a Taylor coefficient of a rational function $g=P/Q$ with $\deg P\le n-1$, $\deg Q\le n$. Spijker's lemma bounds such a coefficient by the length of a curve. Because $\deg P<\deg Q$, the curve $e^{i\theta/2}g(e^{i\theta})$ is the right one, and its length is at most $(2n-1)\pi$ instead of $2n\pi$ (Round 1). This misses the sharp constant only by a term smaller than $e/(11(2n-1))$. Round 2 finds that much loss at the zeros of $g$. Round 3 shows that the constant is attained.

## 1. Statements

**Theorem 1.** Let $n\ge1$ and let $\Vert \cdot\Vert$ be a norm on $\mathbb C^n$.

* (a) If $K(A)<\infty$, then $\sup_{k\ge0}\Vert A^k\Vert \le C^*(n)K(A)$.
* (b) For every $n$ and every norm, $C^*(n)$ cannot be replaced by a smaller constant.
* (c) For every $n\ge2$ and every $K\ge4/e$ there are a norm on $\mathbb C^n$ and a nilpotent matrix $J$ with $K(J)=K$ and $\Vert J^{n-1}\Vert =C^*(n)K$. So for $K\ge4/e$ the maximum of $\Vert A^k\Vert$ over all $k$, all norms on $\mathbb C^n$ and all $A$ with $K(A)\le K$ is exactly $C^*(n)K$.
* (d) If $n\ge2$ and the norm is differentiable away from $0$ (for instance the Euclidean norm), then $\sup_k\Vert A^k\Vert <C^*(n)K(A)$ for every $A$ with $K(A)<\infty$.

**Theorem 2 (one power, one circle).** Let $n\ge2$, $k\ge1$, and let the spectral radius of $A$ be less than $(k+1)/k$. Put $\kappa_k(A)=\frac1k\max_{|z|=(k+1)/k}\Vert (z-A)^{-1}\Vert$. Then

```math
\|A^k\|\le C^*(k+1)\,\kappa_k(A)\ \ (k\le n-1),\qquad \|A^k\|\le\bigl(C^*(n)-\delta_n\bigr)\kappa_k(A)\ \ (k\ge n),
```

where $\delta_n>0$ depends only on $n$. So $k=n-1$ is the only power that can come close to the bound.

**Theorem 3 (sharp arc length).** Let $0\le m\le n$, $n\ge1$, and $g=P/Q$ with $\deg P\le m$, $\deg Q\le n$ and $Q$ zero free on the closed unit disc. Then the curve $\theta\mapsto e^{i(n-m)\theta/2}g(e^{i\theta})$, $0\le\theta\le2\pi$, has length at most $\pi(n+m)\max_{|w|=1}|g(w)|$. Equality holds for $g(w)=w^m$.

For $m=n$ this is Spijker's lemma for functions without poles in the closed disc.

**Proposition 4 (scalar core).** For every $n\ge2$ there is $\delta_n>0$ such that the following holds. Let $N\ge n+1$, let $g=P/Q$ with $\deg P\le n-1$, $\deg Q\le n$, $Q$ zero free on the closed unit disc, and $|g|\le1$ on the unit circle. Then the Taylor coefficients of $g$ satisfy

```math
|\hat g(N-1)|\le\frac{C^*(n)-\delta_n}{C^*(N)} .
```

The restriction $n\ge2$ is needed: for $n=1$ and $g(w)=(1-\rho)/(1-\rho w)$ with $\rho=k/(k+1)$ one has $\hat g(k)=1/C^*(k+1)$.

**Notation.** $\mathbb D$ is the open unit disc, $\mathbb T$ the unit circle, $dm=d\theta/2\pi$, and $D=w\frac{d}{dw}$, so that $\frac{d}{d\theta}f(e^{i\theta})=i(Df)(e^{i\theta})$. For $p\in\mathbb D$ let $P_p(w)=\frac{1-|p|^2}{|w-p|^2}$ be the Poisson kernel on $\mathbb T$ and $E_p[f]=\int fP_p\,dm$. Then $E_p[1]=1$ and $E_p[f]=f(p)$ if $f$ is holomorphic near the closed disc. As a function of $\theta$, $P_p(e^{i\theta})$ depends only on the distance from $\theta$ to $\arg p$, is nonincreasing in that distance, and has minimum $r_0=\frac{1-|p|}{1+|p|}$.

## 2. The constants

Put $F(N)=\dfrac{C^*(N)}{N-\frac12}$ and, for $2\le n<N$, $\ \Lambda^*(n,N)=n-\frac12-(N-\frac12)\dfrac{C^*(n)}{C^*(N)}$.

**Lemma 5.**

* (a) $C^*$ is strictly increasing.
* (b) For $N\ge2$ and $y=\frac1{2N-1}$, $\ \log F(N)=1-\frac12\sum_{j\ge1}\frac{y^{2j}}{j(2j+1)}$. So $F$ is strictly increasing on $N\ge2$, and $\frac83=F(2)\le F(N)<e$.
* (c) $C^*(n)>e(n-1)$ for $n\ge2$.
* (d) For $2\le n<N$, $\ \Lambda^*(n,N)<\dfrac4{11}\cdot\dfrac{(N-n)(N+n-1)}{(2n-1)(2N-1)^2}<\dfrac1{11(2n-1)}$.

*Proof.* (a) $C^*(N)=N(1+\frac1{N-1})^{N-1}$ for $N\ge2$, a product of increasing factors, and $C^*(1)=1<4=C^*(2)$.

(b) Here $N=\frac{1+y}{2y}$, $N-1=\frac{1-y}{2y}$ and $N-\frac12=\frac1{2y}$. The terms with $\log 2y$ cancel, and

```math
\log F(N)=\frac1{2y}\bigl[(1+y)\log(1+y)-(1-y)\log(1-y)\bigr]=\frac1{2y}\Bigl[2y-\sum_{j\ge1}\frac{y^{2j+1}}{j(2j+1)}\Bigr].
```

(c) $\log\frac n{n-1}=-\log(1-\frac1n)>\frac1n$, so $C^*(n)=(n-1)\bigl(\frac n{n-1}\bigr)^n>e(n-1)$.

(d) Let $y_n=\frac1{2n-1}\le\frac13$ and $y_N=\frac1{2N-1}$. Since $\Lambda^*=(n-\frac12)\bigl(1-F(n)/F(N)\bigr)$ and $1-e^{-t}\le t$,

```math
\Lambda^*\le\frac1{2y_n}\log\frac{F(N)}{F(n)}=\frac1{4y_n}\sum_{j\ge1}\frac{y_n^{2j}-y_N^{2j}}{j(2j+1)}\le\frac{y_n^2-y_N^2}{4y_n}\sum_{j\ge1}\frac{y_n^{2j-2}}{2j+1},
```

because $u^j-v^j\le ju^{j-1}(u-v)$ for $0\le v\le u$. The last sum is at most $\frac13+\frac15\sum_{j\ge2}9^{1-j}=\frac13+\frac1{40}=\frac{43}{120}$, and $\frac{43}{480}<\frac1{11}$. So $\Lambda^*<\frac{y_n^2-y_N^2}{11y_n}$. Now use $(2N-1)^2-(2n-1)^2=4(N-n)(N+n-1)$. $\square$

## 3. Proposition 4 implies Theorem 2, and Theorem 2 implies Theorem 1(a)

Let $A,k$ be as in Theorem 2, $\rho=\frac k{k+1}$, $\kappa=\kappa_k(A)$. Let $\Vert x\Vert =1$ and let $\varphi$ be a linear functional of norm 1. By Cramer's rule $\varphi((I-wA)^{-1}x)=P_1(w)/Q_1(w)$ with $Q_1(w)=\det(I-wA)$ of degree at most $n$ and $\deg P_1\le n-1$. Put

```math
g(w)=\frac{1-\rho}{\kappa}\,\varphi\bigl((I-\rho wA)^{-1}x\bigr).
```

Its denominator $Q_1(\rho w)$ vanishes only if $1/(\rho w)$ is an eigenvalue of $A$, and then $|w|>1$. If $|w|=1$, then $z=1/(\rho w)$ satisfies $|z|=\frac{k+1}k$ and $(I-\rho wA)^{-1}=z(z-A)^{-1}$. Hence $|g(w)|\le\frac{1-\rho}\kappa\cdot\frac{k+1}k\cdot k\kappa=(1-\rho)(k+1)=1$. Finally $\hat g(k)=(1-\rho)\rho^k\varphi(A^kx)/\kappa$ and $(1-\rho)\rho^k=\frac{k^k}{(k+1)^{k+1}}=\frac1{C^*(k+1)}$, so

```math
|\varphi(A^kx)|=C^*(k+1)\,\kappa_k(A)\,|\hat g(k)|.\tag{3.1}
```

For $k\le n-1$ use $|\hat g(k)|\le1$. For $k\ge n$ use Proposition 4 with $N=k+1$. The supremum over $x$ and $\varphi$ gives Theorem 2.

If $K(A)<\infty$, the spectral radius of $A$ is at most 1 and $\kappa_k(A)\le K(A)$, because $|z|-1=\frac1k$ on the circle in question. Also $K(A)\ge1$, since $(|z|-1)\Vert (z-A)^{-1}\Vert \to1$ as $|z|\to\infty$. So Theorem 2 and Lemma 5(a) give Theorem 1(a) for $n\ge2$, with $k=0$ trivial. For $n=1$, $|a|\le1$ gives $|a^k|\le1\le K(a)$. $\square$

*Remark.* Only the form of $g$ was used. If a bounded operator $A$ on a nonzero complex Banach space is annihilated by a polynomial of degree $n$, let $q$ be its minimal polynomial, of degree $d\le n$, and $q(z)-q(s)=(z-s)h(z,s)$. Then $(z-A)^{-1}=h(z,A)/q(z)$ with $\deg_zh=d-1$, so $g$ has the same form. Theorems 1(a) and 2 hold for such operators.

## 4. Two inequalities on the circle

Let $|w|=1$ and $r\ne w$. From $2\,\mathrm{Re}\bigl(w\overline{(w-r)}\bigr)=|w-r|^2+1-|r|^2$ we get

```math
2\,\mathrm{Re}\frac w{w-r}=1-\frac{|r|^2-1}{|w-r|^2}=\begin{cases}1+P_r(w)&|r|<1,\\ 1&|r|=1,\\ 1-P_{1/\bar r}(w)&|r|>1.\end{cases}\tag{4.1}
```

Consequently, if $S$ is a polynomial of degree at most $n$ without zeros in the closed disc, then on $\mathbb T$

```math
n-2\,\mathrm{Re}\frac{DS}S=(n-\deg S)+\sum_{S(r)=0}P_{1/\bar r}\ \ge0 .\tag{4.2}
```

**Lemma 6 (ellipse inequality).** Let $n\ge1$, $\deg P,\deg Q\le n$, $Q$ zero free on the closed disc, $g=P/Q$, $|g|\le1$ on $\mathbb T$, and $b=n-2\,\mathrm{Re}(DQ/Q)$. Then on $\mathbb T$: $b>0$, $\int b\,dm=n$ and

```math
|Dg|+|Dg-bg|\le b .
```

This is Theorem 2 of Aziz-Ul-Auzeem and Zarger [AZ] in another notation. Here is a proof.

*Proof.* The claims on $b$ follow from (4.2) with $S=Q$. For the inequality we may replace $P$ by $tP$, $0<t<1$, and let $t\to1$ at the end. So assume $|g|<1$ on $\mathbb T$, hence on the closed disc. Let $|\zeta|=1$. Then $Q+\zeta P=Q(1+\zeta g)$ has degree at most $n$ and no zeros in the closed disc, so (4.2) gives

```math
b-2\,\mathrm{Re}\frac{\zeta Dg}{1+\zeta g}\ge0,\quad\text{that is}\quad b\,|1+\zeta g|^2\ge2\,\mathrm{Re}\bigl(\zeta Dg\,\overline{(1+\zeta g)}\bigr).
```

Expanding, $2\,\mathrm{Re}\,\zeta(Dg-bg)\le b(1+|g|^2)-2\,\mathrm{Re}(\bar gDg)$ for all $|\zeta|=1$. So with $d=|Dg-bg|$,

```math
d\le\tfrac12b(1+|g|^2)-\mathrm{Re}(\bar gDg).
```

Since $|Dg|^2=d^2+2b\,\mathrm{Re}(\bar gDg)-b^2|g|^2$, this says exactly $|Dg|^2\le(b-d)^2$. If $d\le b$ we are done. If $d>b$, then $|Dg|\le d-b\le|Dg|+b|g|-b<|Dg|$, a contradiction. $\square$

**Lemma 7 (half shift).** Let in addition $\deg P\le m\le n$ and $X=Dg+\frac{n-m}2g$. Then on $\mathbb T$: $|X|+|X-bg|\le b$. Consequently

```math
|X|\le\tfrac12b(1-|g|^2)+\mathrm{Re}(\bar gX),\tag{4.3}
```

```math
|X-bg|\le\tfrac12b(1+|g|^2)-\mathrm{Re}(\bar gX).\tag{4.4}
```

*Proof.* Apply Lemma 6 to $g$ and to $w^{n-m}g=w^{n-m}P/Q$, which has the same $Q$ and $b$. As $D(w^{n-m}g)=w^{n-m}(Dg+(n-m)g)$, the inequality $|Y|+|Y-bg|\le b$ holds for $Y=Dg$ and for $Y=Dg+(n-m)g$. By the triangle inequality it holds for their mean $X$. Squaring $|X-bg|\le b-|X|$ gives (4.3), and squaring $|X|\le b-|X-bg|$ gives (4.4). $\square$

## 5. Round 1: sharp arc length

**Proposition 8.** In the situation of Lemma 7 let $g\not\equiv0$ and let $\nu_0$ be the number of zeros of $P$ in $\mathbb D$, with multiplicity. Then $\int|X|\,dm\le\frac12(n+\nu_0)\le\frac12(n+m)$.

*Proof.* Let $w\in\mathbb T$ with $g(w)\ne0$. By (4.1), a zero of $P$ outside $\mathbb D$ contributes at most $\frac12$ to $\mathrm{Re}(DP/P)$, and a zero $p\in\mathbb D$ contributes exactly $\frac12+\frac12P_p$. There are at most $m$ zeros. Hence

```math
\mathrm{Re}\frac Xg=\frac{n-m}2+\mathrm{Re}\frac{DP}P-\frac{n-b}2\le\frac12b+\frac12\sum_{|p_j|<1}P_{p_j}.
```

Insert $\mathrm{Re}(\bar gX)=|g|^2\,\mathrm{Re}(X/g)$ in (4.3): $\ |X|\le\frac12b+\frac12|g|^2\sum_{|p_j|<1}P_{p_j}$. Integrate and use $|g|\le1$. $\square$

*Proof of Theorem 3.* The case $g\equiv0$ is trivial; otherwise normalize $\max_{\mathbb T}|g|=1$. The curve has speed $|Dg+\frac{n-m}2g|=|X|$, so its length is $2\pi\int|X|\,dm\le\pi(n+m)$. For $g=w^m$, $Q=1$, the speed is $\frac{n+m}2$. $\square$

Now let $m=n-1$, so $X=Dg+\frac12g=\sum_j(j+\frac12)\hat g(j)w^j$. Since $\int X\bar w^k\,dm=(k+\frac12)\hat g(k)$,

```math
(k+\tfrac12)\,|\hat g(k)|\le\tfrac12(n+\nu_0)\le n-\tfrac12 .\tag{5.1}
```

With (3.1) and Lemma 5(b) this already gives $\Vert A^k\Vert \le(n-\frac12)F(k+1)\kappa_k(A)<e(n-\frac12)K(A)$. Since $C^*(n)=(n-\frac12)F(n)$, the remaining factor is only $e/F(n)=1+O(n^{-2})$. Round 2 removes it.

## 6. Round 2: the loss at the zeros

**From now until the end of Section 7:** $n\ge2$, $m=n-1$, $X=Dg+\frac12g$, and $P$ has exactly $n-1$ zeros $p_1,\dots,p_{n-1}$ (with multiplicity), all in $\mathbb D$. Put

```math
a=\sum_{j=1}^{n-1}P_{p_j},\qquad \mu=\tfrac12(a+b),\qquad \int\mu\,dm=\tfrac12\bigl((n-1)+n\bigr)=n-\tfrac12 .
```

Now $g\ne0$ on $\mathbb T$ and the computation in Proposition 8 is an equality:

```math
\mathrm{Re}\frac Xg=\frac12+\frac{n-1}2+\frac a2-\frac{n-b}2=\mu .\tag{6.1}
```

With $\mathrm{Re}(\bar gX)=\mu|g|^2$, (4.3) and (4.4) become

```math
|X|\le\tfrac12(b+a|g|^2),\qquad|X-bg|\le\tfrac12(b-a|g|^2).\tag{6.2}
```

The real part of $X/g$ is the midpoint of the real numbers $a$ and $b$. So $X/g$ has the same distance from $a$ as from $b$:

```math
|X-ag|=|X-bg| .\tag{6.3}
```

**Lemma 9.** Let $k\ge0$, $z=\bar w^kg$, $Z=\bar w^kX$. Then at every point of $\mathbb T$

```math
\mu-\mathrm{Re}\,Z\ \ge\ \tfrac12a\,V,\qquad V=\max\bigl(|1-z|^2,\ 1-\mathrm{Re}\,z\bigr).
```

*Proof.* By (6.3) and (6.2), $\mathrm{Re}\,Z=\mathrm{Re}\,\bar w^k(X-ag)+a\,\mathrm{Re}\,z\le\frac12(b-a|z|^2)+a\,\mathrm{Re}\,z$. Subtract from $\mu$:

```math
\mu-\mathrm{Re}\,Z\ge\tfrac12a(1+|z|^2-2\,\mathrm{Re}\,z)=\tfrac12a|1-z|^2 .
```

Also $\mathrm{Re}\,Z\le|X|\le\frac12(b+a|z|^2)$ gives $\mu-\mathrm{Re}\,Z\ge\frac12a(1-|z|^2)$. The mean of the two lower bounds is $\frac12a(1-\mathrm{Re}\,z)$. $\square$

## 7. Lower bounds for the loss

Let $N\ge n+1$, $k=N-1$, $\nu=k+\frac12=N-\frac12$. Multiplying $P$ by a unimodular constant we may assume $c:=\hat g(k)\ge0$. Then $\int\mathrm{Re}\,z\,dm=c$ and $\int\mathrm{Re}\,Z\,dm=\nu c$. Integrating Lemma 9,

```math
\Lambda:=n-\tfrac12-\nu c=\int(\mu-\mathrm{Re}\,Z)\,dm\ \ge\ \tfrac12\int aV\,dm=\tfrac12\sum_{j=1}^{n-1}E_{p_j}[V].\tag{7.1}
```

**Lemma 10.** Let $p$ be one of the zeros $p_j$, $r_0=\frac{1-|p|}{1+|p|}$ and $q=\dfrac{N-n-1/\pi}{n-\frac12+1/\pi}>0$. Then

* (i) $E_p[V]\ge|p|^{2k}$,
* (ii) $E_p[V]\ge r_0\,\dfrac{N-n}{N-\frac12}$,
* (iii) $E_p[V]\ge\dfrac{4r_0q}{\pi^2+4r_0q}$.

*Proof.* (i) On $\mathbb T$, $|1-z|=|w^k-g|$. So $E_p[V]\ge E_p|w^k-g|^2\ge\bigl|E_p[w^k-g]\bigr|^2=|p^k-g(p)|^2=|p|^{2k}$.

(ii) $P_p\ge r_0$ and $1-\mathrm{Re}\,z\ge0$, so $E_p[V]\ge r_0(1-c)$. By (5.1), $1-c\ge1-\frac{n-1/2}{N-1/2}$.

(iii) *Step 1, a differential equation.* As a function of $\theta$, $z=e^{-ik\theta}g(e^{i\theta})$, so $\frac{dz}{d\theta}=i\bar w^k(Dg-kg)=i(Z-\nu z)$. Taking imaginary parts,

```math
\nu\,\mathrm{Re}\,z=\mathrm{Re}\,Z-(\mathrm{Im}\,z)' .\tag{7.2}
```

*Step 2, a test function.* Let $e_1=\frac{n-1/2+1/\pi}{\nu}$. Then $e_1<1$, because $\nu\ge n+\frac12$. Let $I\subset\mathbb T$ be the closed arc of measure $m(I)=e_1$ centred at $p/|p|$ (any centre if $p=0$), let $h$ be the value of $P_p$ at its end points, and $\psi=\min(P_p,h)$. Then $\psi=h$ on $I$ and $\psi=P_p$ off $I$. The function $\psi$ is Lipschitz and monotone between $h$ and $r_0$ on each of the two half circles that start at $p/|p|$. So $\int|\psi'|\,dm=\frac{2(h-r_0)}{2\pi}\le\frac h\pi$. Multiply (7.2) by $\psi$, integrate by parts, and use $\mathrm{Re}\,Z\le\mu$ (Lemma 9), $0\le\psi\le h$, $\mu\ge0$ and $|\mathrm{Im}\,z|\le1$:

```math
\nu\int\psi\,\mathrm{Re}\,z\,dm=\int\psi\,\mathrm{Re}\,Z\,dm+\int\psi'\,\mathrm{Im}\,z\,dm\le h\bigl(n-\tfrac12\bigr)+\frac h\pi=\nu he_1 .
```

Since $P_p\ge\psi\ge0$ and $1-\mathrm{Re}\,z\ge0$,

```math
E_p[V]\ge\int\psi(1-\mathrm{Re}\,z)\,dm\ge\int\psi\,dm-he_1=\int_{\mathbb T\setminus I}P_p\,dm .
```

*Step 3, the arc.* With $\theta$ measured from $\arg p$, an antiderivative of $P_p$ is $2\arctan\bigl(r_0^{-1}\tan\frac\theta2\bigr)$, and $I$ is $|\theta|\le\pi e_1$. So

```math
\int_{\mathbb T\setminus I}P_p\,dm=1-\frac2\pi\arctan\Bigl(\frac{1}{r_0}\tan\frac{\pi e_1}2\Bigr)=\frac2\pi\arctan t,\qquad t=r_0\cot\frac{\pi e_1}2 .
```

The function $\cot x-\frac1x$ is decreasing on $(0,\frac\pi2]$, because $\sin x<x$. Hence $\cot x\ge\frac1x-\frac2\pi$ there. With $x=\frac{\pi e_1}2$ this gives $t\ge\frac{2r_0}\pi\bigl(\frac1{e_1}-1\bigr)=\frac{2r_0q}\pi$. With $x=\arctan t$ it gives $\frac1t\ge\frac1x-\frac2\pi$, so $\frac2\pi\arctan t\ge\frac{2t}{\pi+2t}$. The right side increases with $t$; insert $t\ge2r_0q/\pi$. $\square$

## 8. End of the proof of Proposition 4

Let $N\ge n+1$, $k=N-1$, $\nu=N-\frac12$, $c=|\hat g(k)|$, $\Lambda=n-\frac12-\nu c$ and $\Lambda^*=\Lambda^*(n,N)$. Since $C^*(N)=\nu F(N)$ and $n-\frac12-\Lambda^*=C^*(n)/F(N)$,

```math
C^*(n)-C^*(N)\,c=F(N)\,(\Lambda-\Lambda^*).\tag{8.1}
```

**Case A: $g\equiv0$ or $\nu_0\le n-2$.** By (5.1), $\nu c\le n-1$. So $C^*(N)c\le F(N)(n-1)<e(n-1)$, and by Lemma 5(c) the left side of (8.1) is at least $C^*(n)-e(n-1)>0$.

**Case B: $\nu_0=n-1$.** Then Sections 6 and 7 apply. Consider a zero $p_j$.

If $|p_j|\ge1-\frac1k$, then $E_{p_j}[V]\ge(1-\frac1k)^{2k}\ge\frac1{16}$ by Lemma 10(i), because $k\ge n\ge2$ and $(1-\frac1k)^k$ is nondecreasing in $k$.

If $|p_j|<1-\frac1k$, then $r_0>\frac{1/k}{2-1/k}=\frac1{2N-3}$. Let $\beta$ be the bound of Lemma 10(ii) or (iii) at $r_0=\frac1{2N-3}$. Both bounds increase with $r_0$, so $E_{p_j}[V]\ge\beta$ for either choice. By (7.1),

```math
\Lambda\ \ge\ \min\Bigl(\frac{n-1}{32},\ \frac{(n-1)\beta}2\Bigr).
```

It remains to compare both numbers with $\Lambda^*$.

*B1.* $11(n-1)(2n-1)\ge33>32$, so $\frac{n-1}{32}>\frac1{11(2n-1)}>\Lambda^*$ by Lemma 5(d). The first difference is at least $\frac1{32}-\frac1{33}$.

Let $N_0=\frac{11}4(n-1)(2n-1)-n+1$.

*B2: $N\le N_0$.* This means $N+n-1\le\frac{11}4(n-1)(2n-1)$. With $\beta$ from (ii) and Lemma 5(d),

```math
\frac{(n-1)\beta}2=\frac{(n-1)(N-n)}{(2N-3)(2N-1)}>\frac{(n-1)(N-n)}{(2N-1)^2}\ge\frac4{11}\cdot\frac{(N-n)(N+n-1)}{(2n-1)(2N-1)^2}>\Lambda^* .
```

*B3: $N>N_0$.* The polynomial $N_0-(5n-6)=\frac{11}2n^2-\frac{57}4n+\frac{39}4$ is increasing for $n\ge2$ and equals $\frac{13}4>\frac5\pi$ at $n=2$. So $N>5n-6+\frac5\pi$, which is the same as $\frac{N-n-1/\pi}{2N-3}>\frac25$. With $r_0=\frac1{2N-3}$ this reads $r_0q>\frac{2/5}{n-1/2+1/\pi}$. With $\beta$ from (iii),

```math
\frac{(n-1)\beta}2>\frac{n-1}2\cdot\frac{8/5}{\pi^2(n-\frac12+\frac1\pi)+\frac85}=\frac45\cdot\frac{n-1}{\pi^2(n-\frac12)+\pi+\frac85}\ge\frac{4/5}{\frac32\pi^2+\pi+\frac85}>\frac{4/5}{20}=\frac1{25}>\frac1{33}>\Lambda^* .
```

The second inequality holds because $\frac{n-1}{\pi^2(n-1)+\text{const}}$ is increasing in $n$. The third holds because $\frac32\pi^2+\pi+\frac85<19.6$.

So $\Lambda-\Lambda^*\ge\varepsilon_n>0$, where $\varepsilon_n$ is the minimum of $\frac1{32}-\frac1{33}$, $\frac1{25}-\frac1{33}$ and the finitely many positive differences in B2. By (8.1) and $F(N)\ge F(2)=\frac83$, Proposition 4 holds with $\delta_n=\min\bigl(C^*(n)-e(n-1),\ \frac83\varepsilon_n\bigr)$. $\square$

This proves Proposition 4, Theorem 2 and Theorem 1(a). In particular $\Vert A^k\Vert \le\frac{27}4K(A)$ for all $3\times3$ matrices, all norms and all $k$.

## 9. Round 3: optimality, attainment, strictness

For $j\ge0$,

```math
\max_{0\le r\le1}(1-r)r^j=\frac1{C^*(j+1)},\quad\text{attained at } r=\tfrac j{j+1}.\tag{9.1}
```

For $w=1/z$ one has $(|z|-1)\Vert (z-A)^{-1}\Vert =(1-|w|)\Vert (I-wA)^{-1}\Vert$. So $K(A)=\sup_{|w|<1}(1-|w|)\Vert (I-wA)^{-1}\Vert$ if the spectral radius is at most 1.

**9.1. Proof of Theorem 1(b)** (Nikolski [N, 2.10.4(4)]). For $n=1$ take $A=0$. For $n\ge2$ choose $J$ with $J^n=0\ne J^{n-1}$ and let $t>0$. By (9.1), $K(tJ)\le\sum_{j<n}t^j\Vert J^j\Vert /C^*(j+1)$. Hence

```math
\frac{\|(tJ)^{n-1}\|}{K(tJ)}\ge\frac{\|J^{n-1}\|}{\sum_{j<n}t^{j-n+1}\|J^j\|/C^*(j+1)}\longrightarrow C^*(n)\qquad(t\to\infty).\ \square
```

**Lemma 11.** Let $n\ge2$, $m\ge1$, $0\le r_i<1$, and let $h_{n-1}$ be the complete homogeneous symmetric polynomial of degree $n-1$. Then

```math
C^*(n)\,h_{n-1}(r_1,\dots,r_m)\prod_{i=1}^m(1-r_i)\le(4/e)^{m-1}.
```

*Proof.* By continuity let the $r_i$ be distinct. Put $A_i=\frac1{1-r_i}\ge1$, so $r_i-r_j=\frac{A_i-A_j}{A_iA_j}$. From $h_{n-1}(r)=\sum_ir_i^{n+m-2}\prod_{j\ne i}(r_i-r_j)^{-1}$ we get

```math
h_{n-1}(r)\prod_i(1-r_i)=\sum_i\frac{f(A_i)}{\prod_{j\ne i}(A_i-A_j)},\qquad f(A)=\frac{(A-1)^{n+m-2}}{A^n}.
```

The right side is the divided difference $f[A_1,\dots,A_m]=f^{(m-1)}(\xi)/(m-1)!$ for some $\xi\ge1$. Let all $A_i$ tend to $\xi$ in the same identity. With $s=1-1/\xi$ this shows that the value is $h_{n-1}(s,\dots,s)(1-s)^m=\binom{n+m-2}{m-1}s^{n-1}(1-s)^m$. The maximum over $s$ is at $s=\frac{n-1}{n+m-1}$. So the left side of the lemma is at most

```math
L_m=n^n\binom{n+m-2}{m-1}\frac{m^m}{(n+m-1)^{n+m-1}} .
```

Here $L_1=1$ and $\dfrac{L_{m+1}}{L_m}=\Bigl(1+\dfrac1m\Bigr)^{m+1}\Bigl(1-\dfrac1{n+m}\Bigr)^{n+m}<\dfrac4e$, because the first factor decreases in $m$ from the value 4. $\square$

**9.2. Proof of Theorem 1(c).** Fix $K\ge4/e$. Let $J$ be the nilpotent Jordan block with $J^jx=e_{j+1}$ for $x=e_1$, $0\le j<n$, and $J^n=0$. Let $\varphi$ be the linear functional with $\varphi(J^jx)=0$ for $j<n-1$ and $\varphi(J^{n-1}x)=C^*(n)K$. For $w\in\mathbb D$ put $T_w=\frac{1-|w|}K(I-wJ)^{-1}$. For $m\ge1$,

```math
T_{w_1}\cdots T_{w_m}x=\sum_{d<n}s_dJ^dx,\qquad s_d=K^{-m}h_d(w_1,\dots,w_m)\prod_i(1-|w_i|).
```

* All $|s_d|\le1$, because $\sum_dh_d(|w_1|,\dots,|w_m|)=\prod_i(1-|w_i|)^{-1}$ and $K\ge1$.
* $|\varphi(T_{w_1}\cdots T_{w_m}x)|=C^*(n)K|s_{n-1}|\le K^{1-m}(4/e)^{m-1}\le1$ by Lemma 11. Also $\varphi(x)=0$.

Let $B$ be the closed absolutely convex hull of $x$ and all these products. It is bounded. It spans $\mathbb C^n$, since $T_wx$ is a multiple of $\sum_dw^dJ^dx$ and $n$ distinct $w$ give a Vandermonde basis. So $B$ is the closed unit ball of a norm. In this norm:

* $T_wB\subset B$, so $(1-|w|)\Vert (I-wJ)^{-1}\Vert \le K$ for all $w\in\mathbb D$, that is $K(J)\le K$.
* $\Vert x\Vert \le1$ and $\Vert \varphi\Vert \le1$, so $\Vert J^{n-1}\Vert \ge|\varphi(J^{n-1}x)|=C^*(n)K$.

With (a), $C^*(n)K\le\Vert J^{n-1}\Vert \le C^*(n)K(J)\le C^*(n)K$, so equality holds throughout. The last claim of (c) follows from (a). $\square$

**9.3. Proof of Theorem 1(d).** Let $n\ge2$ and suppose $\sup_k\Vert A^k\Vert =C^*(n)K$ with $K=K(A)$. By Theorem 2 this forces $\Vert A^{n-1}\Vert =C^*(n)K$. Choose unit $x$ and $\varphi$ with $\varphi(A^{n-1}x)=C^*(n)K$. Let $\rho=\frac{n-1}n$ and $h(w)=\frac{1-\rho}K\varphi((I-\rho wA)^{-1}x)$. Then $|h|\le1$ on $\mathbb T$ and $\hat h(n-1)=1$. By Parseval all other coefficients vanish, so $\varphi(A^jx)=0$ for $j\ne n-1$.

Let $s\in\mathbb C\setminus\lbrace 0\rbrace$ and $y=x+sAx$. Then $\varphi((I-wA)^{-1}y)=C^*(n)K(w^{n-1}+sw^{n-2})$. The modulus is at most $K\Vert y\Vert /(1-|w|)$. At $w=\rho s/|s|$ this gives

```math
\|x+sAx\|\ge C^*(n)(1-\rho)\rho^{n-2}(\rho+|s|)=1+\tfrac n{n-1}|s| .
```

Note that $Ax\ne0$, since $Ax=0$ gives $1\ge1+\frac n{n-1}|s|$ for $s\ne0$. If the norm is real-differentiable at $x$, the derivative in the real directions $Ax$ and $-Ax$ has opposite signs. Both would have to be at least $\frac n{n-1}$, a contradiction. $\square$

## 10. What `verify.py` checks

`verify.py` uses only the standard library and rational arithmetic. Run `python3 -I -B verify.py`; it takes a few seconds. The proof above does not depend on it.

* **Proved symbolically:** the algebraic identities of Sections 2, 4, 6, 7, that is (4.1), the pencil expansion, (4.3), (4.4), (6.1) to (6.3), Lemma 9 and the harmonic measure antiderivative, as polynomial identities. The polynomial inequalities behind B1 and B3 are checked for all $n\ge2$ by positivity of coefficients.
* **Tested exactly on examples:** Lemmas 6, 7, 9, 10, (5.1), (7.1) and Proposition 4 on several hundred rational functions. The bound $|g|\le1$ is certified by construction or by Sturm's theorem. Some of these functions are close to extremal: they reach 99% of equality in Lemma 9 and 87% of the bound in Proposition 4.
* **Tested on ranges:** Lemma 5, the final comparison for $2\le n\le11$ and all $N$ from $n+1$ past $N_0$, the last step of Lemma 10(iii), Lemma 11, the construction in 9.2, and Theorem 2 on explicit matrices.
* **Negative controls:** false variants, such as a constant below $C^*(n)$, are rejected.

Tests on examples are evidence, not proof. The integrations, the maximum principle, the mean value theorem and the limits are proved only in the text.

## 11. Credits, novelty and limits

* **Known ingredients.** The Cauchy formula approach is due to Laptev, Tadmor, LeVeque and Trefethen, and Spijker (history in [LT], [WT]); arbitrary-norm extensions appear in [DKS] and [BS]. Lemma 6 is in [AZ]. The lower bound $C(n)\ge C^*(n)$ is due to [DKS] and [K], with the arbitrary-norm formulation in [N]. The $k\le n-1$ half of Theorem 2 is of classical Cauchy-integral type.
* **New, as far as I could find.** The half shift and Theorem 3, the loss inequality of Lemma 9, Proposition 4, Theorem 1(a) for $n\ge4$, a computer free proof for $n=3$, and Theorem 1(c), (d). On 27 December 2026 I searched arXiv, GitHub and the web for an all dimension result or an equivalent of Theorem 3 and found none. A search cannot exclude unpublished or differently phrased work.
* **Not verified by me.** I did not rerun the Lean or C++ code of [TM]. I did not read Spijker's 1991 paper directly; its statement is quoted from [WT] and [CTY].
* **Formalization and companion upgrades.** All main theorems of this note, together with the exact attainment threshold $K_0(n)=4(n/(n+1))^{n+1}$, the explicit uniform gap $\delta_n=(6n-11)/(66n(2n-1))$, and the continuous-time exponential bound $\sup_{t\ge0}\Vert e^{tA}\Vert\le e(n-\frac12-\frac1{16n})K_+(A)$, are machine-verified in Lean 4 + Mathlib in [formalization/kreiss](../../formalization/kreiss/README.md) (23 exported theorems, 0 `sorry`, standard axioms only); see [IMPROVEMENTS.md](IMPROVEMENTS.md) for the companion proofs.
* **Not claimed and literature caveat.** Independent human peer review has not yet taken place. Full texts of [DKS], [K] (beyond its abstract), and the thesis/report "About stability estimates and resolvent conditions" were not accessible online during the literature audit and should be checked in a library before claiming priority on Theorem 1(c), the threshold $K_0(n)$, or the continuous-time bound. The sharp constant for $e^{tA}$ and fixed-small-$K$ Euclidean bounds remain open.

## References

* [AZ] A. Aziz-Ul-Auzeem and B. A. Zarger, Some properties of rational functions with prescribed poles, Canad. Math. Bull. 42 (1999), 417-426. https://doi.org/10.4153/CMB-1999-049-0
* [CTY] N. Chalmoukis, G. Tsikalas and D. Yakubovich, Operators with small Kreiss constants, arXiv:2512.10025.
* [BS] N. Borovykh and M. N. Spijker, Resolving the resolvent condition in the Kreiss matrix theorem, Linear Algebra Appl. 311 (2000), 1-14.
* [DKS] J. L. M. van Dorsselaer, J. F. B. M. Kraaijevanger and M. N. Spijker, Linear stability analysis in the numerical solution of initial value problems, Acta Numerica 2 (1993), 199-237.
* [K] J. F. B. M. Kraaijevanger, Two counterexamples related to the Kreiss matrix theorem, BIT 34 (1994), 113-119.
* [LT] R. J. LeVeque and L. N. Trefethen, On the resolvent condition in the Kreiss matrix theorem, BIT 24 (1984), 584-591.
* [N] N. Nikolski, Sublinear dimension growth in the Kreiss matrix theorem, Algebra i Analiz 25:3 (2013), 3-51; St. Petersburg Math. J. 25 (2014), 361-396.
* [S] M. N. Spijker, On a conjecture by LeVeque and Trefethen related to the Kreiss matrix theorem, BIT 31 (1991), 551-555.
* [TM] truth-mines, C(3) = 27/4 (December 2026). https://github.com/tomato414941/truth-mines/pull/783
* [WT] E. Wegert and L. N. Trefethen, From the Buffon needle problem to the Kreiss matrix theorem, Amer. Math. Monthly 101 (1994), 132-139.
