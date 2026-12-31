# Sublinear dimension growth in the Kreiss matrix theorem at a fixed Kreiss constant

For a matrix $A\in\mathbb C^{N\times N}$ and a norm, let $K(A)=\sup_{|z|>1}(|z|-1)\Vert (z-A)^{-1}\Vert$. Let $P(N,K)$ be the supremum of $\Vert A^n\Vert_2$ over $n\ge0$ and all $A\in\mathbb C^{N\times N}$ with $K(A)\le K$ in the **Euclidean** norm. 

## 0. Results and status

**Theorem 1.** Let $A\in\mathbb C^{N\times N}$ have Euclidean Kreiss constant at most $K$. Then

```math
\boxed{\ \sup_{n\ge0}\|A^n\|_2\le 142\,K^2\,N^{\,1-\varepsilon(K)},\qquad \varepsilon(K)=\frac{1}{10^4K^2}.\ }
```

So $P(N,K)=o(N)$ for every fixed $K$. This is the statement conjectured by Nikolski for bounded Kreiss constant. $A$ is arbitrary: no diagonalizability, no condition on the spectrum.

**Theorem 2 (uniformly convex norms).** Let $\Vert \cdot\Vert$ be a norm on $\mathbb C^N$, and let $\delta$ be the modulus of convexity of the norm or of its dual norm. Put $\sigma(K)=\min\lbrace \delta(\frac{27}{50K}),\frac1{27}\rbrace$. If $\sigma(K)>0$ and $K(A)\le K$, then

```math
\sup_{n\ge0}\|A^n\|\le142\,K^2N^{1-\sigma(K)/317}.
```

The exponent depends only on $K$ and the modulus, not on $N$. Some convexity is necessary: for general norms the growth is linear at fixed $K$ (for example $C^*(N)K$ for every $K\ge4/e$, by our earlier theorem).

**Corollary 3.** In both theorems:

* (a) $N$ may be replaced by the degree of the minimal polynomial of $A$. This also covers algebraic operators on infinite-dimensional Hilbert spaces.
* (b) $\Vert A^n\Vert \le223K^2(n+1)^{1-\varepsilon}$, in any dimension, also infinite.
* (c) If $\mathrm{Re}\,z\,\Vert (z-B)^{-1}\Vert_2\le K$ for $\mathrm{Re}\,z>0$, then $\sup_{t\ge0}\Vert e^{tB}\Vert_2\le142K^2N^{1-\varepsilon(K)}$.

**What is known, and the picture that results** (literature checked 31 December 2026).

| Range | Lower bound for $P(N,K)$ | Upper bound for $P(N,K)$ |
|---|---|---|
| $K=1$ | $2$ for $N\ge2$ | $2$ (classical, Section 5) |
| every $K>1$ | $c\,N^{\beta(K)}$, $\beta(K)=\frac{K-1}{C+K-1}$ (Lorist, Meyries, Veraar, arXiv:2608.06272, Thm 1.6) | before: $eKN$ (Spijker). **Now: $142K^2N^{1-10^{-4}/K^2}$** |
| $K>\pi+1$ | $\frac15N^{1-2/K}$ (Nikolski) | same |

* So for every $K>1$ the growth is polynomial with exponent strictly between $0$ and $1$. The exponent must tend to $1$ as $K\to\infty$. The gap below $1$ is at least $c/K^2$ (here) and at most $2/K$ (Nikolski).
* Nikolski (Algebra i Analiz 25 (2013)) proved sublinear growth for *diagonalizable* matrices with *unimodular* spectrum on uniformly convex spaces, with $\varepsilon$ depending on a basis constant of the eigenvectors. Chalmoukis, Tsikalas and Yakubovich (arXiv:2512.10025v2, Section 6) record the general conjecture as open and say that general matrices are "out of reach of Nikolski's methods". (Nikolski's paper itself could not be downloaded; it is quoted through that source.)
* Arnold (arXiv:2608.13397v4) proved $\Vert T^n\Vert \le C(n+1)^{1-\varepsilon}$, $\varepsilon\sim c/K^2$, for Kreiss bounded operators on Hilbert spaces. That is a gap in the **power**, the Hilbert case of 3(b). It says nothing for $n\gg N$, which is the regime of the matrix problem. We found no earlier dimension bound for general matrices.

**Note on $K=1$.** In the Euclidean norm, $K(A)=1$ is equivalent to numerical radius at most $1$, so $P(N,1)=2$ for $N\ge2$ (classical; Section 5). The open regime was fixed $K>1$.

**Not claimed.** The exponent is not claimed to be optimal. We do not show that the best exponent tends to $0$ as $K\to1^+$. The proof is not formalized in Lean.

**Idea.** Spijker's lemma counts critical points: a rational function of degree $N$ has $O(N)$ of them on a circle. So $\Vert A^n\Vert$ is controlled by a sum of resolvent norms $\Vert (z_j-A)^{-1}x\Vert$ over only $O(N)$ points $z_j$. The trivial bound of that sum is linear. We prove that it is sublinear (Proposition 2). By duality it is the norm of a sum of $J$ vectors. A resolvent at a point close to a cluster of the $z_j$ acts almost as a projection that separates the cluster from the far points. Hence the two partial sums make a definite angle, and strict convexity gives a fixed gain at every step of an induction on $J$.

## 1. Setting

$X$ is a complex Banach space, $T$ a bounded operator on $X$ with $\Vert (z-T)^{-1}\Vert \le\frac K{|z|-1}$ for $|z|>1$. Letting $z\to\infty$ gives $K\ge1$. $X^*$ is the dual, $V'$ the Banach adjoint, which is linear in $V$. The modulus of convexity of $X^*$ is

```math
\delta(\epsilon)=\inf\{1-\tfrac12\|a+b\|:\|a\|=\|b\|=1,\ \|a-b\|\ge\epsilon\},\qquad \sigma=\min\{\delta(\tfrac{27}{50K}),\tfrac1{27}\}.
```

We assume $\sigma>0$ and put $\varepsilon=\sigma/317$, $p=1-\varepsilon$.

Fix $0<s\le1$. For $\theta\in\mathbb R/2\pi\mathbb Z$ let

```math
v_\theta=s\,(z-T)^{-1},\quad z=(1+s)e^{i\theta},\qquad\|v_\theta\|\le K .
```

Let $d(\cdot,\cdot)\le\pi$ be the angular distance. A finite set $E$ of angles is *separated* if its points have pairwise distance at least $s$. Define
$$b(J)=\sup\Bigl\{\sum_{\theta\in E}\|v_\theta x\|:\ E\text{ separated},\ |E|\le J,\ \|x\|\le1\Bigr\}
=\sup\Bigl\{\Bigl\|\sum_{\theta\in E}v_\theta'y_\theta\Bigr\|:\ E\text{ separated},\ |E|\le J,\ y_\theta\in X^*,\ \|y_\theta\|\le1\Bigr\}.$$
The two expressions agree by duality. Trivially $b(J)\le KJ$.

**Proposition 2.** $b(J)\le4K\,J^{p}$ for all $J\ge1$, uniformly in $0<s\le1$.

## 2. Two lemmas

For $\zeta=e^{i\varphi}$ and $t>0$ put $P=t\zeta(z'-T)^{-1}$ with $z'=(1+t)\zeta$. Then $\Vert P\Vert \le K$.

**Lemma 1.** If $z=(1+s)e^{i\theta}\ne z'$ then

```math
v_\theta P=\frac{t\zeta}{z'-z}\,v_\theta-\frac{s}{z'-z}\,P,\qquad \tfrac2\pi d\le|\zeta-z|\le s+d,\quad d=d(\theta,\varphi).
```

*Proof.* The identity is the resolvent identity $(z-T)^{-1}(z'-T)^{-1}=\frac{(z-T)^{-1}-(z'-T)^{-1}}{z'-z}$ times $s\,t\zeta$. The upper estimate is the triangle inequality with $|e^{i\theta}-\zeta|\le d$. For the lower one, $|re^{id}-1|^2-|e^{id}-1|^2=(r-1)(r+1-2\cos d)\ge0$ for $r\ge1$, and $|e^{id}-1|=2\sin\frac d2\ge\frac2\pi d$. $\square$

**Lemma 2 (selection).** Let $E$ be separated with $|E|=J\ge680$, and $J_1=\lfloor J/340\rfloor\ge2$. There are a point $\varphi$, a length $\ell\ge s(J_1-1)\ge s$ and a partition $E=E_1\sqcup E_M\sqcup E_f$ with

* $|E_1|=J_1\ge J/510$ and $d(\theta,\varphi)\le\ell/2$ on $E_1$,
* $|E_f|\ge J/2$ and $d(\theta,\varphi)\ge85\ell$ on $E_f$.

*Proof.* Let $I$ be a closed arc of minimal length $\ell$ among those containing at least $J_1$ points of $E$, and $\varphi$ its centre. By minimality it contains exactly $J_1$ points: these form $E_1$. Separation gives $\ell\ge s(J_1-1)$. A half-open arc of length $\ell$ contains at most $J_1$ points, since $J_1+1$ points in it would give a shorter closed arc with $J_1$ points. The open arc $\lbrace d(\cdot,\varphi)<85\ell\rbrace$ is covered by $170$ half-open arcs of length $\ell$, so it contains at most $170J_1\le J/2$ points. In particular $85\ell<\pi$ (otherwise $170$ half-open arcs of length $\ell$ would cover the whole circle and force $|E|\le J/2$). Let $E_f$ be the points with $d\ge85\ell$ and $E_M$ the rest. Finally $\lfloor x\rfloor\ge\frac23x$ for $x\ge2$. $\square$

## 3. Proof of Proposition 2

Put $B=4K$. We prove $b(J)\le BJ^p$ by strong induction.

**Base.** For $J<680$, $b(J)\le KJ=KJ^\varepsilon J^p\le BJ^p$, because $680^\varepsilon<4$.

**Step.** Let $J\ge680$ and suppose the claim holds for smaller values. Suppose it fails for $J$. Then there are a separated $E$ with $|E|=J$ (a smaller set is excluded by the induction hypothesis) and $\Vert y_\theta\Vert \le1$ with $\Vert W\Vert >BJ^p$ for $W=\sum_Ev_\theta'y_\theta$. Take $E_1,E_M,E_f,\varphi,\ell$ from Lemma 2, let $J_i=|E_i|$, and write

```math
W=w_1+w_M+w_f,\quad w_i=\sum_{E_i}v_\theta'y_\theta,\quad u_i=\|w_i\|,\quad A_i=BJ_i^p,\quad \mathsf A=A_1+A_M+A_f .
```

All $J_i<J$, so $u_i\le A_i$. By concavity $\mathsf A\le3^{\varepsilon}BJ^p$. Let $\delta_0=\sigma/288$. Since $288\ln3<317$, $3^\varepsilon(1-\delta_0)\le e^{\varepsilon\ln3-\delta_0}\le1$. Therefore

```math
\|W\|>(1-\delta_0)\mathsf A,\qquad\text{hence}\qquad\sum_i(A_i-u_i)<\delta_0\mathsf A. \tag{3.1}
```

*Sizes.* $\frac{A_1}{\mathsf A}\ge\frac{(J_1/J)^p}{3^\varepsilon}\ge\frac1{510\cdot3^\varepsilon}$ and $\frac{A_f}{\mathsf A}\ge\frac1{2\cdot3^{\varepsilon}}$. With $\delta_0\le\frac1{27\cdot288}$, (3.1) gives

```math
u_1\ge0.934\,A_1,\qquad u_f\ge0.999\,A_f. \tag{3.2}
```

Also $A_1\le A_f$ and $u_1\le A_1\le B(J/340)^p<0.999\,B(J/2)^p\le u_f$.

*Separation.* Use Lemma 1 with this $\varphi$ and $t=9\ell$. Put $\tau=u_1/u_f$.

Near points, $\theta\in E_1$: $|\zeta-z|\le s+\frac\ell2\le\frac32\ell=\frac t6$. As $z'-z=t\zeta+(\zeta-z)$, we get $|z'-z|\ge\frac{15}2\ell$ and $\bigl|\frac{t\zeta}{z'-z}-1\bigr|\le\frac{1/6}{5/6}=\frac15$.

Far points, $\theta\in E_f$: $|z'-z|\ge\frac2\pi d-9\ell\ge(\frac2\pi-\frac9{85})d\ge0.53\,d$, and $\bigl|\frac{t\zeta}{z'-z}\bigr|\le\frac{9}{170/\pi-9}\le\frac15$.

Taking adjoints in Lemma 1, $P'v_\theta'=(v_\theta P)'=\frac{t\zeta}{z'-z}v_\theta'-\frac s{z'-z}P'$. Scalars of modulus at most $\frac15$ can be absorbed in $y_\theta$, so the induction hypothesis bounds the first type of error:

```math
\|P'w_1-w_1\|\le\tfrac15A_1+K\sum_{E_1}\frac s{|z'-z|},\qquad \|P'w_f\|\le\tfrac15A_f+K\sum_{E_f}\frac s{|z'-z|}.
```

* First sum: $J_1\le\frac\ell s+1\le\frac{2\ell}s$, so it is at most $\frac{2\ell}{s}\cdot\frac{2s}{15\ell}=\frac4{15}$. Since $J_1\ge2$, $\frac{4K/15}{u_1}\le\frac{4/15}{0.934\cdot4\cdot2^p}\le0.036$.
* Second sum: on each side of $\varphi$ the distances are at least $85s,86s,87s,\dots$, so it is at most $\frac2{0.53}\sum_{j=85}^{84+J}\frac1j\le\frac2{0.53}\ln(1+\frac J{84})$. As $u_f\ge0.999\cdot4K(J/2)^p$ and $\ln(1+\frac J{84})/(J/2)^p$ decreases for $J\ge680$, $K$ times this sum is at most $0.007\,u_f$.

With (3.2),

```math
\Delta:=\|P'w_1-w_1\|+\tau\|P'w_f\|\le\Bigl(\frac{0.2}{0.934}+0.036+\frac{0.2}{0.999}+0.007\Bigr)u_1<0.46\,u_1 .
```

Now $K\Vert w_1-\tau w_f\Vert \ge\Vert P'(w_1-\tau w_f)\Vert \ge u_1-\Delta\ge0.54\,u_1$, that is

```math
\Bigl\|\frac{w_1}{u_1}-\frac{w_f}{u_f}\Bigr\|\ge\frac{27}{50K}. \tag{3.3}
```

*Gain.* By (3.3) and the definition of $\delta$, $\bigl\Vert \frac{w_1}{u_1}+\frac{w_f}{u_f}\bigr\Vert \le2-2\sigma$. As $u_1\le u_f$,

```math
\|w_1+w_f\|\le u_1\Bigl\|\frac{w_1}{u_1}+\frac{w_f}{u_f}\Bigr\|+(u_f-u_1)\le u_1+u_f-2\sigma u_1 .
```

Hence $\Vert W\Vert \le\mathsf A-2\sigma u_1$. With (3.1), $2\sigma u_1<\delta_0\mathsf A=\frac{\sigma\mathsf A}{288}$. But (3.2) gives $2u_1\ge\frac{2\cdot0.934}{510\cdot3^\varepsilon}\mathsf A>\frac{\mathsf A}{288}$. This is a contradiction. $\square$

**Hilbert space.** Here $\delta(\epsilon)=1-\sqrt{1-\epsilon^2/4}\ge\epsilon^2/8$, so $\delta(\frac{27}{50K})\ge\frac{0.27^2}{2K^2}=\frac{0.03645}{K^2}$. This is below $\frac1{27}$. So $\sigma\ge\frac{0.03645}{K^2}$ and $\varepsilon=\frac\sigma{317}\ge\frac1{10^4K^2}$.

## 4. Proof of Theorems 1 and 2 and of Corollary 3

Assume first that $X^*$ is uniformly convex. Let $m$ be the degree of the minimal polynomial of $A$, $m\le N$. Let $n\ge0$, $s=\frac1{n+1}$, $\Vert x\Vert =\Vert y\Vert =1$ with $y\in X^*$, and

```math
f(\theta)=\langle(z-A)^{-1}x,y\rangle=\sum_{k\ge0}\frac{\langle A^kx,y\rangle}{(1+s)^{k+1}}e^{-i(k+1)\theta},\qquad z=(1+s)e^{i\theta}.
```

Comparing Fourier coefficients of $f'$,

```math
|\langle A^nx,y\rangle|\le\frac{(1+s)^{n+1}}{n+1}\cdot\frac1{2\pi}\int_0^{2\pi}|f'|\,d\theta. \tag{4.1}
```

Since $\int_0^{2\pi}|\mathrm{Re}(e^{-i\alpha}w)|d\alpha=4|w|$,

```math
\int_0^{2\pi}|f'|\,d\theta=\frac14\int_0^{2\pi}\mathrm{TV}(u_\alpha)\,d\alpha\le\frac\pi2\sup_\alpha\mathrm{TV}(u_\alpha),\qquad u_\alpha=\mathrm{Re}(e^{-i\alpha}f). \tag{4.2}
```

**Few critical points.** $f$ is a rational function of $\omega=e^{i\theta}$ of degree at most $m$, without poles on $|\omega|=1$. On the circle $\bar f$ is also rational in $\omega$ of degree at most $m$. So $u_\alpha$ is rational in $\omega$ of degree at most $2m$, and it is constant or has at most $4m-2$ critical points on the circle.

**Occupied arcs.** Let $Q=\lfloor2\pi/s\rfloor\ge6$ and divide the circle into $Q$ equal half-open arcs, of length $L\in[s,\frac76s]$. Fix $\alpha$ with $u_\alpha$ not constant. Call an arc occupied if it contains a critical point of $u_\alpha$. The number $J$ of occupied arcs satisfies $J\le\min(4m,Q)$. For an arc $a$ let $r_a=\max_{\bar a}\Vert (z-A)^{-1}x\Vert$.

$\mathrm{TV}(u_\alpha)$ is the sum of $|u_\alpha(c')-u_\alpha(c)|$ over cyclically consecutive critical points $c,c'$.

* If the segment from $c$ to $c'$ stays in one arc $a$, use $\int|f'|$ over it. These segments are disjoint.
* Otherwise use $|f(c)|+|f(c')|$. Each occupied arc contributes at most two such terms.

Now $|f|\le\Vert (z-A)^{-1}x\Vert$ and $|f'|=|z\langle(z-A)^{-2}x,y\rangle|\le\frac{(1+s)K}s\Vert (z-A)^{-1}x\Vert$. So

```math
\mathrm{TV}(u_\alpha)\le\sum_{a\text{ occupied}}\Bigl(L\frac{(1+s)K}s+2\Bigr)r_a\le\Bigl(\frac73K+2\Bigr)\sum_{a\text{ occupied}}r_a .
```

**Use of Proposition 2.** Choose $\theta_a\in\bar a$ where $r_a$ is attained. The arcs split into at most three classes without cyclically adjacent members. Within a class the $\theta_a$ have distance at least $L\ge s$. So $\sum_ar_a\le\frac3s\,b(J)\le\frac{12K}sJ^p$. As $K\ge1$, $\mathrm{TV}(u_\alpha)\le\frac{13}3\cdot12\,K^2J^p/s=52K^2J^p(n+1)$. Insert this in (4.2) and (4.1), with $(1+s)^{n+1}\le e$:

```math
|\langle A^nx,y\rangle|\le\frac e4\cdot52\,K^2J^p=13e\,K^2J^p .
```

With $J\le4m$ this is at most $52e\,K^2m^p\le142K^2m^p$. With $J\le Q\le2\pi(n+1)$ it is at most $26\pi e\,K^2(n+1)^p\le223K^2(n+1)^p$. This second estimate does not use that the dimension is finite, since $u_\alpha$ then may have more critical points but there are only $Q$ arcs. (For a general bounded operator $f$ is real analytic, so $u_\alpha$ is constant or has finitely many critical points.)

This proves Theorem 1, Theorem 2 for a uniformly convex dual norm, and Corollary 3(a),(b) in that case. If instead $X$ is uniformly convex, it is reflexive. Apply the result to $A'$ on $X^*$, whose dual is $X$: $K(A')=K(A)$, $\Vert A'^n\Vert =\Vert A^n\Vert$, and the minimal polynomials agree.

**Corollary 3(c).** For $h>0$ let $T_h=(I-hB)^{-1}$. For $|z|>1$, $(z-T_h)^{-1}=\frac1z+\frac1{z^2}\bigl((1-\frac1z)-hB\bigr)^{-1}$ and $\mathrm{Re}(1-\frac1z)\ge1-\frac1{|z|}$. So $(|z|-1)\Vert (z-T_h)^{-1}\Vert \le1-\frac1{|z|}+\frac K{|z|}\le K$. Theorems 1 and 2 bound all powers of $T_h$ (in both the Euclidean and uniformly convex settings), and $e^{tB}=\lim_jT_{t/j}^j$. $\blacksquare$

**Remark (superreflexive spaces).** Such a space has an equivalent uniformly convex norm. If the distortion is $D$, the Kreiss constant changes by at most the factor $D$. So for each superreflexive $X$ and each $K$ there are $C$ and $\varepsilon>0$ with $\Vert T^n\Vert \le C\min(m,n+1)^{1-\varepsilon}$ for all $T$ on $X$ with $K(T)\le K$ and minimal polynomial of degree $m$ ($m=\infty$ allowed).

## 5. The case $K=1$

For $\Vert x\Vert =1$, $K(A)\le1$ gives $\Vert (z-A)x\Vert^2\ge(|z|-1)^2$. With $z=re^{i\theta}$ this is $r^2-2r\,\mathrm{Re}\,e^{-i\theta}\langle Ax,x\rangle+\Vert Ax\Vert^2\ge r^2-2r+1$. Divide by $2r$ and let $r\to\infty$: $\mathrm{Re}\,e^{-i\theta}\langle Ax,x\rangle\le1$ for all $\theta$. So the numerical radius $w(A)$ is at most $1$. Conversely $w(A)\le1$ gives $\Vert (z-A)^{-1}\Vert \le\frac1{|z|-1}$. By Berger's theorem $\Vert A^n\Vert \le2w(A^n)\le2$. The matrix $\begin{pmatrix}0&2\\0&0\end{pmatrix}$ has $w=1$ and norm $2$. Hence $P(N,1)=2$ for $N\ge2$. This is classical.

## 6. Consistency checks and open points

* **Large $K$.** For fixed $N$ and $K\to\infty$ the exponent tends to $1$, in agreement with $\sup_K P(N,K)/K\sim eN$. The factor $K^2$ is not optimal, and Spijker's bound $eKN$ is better unless $N$ is very large: Theorem 1 improves it only when $N^{\varepsilon(K)}>\frac{142K}{e}$. The result is about the growth order in $N$, not about moderate $N$.
* **Necessity of convexity.** In $\ell^1$ and $\ell^\infty$ the unit sphere contains segments, the gain in Section 3 disappears, and linear growth at fixed $K$ does occur.
* **Open.** The exact exponent (between $1-2/K$ and $1-10^{-4}K^{-2}$ for $K>\pi+1$), and its limit as $K\to1^+$.

## 7. Verification

`python3 verify_nikolski.py` (standard library only). In exact rational arithmetic it checks every numerical constant of Sections 3 and 4 in the worst case, the identity of Lemma 1 over $\mathbb Q(i)$, and Lemma 2 on 60 adversarial point sets. In floating point it tests the separation inequality, the critical point count, the variation bound and the final bounds on sample matrices. The floating point part is illustration, not proof.
