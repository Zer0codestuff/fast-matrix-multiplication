# Improvements to the sharp Kreiss theorem

Notation is that of `PROOF.md`. Results 1 to 3 are also proved in Lean in [formalization/kreiss](../../formalization/kreiss/README.md) (no `sorry`, standard axioms only). Parts marked "text only" are not formalized.

## 1. The exact threshold in Theorem 1(c)

Let $K_0(n)=4\left(\frac n{n+1}\right)^{n+1}$. So $K_0(2)=\frac{32}{27}$, $K_0(3)=\frac{81}{64}$, $K_0(4)=\frac{4096}{3125}$. The sequence increases to $4/e$ and never reaches it.

**Theorem A.** Let $n\ge2$ and $K\in\mathbb R$. There are a norm on $\mathbb C^n$ and a matrix $A$ with $K(A)=K$ and $\sup_k\Vert A^k\Vert =C^*(n)K$ if and only if $K\ge K_0(n)$. (Lean: `attained_iff`.)

*Sufficiency.* Only two facts about $4/e$ are used in 9.2: $K\ge1$ and $L_m\le K^{m-1}$ for $m\ge1$, with $L_m$ from Lemma 11. By that proof

```math
\frac{L_{m+1}}{L_m}=\Bigl(1+\frac1m\Bigr)^{m+1}\Bigl(1-\frac1{n+m}\Bigr)^{n+m}=:R(m).
```

$R$ is nonincreasing in $m$. With $u(x)=\frac1x-\log(1+\frac1x)$, which is decreasing, $(\log R)'(m)=u(n+m-1)-u(m)\le0$. Hence $L_m\le R(1)^{m-1}$, and $R(1)=4(1-\frac1{n+1})^{n+1}=K_0(n)$. Finally $K_0(n)>1$: it is at least $\frac{32}{27}$, because $(1-\frac1x)^x$ increases. So the construction in 9.2 works verbatim for $K\ge K_0(n)$.

*Necessity.* Let $\sup_k\Vert A^k\Vert =C^*(n)K$, $K=K(A)$. By 9.3 there are unit $x,\varphi$ with $\varphi(A^{n-1}x)=C^*(n)K$ and $\varphi(A^jx)=0$ for all $j\ne n-1$. For $0<s<1$ the two-fold product gives

```math
C^*(n)K\cdot n s^{n-1}=\varphi\bigl((I-sA)^{-2}x\bigr)\le\frac{K^2}{(1-s)^2}.
```

At $s=\frac{n-1}{n+1}$ this is $K\ge C^*(n)\,n\,s^{n-1}(1-s)^2=K_0(n)$. $\square$

**Corollary (text only).** Let $M_n(K)$ be the supremum of $\Vert A^k\Vert$ over all $k$, all norms on $\mathbb C^n$ and all $A$ with $K(A)\le K$. Then $M_n(K)=C^*(n)K$ for $K\ge K_0(n)$, and $M_n(K)<C^*(n)K$ for $1\le K<K_0(n)$.

*Proof of the second claim.* Suppose equality. Powers $k\ge n$ are at most $(C^*(n)-\delta_n)K$ and powers $k\le n-2$ are at most $C^*(n-1)K$. So there are norms $\Vert \cdot\Vert_i$ and matrices $A_i$ with $K(A_i)\le K$ and $\Vert A_i^{n-1}\Vert_i\to C^*(n)K$. By an Auerbach basis we may assume $|\cdot|_\infty\le\Vert \cdot\Vert_i\le|\cdot|_1$. Then the norms are equi-Lipschitz and the $A_i$ are bounded, so along a subsequence the norms converge locally uniformly to a norm and $A_i\to A$. For $|z|>1$ the inequality $\Vert (z-A_i)y\Vert_i\ge\frac{|z|-1}K\Vert y\Vert_i$ passes to the limit, so $K(A)\le K$. Also $\Vert A^{n-1}\Vert =C^*(n)K\ge C^*(n)K(A)$. By Theorem 1(a), $K(A)=K$, and Theorem A gives $K\ge K_0(n)$. $\square$

## 2. A shorter Section 8 with an explicit $\delta_n$

This is the argument found in `UniformLoss.lean`. It replaces Lemma 10(iii), Case A's use of Lemma 5(c), and Cases B1 to B3.

**Lemma B.** Let $N\ge n+1$, $k=N-1$, in the setting of Section 7. Then $E_{p}[V]\ge\frac1{8n(n-1)}$ for every zero $p$ of $P$. Hence $\Lambda\ge\frac1{16n}$.

*Proof.* Put $r(q)=\frac{1-|q|}{1+|q|}$ for $q\in\mathbb D$.

*Step 1.* On $\mathbb T$, $r(q)P_q\le1$ and $r(q)|P_q'|\le\frac12P_q$. The second holds because $\frac{|P_q'|}{P_q}=\frac{2|q||\sin\theta|}{1+|q|^2-2|q|\cos\theta}\le\frac{2|q|}{1-|q|^2}$ and $\frac{2|q|}{(1+|q|)^2}\le\frac12$. Multiply (7.2) by $P_q$ and integrate by parts:

```math
r(q)\,\nu\,(1-E_q[V])\le r(q)\nu E_q[\mathrm{Re}\,z]\le\int\mu\,dm+\tfrac12\int P_q\,dm=n .
```

This holds for every $q\in\mathbb D$, not only for zeros of $P$.

*Step 2.* If $q=tp$, $0\le t\le1$, then $r(p)P_q\le r(q)P_p$. Indeed $\frac{P_p}{r(p)}=\frac{(1+|p|)^2}{|w-p|^2}=1+\frac{2(1+\cos\theta)|p|}{1+|p|^2-2|p|\cos\theta}$ increases with $|p|\in[0,1)$.

*Step 3.* If $|p|\ge1-\frac1k$, Lemma 10(i) gives $E_p[V]\ge\frac1{16}\ge\frac1{8n(n-1)}$. Otherwise $r(p)\ge\frac1{2k-1}$.

If $k\ge2n$, let $s=\frac{2n}\nu\le1$. If $r(p)\ge s$, Step 1 gives $E_p[V]\ge\frac12$. If $r(p)<s$, choose $q=tp$ with $r(q)=s$. Steps 1 and 2 give $E_p[V]\ge\frac{r(p)}sE_q[V]\ge\frac{r(p)\nu}{4n}\ge\frac1{8n}$.

If $n\le k<2n$, Lemma 10(ii) gives $E_p[V]\ge\frac{k+1-n}{(2k-1)(k+1/2)}$. This is at least $\frac1{8n(n-1)}$. For $k=n$ the claim is $2n^2-\frac12\le8n(n-1)$. For $k\ge n+1$ use $2k^2-\frac12<8n^2\le16n(n-1)\le8n(n-1)(k+1-n)$.

Now (7.1) gives $\Lambda\ge\frac{n-1}2\cdot\frac1{8n(n-1)}=\frac1{16n}$. $\square$

If $\nu_0\le n-2$ or $g\equiv0$, (5.1) gives $\Lambda\ge\frac12>\frac1{16n}$. By (8.1), $F(N)\ge\frac83$ and Lemma 5(d), Proposition 4 holds for all $n\ge2$ with

```math
\boxed{\ \delta_n=\frac83\Bigl(\frac1{16n}-\frac1{11(2n-1)}\Bigr)=\frac{6n-11}{66\,n\,(2n-1)}\ }
```

(Lean: `full_gap`, `delta_eq`, `theorem_2_uniform`.) No $N_0$, no finite minimum, no truncated kernel, no $\arctan$ or $\cot$.

This is simpler and explicit, but not stronger for every $N$: for $N>N_0$ the old Case B3 gives $\Lambda\ge\frac1{25}$, which exceeds $\frac1{16n}$. Keep Lemma 10(iii) only if the sharper constant in 3(b) is wanted.

## 3. Continuous time

Let $K_+(A)=\sup_{\mathrm{Re}z>0}\mathrm{Re}z\,\Vert (z-A)^{-1}\Vert$. The published bound is $\sup_{t\ge0}\Vert e^{tA}\Vert \le en\,K_+(A)$.

**Theorem C.** Let $K_+(A)<\infty$.

* (a) $\sup_{t\ge0}\Vert e^{tA}\Vert \le C^*(n)K_+(A)$ for all $n\ge1$, and for $n\ge2$

```math
\sup_{t\ge0}\|e^{tA}\|\le e\Bigl(n-\frac12-\frac1{16n}\Bigr)K_+(A),\qquad e\Bigl(n-\frac12-\frac1{16n}\Bigr)<C^*(n).
```

 (Lean: `exp_bound`, `exp_bound_strict`, `exp_constant_lt`.)
* (b) (text only) For $n\ge2$ one may subtract more: $\ \sup_{t\ge0}\Vert e^{tA}\Vert \le e\Bigl(n-\dfrac12-\dfrac{n-1}{\pi^2(n-\frac12)+\pi+2}\Bigr)K_+(A)$.

For $n=2$ the constants are $2e\approx5.44$ (old), $3.9925$ (a), $3.941$ (b).

**Lemma D (transfer).** For $h>0$ let $T_h=(I-hA)^{-1}$. Then $K(T_h)\le K_+(A)$.

*Proof.* Write $M=K_+(A)$. Letting $z\to+\infty$ gives $M\ge\Vert I\Vert =1$. For $|z|>1$ a direct computation gives

```math
(z-T_h)^{-1}=\frac1z+\frac1{z^2}\bigl((1-\tfrac1z)-hA\bigr)^{-1},\qquad\mathrm{Re}\bigl(1-\tfrac1z\bigr)\ge1-\tfrac1{|z|}>0 .
```

The last inverse has norm at most $M/(1-\frac1{|z|})$. So

```math
(|z|-1)\|(z-T_h)^{-1}\|\le\Bigl(1-\frac1{|z|}\Bigr)+\frac1{|z|}M\le M .\ \square
```

*Proof of (a).* $e^{tA}=\lim_NT_{t/N}^N$. Theorem 1(a) and Lemma D bound every $\Vert T_{t/N}^N\Vert$ by $C^*(n)M$. For $n\ge2$ and $k=N\ge n$, (3.1), Lemma B and $F<e$ give

```math
\|T_{t/N}^N\|\le F(N+1)\,(n-\tfrac12-\Lambda)\,M\le e\,(n-\tfrac12-\tfrac1{16n})M .
```

The comparison with $C^*(n)$: letting $N\to\infty$ in Lemma 5(d), $C^*(n)\ge e\bigl(n-\frac12-\frac1{11(2n-1)}\bigr)$, and $11(2n-1)>16n$ for $n\ge2$. $\square$

*Proof of (b).* Take $k=N\to\infty$. A zero with $|p|\ge1-\frac1k$ has $E_p[V]\ge(1-\frac1k)^{2k}\to e^{-2}$. Any other zero has $r_0>\frac1{2k-1}$, and $r_0q$ in Lemma 10(iii) is then at least a quantity tending to $\frac1{2(n-1/2+1/\pi)}$. So $E_p[V]$ is bounded below by a quantity tending to $\beta=\frac{2}{\pi^2(n-\frac12)+\pi+2}<e^{-2}$. Hence $\liminf\Lambda\ge\frac{(n-1)\beta}2$. If $\nu_0\le n-2$, then $\Lambda\ge\frac12$, which is larger. $\square$

**What is not claimed.** The best constant $C_+(n)$ for the exponential is not determined. For every norm it is at least $\frac{n^ne^{1-n}}{(n-1)!}$: take $A=-I+sJ$ with $J^n=0\ne J^{n-1}$ and $s\to\infty$. That is of order $\sqrt n$. Kraaijevanger (1994) reports a linear lower bound for special norms. The sharp value is a good open problem.

## 4. Strictness for smooth norms, simpler and stronger

`Strictness.lean` proves more than Theorem 1(d). For a norm differentiable away from $0$, any $k\ge1$ and any $R>r(A)$,

```math
\|A^k\|<R^{k+1}\max_{|z|=R}\|(z-A)^{-1}\| .
```

So the first bound of Theorem 2 is strict for every single $k$. The proof fits in a paragraph. Let equality hold, $B=A/R$, $M=\Vert B^k\Vert$, $\varphi(B^kx)=M$ with unit $x$, $\Vert \varphi\Vert =1$. For $|w|=1$ put $F_w=w^{-k}\varphi\circ(I-wB)^{-1}$. Then $\Vert F_w\Vert \le M$, and $\mathrm{Re}F_w(x)\le M$ has circle average $M$, so $\mathrm{Re}F_w(x)=M$ for all $w$. Differentiability at $x$ makes the supporting functional unique, so $F_1=F_{-1}=:\psi$. From $\varphi=\psi\circ(I-B)$ and $(-1)^k\varphi=\psi\circ(I+B)$ we get $\psi\circ B=0$ ($k$ even) or $\psi=0$ ($k$ odd). Both give $\varphi(B^kx)=0$, a contradiction.

Keep the cone estimate of 9.3 as a remark. It gives extra information: $\Vert x+sAx\Vert \ge1+\frac n{n-1}|s|$ at an extremal $x$.
