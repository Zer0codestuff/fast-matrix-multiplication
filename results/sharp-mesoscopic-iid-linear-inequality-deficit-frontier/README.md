# Sharp mesoscopic deficit for an extremal IID linear inequality

Pure probability theorem for independent scalar nonnegative random variables. No computational sampling method, actual decisions, data, model, solver, optimization implementation, hardware performance, or fixed-sample-size exact value is claimed.

For an integer $N\ge2$ and a real $1<t<N$, write

$$
 P_N(t)=\sup_\mu \Pr[X_1+\cdots+X_{N-1}<(t-1)X_N],
$$

where the $X_i$ are independent with the same arbitrary Borel probability law on $[0,\infty)$. The law may depend on $N,t$, may have atoms and need not have moments. We determine the sharp large-sample deficit relative to the elementary exchangeability ceiling.

**Theorem.** For any sequence $N\to\infty$, $1<t<N$, set $b=N-t$, $s=\min(t,b)$, $v=tb/N$, $L=\log(t/\sqrt v)$. If $s\to\infty$ and $L=o(s)$, then

$$
 \boxed{t-NP_N(t)=(1+o(1))\sqrt{2v L}.}
$$

In particular:
- if $t/N\to\theta\in(0,1)$, then $t/N-P_N(t)\sim\sqrt{\theta(1-\theta)\log N/N}$;
- if $t\to\infty$ and $t=o(N)$, then $t-NP_N(t)\sim\sqrt{t\log t}$;
- if $b=o(N)$ and $b/\log N\to\infty$, then $t-NP_N(t)\sim\sqrt{2b\log(N/\sqrt b)}$.

Thus an arbitrary unbounded or multiscale common law cannot beat the leading deficit already attained by a law supported on two points in the entire stated mesoscopic range. No moment bounds, compact-support hypothesis, predetermined distribution, or uniform smoothness are required. The endpoint regime $b=O(\log N)$ is not covered.

## 1. Elementary identities and binomial estimates

For a fixed $N$-tuple of nonnegative numbers write $U=\sum_i X_i$, and call coordinate $i$ successful if $tX_i>U$. Let $W$ be their number and $D=t-W$. Then $D\ge0$, including when $U=0$. For $U>0$, set $A=U/t$. The exact identity
$$
  \sum_{i:\,X_i\le A} X_i+\sum_{i:\,X_i>A}(X_i-A)=D A                       \tag{1}
$$
follows by subtracting $WA$ from $U$; it uses the strict event in the theorem. Exchangeability gives $\mathbb E W=N p_\mu$, where $p_\mu$ is the probability in the definition. The raw expected deficit is $R_\mu=\mathbb ED=t-Np_\mu$.

Define $Z_i=X_i/U$ when $U>0$, and $Z_i=0$ when $U=0$. Nonnegativity and exchangeability give
$$
 \frac{R_\mu}{N}
 =\frac{t}{N}\Pr(U=0)+\mathbb E\big[tZ_N-\mathbf1_{tX_N>U}\big].            \tag{2}
$$
Each summand in the expectation is nonnegative. For target value $x>0$ and independent sum $Y=X_1+\cdots+X_{N-1}$, this summand is
$$
 g(x,Y)=
 \begin{cases}
  ((t-1)x-Y)/(x+Y),&Y<(t-1)x,\\
  tx/(x+Y),&Y\ge(t-1)x.
 \end{cases}                                                               \tag{3}
$$
At $x=Y=0$ take it to be zero. Equations (1) and (2) will be used in different ways; in particular a very large exceptional sum might make an individual non-success term small, so a separate large-sum bound is needed below.

Here are the elementary binomial estimates used in the proof. If $H\sim\operatorname{Bin}(m,p)$, $0<p<1$, write $u=mp$, $z=m(1-p)$, $a_0^2=mp(1-p)$. Suppose $\min(u,z)\to\infty$, $J\to\infty$, $J=o(\min(u,z))$. For any fixed $h>0$,
$$
 \log\Pr[H\ge u+(h+o(1))a_0\sqrt{2J}]
       =-(h^2+o(1))J.                                                       \tag{4}
$$
Integer rounding leaves the same assertion. In addition
$$
 \Pr[H>\lceil u+a_0 J^{1/4}\rceil]\le J^{-1/2}.                            \tag{5}
$$
For completeness, write $K(q,p)=q\log(q/p)+(1-q)\log((1-q)/(1-p))$. The exponential moment bound with the optimizing scalar exponential parameter gives $\Pr(H\ge j)\le\exp(-m K(j/m,p))$ for $j>u$. Uniformly for $j-u=O(a_0\sqrt J)$, the integral Taylor formula for $K$ and $j-u=o(\min(u,z))$ give
$$
 mK(j/m,p)=(1+o(1))(j-u)^2/(2a_0^2).
$$
Stirling bounds with absolute constants give, for such $j$,
$$
 \Pr(H=j)\ge C a_0^{-1}\exp(-mK(j/m,p))
$$
for a fixed $C>0$ and sufficiently large parameters. Sum over the first $\lfloor a_0/\sqrt J\rfloor$ consecutive integers at or above the required threshold. This number tends to infinity, and the change in $j-u$ is $o(a_0\sqrt J)$, so the lower tail has the same exponential order, the extra factor $1/\sqrt J$ being $\exp(o(J))$. This proves (4), with uniform errors whenever the displayed ratios converge uniformly. Equation (5) follows from the variance formula and Chebyshev. We also use the elementary binomial bound $\Pr(B\ge q)\le (e\mathbb EB/q)^q$ for integer $q\ge\mathbb EB>0$ (the zero-mean case is trivial); it follows by bounding the factorial binomial moment or its exponential counterpart.

In the stated regime $v\asymp s$, $L\to\infty$, and put $r=\sqrt{2vL}=o(s)$. Also
$$
 r/t=\sqrt{2L}\exp(-L).                                                    \tag{6}
$$

## 2. Attainment of the leading term by two points

Fix $\varepsilon>0$. For sufficiently large $N$, take the law with probabilities $p=(t-(1+\varepsilon)r)/N$ at 1 and $1-p$ at 0. Both masses are in $(0,1)$. With $H\sim\operatorname{Bin}(N,p)$, $W=H\mathbf1_{H<t}$. Hence
$$
 t-\mathbb EW=(1+\varepsilon)r+Np\Pr[\operatorname{Bin}(N-1,p)\ge\lceil t\rceil-1].
$$
The mean difference in the last probability is $(1+\varepsilon)r+O(1)$, its variance is $(1+o(1))v$, and both of its mean counts are asymptotic to $t,b$. By (4) and (6) the extra term is at most $t\exp(-((1+\varepsilon)^2+o(1))L)=o(r)$. Letting $\varepsilon\downarrow0$ gives the upper bound on the infimum of raw deficits.

## 3. Shape forced by a small raw deficit

It suffices for the converse to consider an arbitrary sequence of laws (one at each parameter pair) with $R_\mu=O(r)$; all other sequences cannot violate the proposed asymptotic lower bound. We show that there are a deterministic $a>0$ and a deterministic $\eta=o(1)$, varying with the sequence, such that
$$
 \begin{split}
 \mu([0,\eta a])&=(b+o(s))/N,\\
 \mu((a,(1+\eta)a])&=(t+o(s))/N,\\
 \mu((\eta a,a]\cup((1+\eta)a,\infty))&=o(s/N).
 \end{split}                                                               \tag{7}
$$
The last line denotes the two omitted portions between and above the first two intervals. These masses are approximated relative to the smaller mean count even when $t/N$ tends to zero or one.

To prove this claim, in (1) use a tuple satisfying $D\le\sqrt{rs}=o(s)$, an event of probability tending to one by Markov. It has $U>0$, since otherwise $D=t\ge s$. Set $\eta=(r/s)^{1/4}$. Among the $N-W=b+D$ unsuccessful coordinates, all but at most $D/\eta=o(s)$ lie in $[0,\eta A]$. Among the $W=t-D$ successful ones, all but at most $D/\eta$ lie in $(A,(1+\eta)A]$. The empirical counts in those two intervals are thus $b+o(s)$, $t+o(s)$, and outside them $o(s)$. This also gives empirical upper-tail counts $t+o(s)$ at $A$, $o(s)$ at $(1+\eta)A$, and lower-tail count $b+o(s)$ at $\eta A$.

We justify that all three empirical statements imply the corresponding population statements on an event of probability tending to one, even though $A$ is random. The probability integral representation $X_i=Q(V_i)$ with independent uniform $V_i$ on $(0,1)$ and the ordinary distributional quantile $Q$ is valid with atoms; the events $\{X_i\le x\}$ and $\{X_i>x\}$ correspond to initial and final uniform intervals, respectively, up to null sets. For each of the deterministic reference counts $h=b,t,0$, fix $\gamma_N\downarrow0$ larger than the deterministic relative empirical errors above and with $\gamma_N\sqrt{s}\to\infty$ (for instance $10\eta+s^{-1/4}$ for all sufficiently large $N$). A uniform interval of probability $(h\pm 4\gamma_N s)/N$, when it lies in $[0,1]$, has binomial count of that mean, variance $O(s)$ for $h=b,t$, and variance $O(\gamma_N s)$ for $h=0$. Chebyshev shows that each upper count exceeds $h+2\gamma_N s$, and each applicable lower count is below $h-2\gamma_N s$, with probability $1-o(1)$. Monotonicity then forces *every* initial or final interval whose count is $h+o(s)$ with the stated deterministic error bound to have population mass $(h+o(s))/N$. At $h=0$ only the upper bound is needed. Take the intersection of these finitely many events and the $D$ event. It is nonempty. Use $a=A$ from any tuple in it. The calibrated upper tails at $a,(1+\eta)a$ and lower tail at $\eta a$ prove (7). No distributional regularity or moment of $X_i$ was used.

Write $G=(a,(1+\eta)a]$, $B=[0,\eta a]$, and $E=[0,\infty)\setminus(B\cup G)$. In particular $\mu(G)=(1+o(1))t/N$. Another consequence of (7) is
$$
 \Pr[Y>t(1+\eta)a]=O(r/t),\qquad Y=\sum_{i=1}^{N-1}X_i.                  \tag{8}
$$
Indeed, if the full $N$-sum exceeds $t(1+\eta)a$, coordinates at most $(1+\eta)a$ cannot succeed, so $W$ is bounded by the count $J_o$ of those above $(1+\eta)a$. That count is binomial with mean $o(s)=o(t)$. The elementary binomial upper bound shows $\Pr(J_o\ge t/2)=o(r/t)$: rounding the threshold up is harmless, and the bound is $\exp(-\omega(t))$. Outside that event $D\ge t/2$, so Markov gives $2R_\mu/t=O(r/t)$. The full sum dominates $Y$ pointwise.

For $x\in G$ and $Y\ge(t-1)x$ with $Y\le t(1+\eta)a$, (3) gives $g(x,Y)\ge t/((t+1)(1+\eta))=1-o(1)$. Let $\mu_G$ denote the normalized restriction to $G$. Equation (2), divided by $\mu(G)$, and (8) therefore imply
$$
 \int_G \Pr[Y\ge(t-1)x]\,d\mu_G(x)=O(r/t).                                 \tag{9}
$$
This handles arbitrarily large pathological exceptional observations, not just bounded laws.

## 4. A scalar binomial-layer inequality

Fix any $0<\varepsilon<1$ and set $w=(1-\varepsilon)ar$. For the sum $Y$ of $N-1$ variables under a law satisfying (7), we prove, uniformly for **all** real $z$,
$$
 \Pr(Y\ge z)\ \ge\ \exp(-(1-\kappa)L)
       \big(\Pr(Y>z-w)-o(1)\big),                                        \tag{10}
$$
for a fixed $\kappa>0$ depending only on $\varepsilon$ and an error independent of $z$.

This is a finite layer-count inequality inside a scalar product-measure argument. First condition on the coordinates outside $B\cup G$, including their values. If $m$ coordinates are in $B\cup G$, the number omitted has expectation $o(s)$, so $m=N-o(s)$ with probability tending to one with deterministic relative error tending to zero. Conditional on the set of good coordinates, their law is the product of $\mu$ restricted to $B\cup G$. Write $p=\mu(G)/(\mu(B)+\mu(G))$. In the product expansion one can first integrate potential values $l_i\in B$ and $h_i\in G$ under their normalized restrictions and then sum over subsets $I\subseteq[m]$ with weights $p^{|I|}(1-p)^{m-|I|}$. This is simply distributivity of a product of two finite mixtures under integration. For any fixed potential values, the resulting scalar sum has the form
$$
 F(I)=C+\sum_{i\in I}d_i,\qquad d_i=h_i-l_i\ge(1-\eta)a,
$$
where $C$ includes all the low potential values and the exceptional fixed values. The level weights have binomial law $H\sim\operatorname{Bin}(m,p)$. By (7) and the good-count bound, $mp=t+o(s)$, $m(1-p)=b+o(s)$ and its variance $v'=mp(1-p)=(1+o(1))v$, all uniformly on the good-count event.

Set
$$
 j_0=\lceil mp+\sqrt{v'}L^{1/4}\rceil,
 \quad d=\lceil w/((1-\eta)a)\rceil,
 \quad j_1=j_0+d.
$$
These integers are valid levels for large parameters since $r=o(s)$. For each $j$, let $f_j$ be the fraction of $j$-subsets satisfying $F(I)>z-w$. Since every $d_i>0$, double counting subset/superset pairs proves $f_j\le f_{j+1}$. In particular
$$
 f_{j_0}\ge \Pr(F(I)>z-w)-\Pr(H>j_0)
             \ge \Pr(F(I)>z-w)-L^{-1/2}.
$$
Every superset of size at least $j_1$ of a successful $j_0$-subset has $F(I)>z-w+d(1-\eta)a\ge z$. At each such level the fraction with $F(I)\ge z$ is at least $f_{j_0}$, by the same uniform subset/superset double count. Therefore
$$
 \Pr(F(I)\ge z)\ge\Pr(H\ge j_1)\big(\Pr(F(I)>z-w)-L^{-1/2}\big)
$$
whenever the bracket is nonnegative (otherwise the statement is vacuous). The threshold difference $j_1-mp\le(1-\varepsilon/2)\sqrt{2v'L}$ for sufficiently large parameters, because $\eta=o(1)$ and $L^{1/4}=o(\sqrt L)$. By (4) and the uniformity of the ratios, the tail probability is at least $\beta=\exp(-(1-\kappa)L)$ for some fixed $0<\kappa<1$. Nonnegativity allows replacing the tail by $\beta$ also when the bracket is negative. The inequality is independent of the potential values. Integrate over those values and the exceptional coordinates, retaining the good-count event of probability $1-o(1)$. This proves (10).

## 5. Sharp converse

Insert $z=(t-1)x$ in (10), and integrate over $x\sim\mu_G$. By (9), (6),
$$
 \int_G \Pr[Y>(t-1)x-w]d\mu_G(x)
    \le o(1)+O((r/t)\exp((1-\kappa)L))
    =o(1).
$$
Thus on a fraction $1-o(1)$ of the high-target/product-sum law, $Y\le(t-1)x-w$. This is a genuine successful event, with margin $w>0$. Equation (3) gives $g(x,Y)\ge w/(tx)\ge w/(t(1+\eta)a)$. All other terms in (2) are nonnegative. Consequently
$$
 \frac{R_\mu}{N}\ge \mu(G)(1-o(1))\frac{w}{t(1+\eta)a}
       =(1-\varepsilon-o(1))\frac rN.
$$
This is valid along every sequence with $R_\mu=O(r)$, including approximate minimizers of the raw deficit; no existence of an optimizing law is assumed. Letting $\varepsilon\downarrow0$ proves the converse. Combined with Section 2 it gives the theorem.

The central point is the strict-threshold ratio margin. Counting ranks alone gives only $\lceil t\rceil-1$ possible successful coordinates. A small mean deficit forces a two-cluster scalar law, and the independent binomial layers then force a moderate-deviation margin. Both the atomic two-point lower bound and the arbitrary-law upper bound pay exactly the same leading cost.

## 6. Scope and prior art, checked 2027-01-01

- Pierre C. Bellec and Tobias Fritz, *On Maximizing the Probability of a Linear Inequality Between iid Random Variables*, American Mathematical Monthly, DOI [10.1080/00029890.2026.2702871](https://doi.org/10.1080/00029890.2026.2702871), preprint [arXiv:2412.15179](https://arxiv.org/abs/2412.15179). Introduces the general iid scalar extremum and exchangeability and finite-size bounds, including the fixed four-variable example.
- Anton Zaytsev and Pierre C. Bellec, *Flag algebras and the exact largest probability of a linear inequality between iid random variables*, [arXiv:2611.29223v1](https://arxiv.org/abs/2611.29223v1), 22 November 2026. Proves the exact four-variable constant and several coefficient intervals for two and three summands, with explicit discontinuity results and formalization. Their fixed-arity certificates are not a growing-arity asymptotic theorem; no previous finite certificate, semidefinite program, or numerical method is used in the proof here.
- Peiwei Wu and Qian Peng, *The endpoint constant for an extremal iid sum inequality*, [Hexagon:2611.01339v1](https://hexagonmath.org/2611.01339v1), 29 November 2026. Establishes the sharp fixed-two-summand endpoint limit as its coefficient tends to two. The present result has a different limit: arity tends to infinity, both the success and failure ceilings tend to infinity, and the moderate-deviation condition holds. It does not subsume or assert novelty for their fixed-arity limit.
- The [author publication list](https://bellecp.github.io/) and targeted direct current search for large-arity, moderate-deviation and mesoscopic asymptotics found no equal-scope theorem. This is a claim of the specific proof and range above, not a claim to have resolved the entire coefficient profile or its thin endpoint regimes.

## 7. Exact finite controls

The standard-library replay verifies exact rational forms of the strict count and ratio identities, the two-point count formula, and the scalar subset-level count inequality with literal positive integer increments and all tested thresholds. It does not approximate the limiting constants or replace the analytic proof of the binomial tail. The controls involve only mathematical finite sums, no external data, no sampling implementation, no real-world decisions.

The exact replay records 3,373,163 arithmetic and finite-count controls. Run bash replay.sh after checking shasum -a 256 -c SHA256SUMS.
