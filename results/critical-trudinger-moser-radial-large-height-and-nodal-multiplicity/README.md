# Critical exponential radial bound states: rigorous large-height law, finite nodal strata and unconditional multiplicity

2027-01-01. Pure scalar analysis. No numerical shooting or discretized differential equation is used. The exact finite verifier checks algebraic identities and bounds, not trajectories or the full continuous theorem.

## 1. Statements

Fix \(0<\lambda<1\). Put \(\kappa=1-\lambda\), \(f(u)=u(\lambda e^{u^2}-1)\) and \(F(u)=\lambda(e^{u^2}-1)/2-u^2/2\). Let \(u(r,A)\) be the regular radial solution of
\[
 u''+r^{-1}u'+f(u)=0,\qquad u(0)=A>0,\quad u'(0)=0 .
\]
Write \(N(A)\) for its number of positive-radius zeros, and call \(A\) a bound height if \(u(r,A)\to0\) as \(r\to\infty\), including positive ground states (zero nodes). This is the shooting problem for \(-\Delta u+u=\lambda u e^{u^2}\) in the plane.

**Theorem A.** For every fixed \(\lambda\), all sufficiently large \(A\) have exactly one zero \(z(A)\), and
\[
 z(A)=\frac{2}{\sqrt{e\lambda}\,A}\bigl(1+O_\lambda(A^{-2})\bigr).
\]
Their energy is strictly negative at some finite radius. The estimates, including the sufficiently-large-height threshold, are uniform for \(\lambda\) in any compact subinterval of \((0,1)\). This proves both conclusions of Majdoub's Conjecture 6.2, with a quantitative relative error.

**Theorem B.** At a bound height with \(k\) nodes, every sufficiently nearby initial height has at most \(k+1\) nodes, and if it is itself a bound height it has precisely \(k\). The same local assertions hold when both height and \(\lambda\) vary near the specified pair. For each fixed \(\lambda\), \(N_{\max}(\lambda)=\max_{A>0}N(A)\) is finite. It is locally bounded on \((0,1)\).

**Theorem C.** For every \(\lambda\) and every integer \(1\le k<N_{\max}(\lambda)\), there are at least two distinct radial \(H^1(\mathbb R^2)\) solutions with exactly \(k\) nodes, positive at the origin. For each fixed \(k\ge1\) this conclusion holds for all \(\lambda\) sufficiently close to 1 from below. In particular the maximal nodal number of a bound state tends to infinity as \(\lambda\uparrow1\). This establishes unconditional critical-growth nonuniqueness; the full threshold and unrestricted transversality assertions in Conjectures 6.3–6.4 are not claimed.

**Theorem D.** For every fixed \(\lambda\), there are only finitely many bound heights. Each has a well-defined finite positive algebraic multiplicity, the vanishing order of the analytic shooting defect against the local decaying-tail curve. The sum of multiplicities of zero-node heights is odd; for each \(k\ge1\) the sum of multiplicities of exactly \(k\)-node heights is even. This is parity counted with multiplicity, not a claim that every height is nondegenerate or that the parity of the number of distinct heights is always even.

All estimates below are for fixed \(\lambda\), or uniformly on a stated compact subinterval. Constants can depend on that subinterval. We use the ordinary Volterra formulation of the radial equation and the elementary energy identity
\[
 E(r)=\tfrac12u'(r)^2+F(u(r)),\quad E'(r)=-u'(r)^2/r.
\]
We use the standard shooting classification for this precise nonlinearity collected in [Majdoub, arXiv:2611.01575v1, Proposition 4.3](https://arxiv.org/html/2611.01575v1): every regular solution is global, has finitely many simple zeros, and either is a bound state (then it decays exponentially with its derivative, and has strictly positive energy at finite positive radius), or has strictly negative energy at some finite radius. These facts apply since \(f\) is odd, smooth, has its first positive zero \(u_1=\sqrt{\log(1/\lambda)}\), is negative below and positive above it, \(f'(0)<0<f'(u_1)\), and \(F\) has exactly one positive zero \(\alpha_+>u_1\). The same source gives local constancy of \(N\) outside the bound-height set by negativity of energy, Lemma 4.5; its proof works also with nearby \(\lambda\) by continuous dependence. Coercivity of \(F\) gives global existence directly. All subsequent estimates are proved below.

## 2. A uniformly controlled Liouville core

Set \(\eta=A^{-2}\), \(\varepsilon=(2\lambda A^2e^{A^2})^{-1/2}\), \(s=r/\varepsilon\) and \(w=2A(u-A)\). We use \(t=\log s\) for the logarithmic radial variable and write \(w(t)\) with the variable understood. The exact equation is
\[
 w_{tt}=-e^{2t}(1+\eta w/2)
          \bigl(e^{w+\eta w^2/4}-e^{-1/\eta}/\lambda\bigr).
 \tag{2.1}
\]
In the original core variable \(s\) the solution has \(w(0)=w_s(0)=0\). At \(\eta=0\) the Liouville profile is
\[
 W_0(t)=-2\log(1+e^{2t}/8).
\]
Its first parameter correction \(W_1(t)\), expressed in the original \(s\)-variable, is the unique regular solution of
\[
 W_{1,ss}+s^{-1}W_{1,s}+e^{W_0}W_1
   =-e^{W_0}(W_0/2+W_0^2/4),\quad W_1(0)=W_{1,s}(0)=0.
 \tag{2.2}
\]
Values at \(s=0\) refer to the regular core, not \(t=0\).

On \(0\le s\le1\) the Volterra operator with kernel \(\tau\log(s/\tau)\) has bounded kernel. Extend \(e^{-1/\eta}\) by zero for \(\eta\le0\); it is smooth with all derivatives zero at 0. The regular Volterra equation therefore admits a \(C^2\) solution map near \(\eta=0\) by the implicit function theorem: its linearization is identity plus a bounded Volterra integral operator with inverse given by the convergent Volterra resolvent series (the iterated kernels have factorially decreasing norms). The derivative equation is (2.2). Differentiating the integral equation with respect to \(s\) shows the same \(C^2\) parameter dependence in \(C^1([0,1])\), since \(s^{-1}\int_0^s\tau h(\tau)d\tau\) is bounded on continuous functions. In particular at \(t=0\),
\[
 (w,w_t)=(W_0,W_{0,t})+\eta(W_1,W_{1,t})+O(\eta^2).
 \tag{2.3}
\]
The bounds are uniform on compact \(\lambda\) ranges.

Majdoub's Lemma 5.1 already computes the correction flux. Here is the calculation and a useful quantitative tail estimate. For \(t\ge0\), \(e^{2t+W_0}\le64e^{-2t}\), and \(|W_0|\le C(1+t)\). The inhomogeneous linear logarithmic equation for \(W_1\) has coefficients bounded by \(Ce^{-2t}\) and forcing by \(C(1+t)^2e^{-2t}\). Integrating twice and applying the integral Gronwall inequality to \(|W_1(t)|/(1+t)\) shows \(W_1=O(1+t)\). Thus \(W_{1,tt}=O((1+t)^2e^{-2t})\), its limiting derivative \(m_1\) exists, and \(W_{1,t}=m_1+O((1+t)^2e^{-2t})\), \(W_1=m_1t+O(1)\). The homogeneous solution \(\phi=2+sW_{0,s}=2(8-s^2)/(8+s^2)\) of the linearized Liouville equation yields
\[
 S(\phi(S)W_{1,s}(S)-W_1(S)\phi_s(S))
 =-\int_0^S s\phi e^{W_0}(W_0/2+W_0^2/4)\,ds.
\]
The left side tends to \(-2m_1\). Substituting \(x=1+s^2/8\) on the right,
\[
 m_1=4\int_1^\infty(2-x)x^{-3}(\log^2 x-\log x)\,dx=-4,
\]
by \(\int_1^\infty x^{-b}\log^j x\,dx=j!/(b-1)^{j+1}\) for \(b>1\). Consequently
\[
 W_0=-4t+2\log8+O(e^{-2t}),\quad W_{0,t}=-4+O(e^{-2t}),
\]
\[
 W_1=-4t+O(1),\quad W_{1,t}=-4+O((1+t)^2e^{-2t}).
 \tag{2.4}
\]

The crucial issue is that the core radius must grow with \(A\). Let \(t_0=8\log A\) and \(B=w-W_0-\eta W_1\). We prove
\[
 |B(t)|\le C\eta^2(1+t),\qquad |B_t(t)|\le C\eta^2
       \quad(0\le t\le t_0).
 \tag{2.5}
\]
Initially (2.3) applies. Bootstrap \(|B|\le1\). On this interval, \(\eta(1+t)^2=o(1)\) and \(|W_1|\le C(1+t)\). Taylor expansion of
\[
 (1+\eta y/2)e^{y+\eta y^2/4}
\]
at \(y=W_0,\eta=0\), retaining terms \(e^{W_0}(1+\eta[W_1+W_0/2+W_0^2/4])\), has error at most
\[
 C e^{W_0}\bigl(|B|+\eta^2(1+t)^4\bigr).
\]
Indeed all exponents along the Taylor segment differ from \(W_0\) by bounded amounts. One can first remove the \(B\) increment by a Lipschitz estimate. Along \(y=W_0+\eta W_1\), the first derivative of the exponent is \(O((1+t)^2)\), its second derivative is \(O((1+t)^2)\), the prefactor and its first two derivatives are \(O(1),O(1+t),O(1+t)\); hence the stated second-order remainder. The discarded linear part of (2.1) is bounded by \(C_\lambda e^{2t-1/\eta}\). Subtracting the exact equations for \(W_0,W_1\) gives
\[
 |B_{tt}|\le Ce^{-2t}(|B|+\eta^2(1+t)^4)
              +C_\lambda e^{2t-1/\eta}.
 \tag{2.6}
\]
Integrate twice from zero. Divide by \(1+t\) and use \((t-\tau)/(1+t)\le1\); the coefficient of \(|B(\tau)|/(1+\tau)\) is bounded by \(C(1+\tau)e^{-2\tau}\), integrable on the half line. The forcing integral is \(O(\eta^2)\), since \(e^{2t_0-1/\eta}=A^{16}e^{-A^2}\). Gronwall gives the first bound of (2.5). Integrating (2.6) once now gives the derivative bound. Since \(\eta^2(1+t_0)\to0\), continuation validates the bootstrap. Positivity of \(u=A+w/(2A)\) on the whole interval follows from \(w=O(1+t_0)\); it also holds for \(s\le1\) by compact Volterra estimates.

## 3. Long logarithmic neck and the exact first zero

Define the affine function \(\ell(t)=w(t_0)+w_t(t_0)(t-t_0)\). Equations (2.4)–(2.5) give
\[
 \ell(t)=-4(1+\eta)t+2\log8+O(\eta),\quad
 \ell_t=-4(1+\eta)+O(\eta^2)
 \tag{3.1}
\]
uniformly for \(t_0\le t\le T=A^2/2+K\), for each fixed constant \(K\). The derivative error \(O(\eta^2)\) remains \(O(\eta)\) when multiplied by the entire \(O(\eta^{-1})\) neck length.

We claim
\[
 w(t)=\ell(t)+O_\lambda(\eta),\qquad
 w_t(t)=\ell_t+O_\lambda(\eta)
       \quad(t_0\le t\le T).
 \tag{3.2}
\]
Bootstrap \(|w-\ell|\le1\). By (3.1), \(w=-4t+O(1)\) uniformly. If \(t\le A^2/4\), then
\[
 2t+w+\eta w^2/4=-2t+4\eta t^2+O(1)\le-t+O(1),
\]
and the prefactor \(1+\eta w/2\) is bounded. Hence \(|w_{tt}|\le C_\lambda(e^{-t}+e^{2t-A^2})\) on this part of the neck.

For the other part put \(z=A^2/2-t\), so \(-K\le z\le A^2/4\). The identity
\[
 2t+w+\eta w^2/4=-2z+\tfrac{\eta}{4}(w+2A^2)^2
 \tag{3.3}
\]
together with \(w+2A^2=4z+O(1)\) gives the bound \(-z+O(1)\) for \(z\ge0\). On the bounded negative interval it is bounded above. Moreover \(1+\eta w/2=O(\eta(1+|z|))\). In (2.1) the other exponent is \(2t-A^2=-2z\). Thus throughout this latter part,
\[
 |w_{tt}|\le C_{\lambda,K}\eta(1+|z|)(e^{-z}+e^{-2z}).
 \tag{3.4}
\]
There is no sign restriction on \(w+2A^2\) or on \(u\) in these estimates.

Since the value and derivative of \(w-\ell\) vanish at \(t_0\), the absolute discrepancy is bounded by the integral of \((t-\tau)|w_{tt}(\tau)|\). For the early part the weighted integral through \(T\) is
\[
 O(A^2e^{-t_0}+A^4e^{-A^2/2})=O(A^{-6}).
\]
For the late part it is bounded by a constant times
\[
 \eta\int_{-K}^\infty(K+z)(1+|z|)(e^{-z}+e^{-2z})\,dz=O_{\lambda,K}(\eta).
\]
The same estimates without the weight give \(O_{\lambda,K}(\eta)\) for the derivative discrepancy. These estimates strictly improve the bootstrap for all large \(A\), proving (3.2).

In particular for \(t=A^2/2+k\) with \(k\) in any fixed compact interval,
\[
 w(t)+2A^2=-4k-2+2\log8+O_\lambda(A^{-2}),
 \qquad w_t(t)=-4+O_\lambda(A^{-2}).
\]
The correction \(-2\) is the accumulated flux correction through the long neck. Choose two fixed \(k\)'s strictly bracketing \(k_*=(\log8-1)/2\) and take \(K\) larger than both. The derivative estimate (3.2) is strictly negative throughout the neck. Together with positivity in Section 2, this proves existence and uniqueness of the first crossing up to this region and
\[
 t_z=A^2/2+k_*+O_\lambda(A^{-2}).
\]
Since \(r=\varepsilon e^t\) and \(r u'(r)=w_t/(2A)\), this gives
\[
 z(A)=\frac{2e^{-1/2}}{A\sqrt\lambda}
        (1+O_\lambda(A^{-2})),\qquad
 z(A)u'(z(A))=-\frac2A(1+O_\lambda(A^{-2})).
 \tag{3.5}
\]

## 4. A negative-energy barrier after the zero

Choose a fixed \(C>\kappa^{-1/2}\) and set \(R=C/\log A\), larger than \(z(A)\) for all large \(A\). Near 0, \(f(v)=-\kappa v+O(v^3)\) and \(F(v)=-\kappa v^2/2+O(v^4)\). We show, uniformly on \([z(A),R]\),
\[
 r u'(r)=-2/A+O_\lambda((A\log A)^{-1}).
 \tag{4.1}
\]
Bootstrap \(|r u'(r)|\le 4/A\), which holds strictly at the first zero by (3.5). Integration gives \(|u(r)|\le(4/A)\log(r/z(A))=O(\log A/A)\) throughout this region. Hence \(|f(u(r))|\le C_\lambda\log A/A\), and the exact flux identity \((ru')'=-rf(u)\) bounds its change by \(O_\lambda(R^2\log A/A)=O_\lambda((A\log A)^{-1})\). By continuation this improves the bootstrap and proves (4.1); the derivative remains negative.

At \(R\), \(\log(R/z(A))\sim\log A\), so \(u(R)=-(2+o(1))\log A/A\) and \(u'(R)=-(2/C+o(1))\log A/A\). Consequently
\[
 E(R)=\frac{2\log^2 A}{A^2}
       \bigl(C^{-2}-\kappa+o(1)\bigr)<0 .
\]
There cannot be another zero after this radius because energy is nonincreasing and \(E\ge0\) at any zero. Before it there is exactly the one crossing already found. Sections 2–4 prove Theorem A. Every choice made above can be uniform on a compact \(\lambda\) subinterval: the lower bound on \(\lambda\) controls the exponentially small linear core term and late-neck constants, and the positive lower bound on \(\kappa\) permits one common \(C\).

## 5. Local crossing theorem: no two additional zeros

Let \((\lambda_*,A_*)\) be a bound pair with \(k\) zeros. Multiply by \((-1)^k\) on its final tail, so it is positive and decreasing to zero. Choose fixed \(R\ge1\) sufficiently large and \(\delta>0\) small so that the tail at \(R\) lies strictly inside \((0,\delta)\) with negative derivative. For \(\lambda\) close to \(\lambda_*\), choose a common \(c>0\) with
\[
 f(v)\le-cv,\qquad F(v)\le-cv^2/2\quad(0<v\le\delta).
 \tag{5.1}
\]
Nearby solutions retain exactly the \(k\) existing zeros before \(R\) by simple zeros and \(C^1\) dependence on compact radii, and the signed values \(v(R),v'(R)\) remain in the same strict ranges. If a perturbed solution has its first additional zero at \(z>R\), necessarily \(z\to\infty\) as the parameters tend to the bound pair. Up to that zero it must be decreasing in \((0,\delta)\): any intervening turning point there has negative energy by (5.1), precluding a later zero. Thus \(v''\ge cv\) on \([R,z]\). Write \(\epsilon=|v'(z)|>0\). Reversing the variable from \(z\) gives initial value 0 and initial derivative \(\epsilon\), and the scalar comparison \(y''\ge cy\) implies
\[
 0<\epsilon\le \frac{\sqrt c\,\delta}{\sinh(\sqrt c\,(z-R))}.
 \tag{5.2}
\]
This follows directly by integrating with the nonnegative kernel \(\sinh(\sqrt c\,t)/\sqrt c\).

Suppose there were a second additional zero, or that the perturbed trajectory itself were a bound state. In either situation energy stays nonnegative between \(z\) and the next excursion until it reaches signed modulus \(\delta\). It must reach that modulus: for the sign-reversed function \(g=-v\) after \(z\), while \(0<g\le\delta\), (5.1) and nonnegative energy give \(g'^2\ge cg^2\). Since \(g'(z)=\epsilon>0\), its derivative cannot turn before \(\delta\), and \(g'\ge\sqrt c g\) forces it to reach \(\delta\) in finite radius.

For the necessary time bound, \(g''+(1/r)g'\ge cg\), \(r\ge1\), \(g'>0\), so \(g''+g'-cg\ge0\). The constant-coefficient initial value solution with \(g(z)=0,g'(z)=\epsilon\) is
\[
 \frac{\epsilon}{\rho_+-\rho_-}
   (e^{\rho_+(r-z)}-e^{\rho_-(r-z)}),
 \quad \rho_\pm=(-1\pm\sqrt{1+4c})/2.
\]
Its forward Green kernel is nonnegative, so \(g\) is at least this solution up to the hitting radius \(r_\delta\). Thus \(r_\delta\le z+O(\log(1/\epsilon)+1)\). On the excursion from \(g=\delta/2\) to \(g=\delta\), the energy decrease is at least
\[
 \int \frac{g'^2}{r}\,dr
 \ \ge\ \frac{1}{r_\delta}
     \int_{\delta/2}^{\delta}\sqrt c\,g\,dg
 =\frac{3\sqrt c\,\delta^2}{8r_\delta}.
\]
Yet the energy at \(z\) is only \(\epsilon^2/2\). The ratio of this energy to the displayed lower bound tends to zero, since
\(\epsilon^2(z+O(\log(1/\epsilon)+1))\to0\) by (5.2). This contradiction proves both the at-most-one-additional-zero conclusion and the stronger fact that a nearby bound trajectory cannot have even one additional zero. This proves the local assertion of Theorem B (Majdoub Hypothesis 4.10).

For fixed \(\lambda\), the shooting classification and energy continuity make \(N\) locally constant at non-bound heights, and Section 5 bounds it locally at bound heights. It is zero at all sufficiently small heights by \(F(A)<0\), and one at all sufficiently large heights by Theorem A. On the intervening compact interval finitely many local neighborhoods cover it; hence \(N_{\max}\) is finite, and the supremum is attained since \(N\) is integer valued. In the two-parameter version the same proof and uniform estimates of Theorem A apply to a compact \(\lambda\) subinterval. In particular \(N_{\max}\) is locally bounded. This completes Theorem B.

## 6. Unconditional paired solutions and the limit \(\lambda\uparrow1\)

For \(k\ge0\) let \(U_k=\{A>0:N(A)\ge k+1\}\) for fixed \(\lambda\). This is open by persistence of simple finite zeros. At a positive boundary point of \(U_k\), \(N\le k\), and local constancy excludes a non-bound height. The point therefore is a bound height. The local upper bound of Theorem B forces \(N=k\) there. For \(1\le k<N_{\max}\), \(U_k\ne\varnothing\); moreover it is bounded away from 0 and infinity by Theorem A and \(F(A)<0\) near 0. A connected component of \(U_k\) is therefore a finite interval with two different positive endpoints, both \(k\)-node bound heights. Distinct initial heights give distinct radial solutions, positive at the origin. They cannot be translates of each other, since a nonconstant decaying radial profile has only one center of radial symmetry. (The shooting classification guarantees exponential decay and membership in \(H^1(\mathbb R^2)\).) This is the exact-node, unconditional application of Majdoub's pairing principle.

To establish that each prescribed \(k\) occurs for \(\lambda\) close to 1, use \(u(r)=\sqrt{\kappa/\lambda}\,v(s)\) with \(s=\sqrt\kappa r\) and \(\theta=\kappa/\lambda\). Its exact rescaled nonlinearity is
\[
 v''+v'/s-v+v\frac{e^{\theta v^2}-1}{\theta}=0.
\]
It tends uniformly with its first derivatives on compact \(v\)-intervals to the ordinary planar cubic equation. For each \(k\), the classical planar cubic shooting problem has a regular bound solution with \(k+1\) simple zeros; one may use the general power-growth existence theorem of [Badalucco, arXiv:2610.13813v2, Theorem 2.2](https://arxiv.org/html/2610.13813v2) with \(g=1/s\), \(\gamma=1\), \(p=3\). Only existence, not cubic uniqueness, is used. Fix that initial value of \(v\) and a compact radius interval containing its \(k+1\) zeros. Continuous dependence of the regular Volterra equation on \(\theta\) shows that the corresponding exponential solution has at least \(k+1\) zeros for all sufficiently small \(\theta>0\). Thus \(N_{\max}\ge k+1\) for all \(\lambda\) sufficiently close to 1. The preceding pairing argument gives at least two exact \(k\)-node bound states. This proves Theorem C, including the divergence of the largest nodal number of a bound state.

## 7. Analytic tail defects, finiteness, and parity with multiplicity

Fix \(\lambda\). The bound-height set is compact in \((0,\infty)\): energy is negative somewhere for every sufficiently large height by Theorem A, and negative initially for sufficiently small heights. Its complement is open since a finite negative-energy witness persists by continuous dependence. We now show every bound height is an isolated zero of a local analytic scalar function.

For a prescribed sufficiently large \(R\), put \(a=\sqrt\kappa\) and write \(f(v)=-\kappa v+h(v)\), \(h(v)=O(v^3)\) analytic. In \(x=r-R\ge0\), let \(T\) be the Green integral operator for \(D^2-a^2\) on the half line with zero datum at \(x=0\) and decay at infinity. Its scalar kernel is
\[
 G(x,y)=-\frac{e^{-a|x-y|}-e^{-a(x+y)}}{2a}\qquad(x,y\ge0).
\]
For \(x\ne y\) it solves the homogeneous equation, \(G(0,y)=0\), and the first-derivative jump at \(x=y>0\) is 1. The absolute integrals in \(y\) of \(G\) and \(\partial_xG\) are bounded uniformly in \(x\) by constants depending only on \(a\), so \(T:C_0\to C_0^1\) is bounded. Here \(C_0^1\) denotes continuously differentiable functions with both the function and derivative tending to 0, with norm the sum of their suprema. Preservation of decay follows by splitting the integral into a fixed compact interval and its tail. The same mapping is bounded in exponentially weighted norms \(e^{\gamma x}\) for any \(0<\gamma<a\), by direct integration of \(e^{-a|x-y|}e^{-\gamma y}\).

For sufficiently small scalar boundary value \(b\), seek the small decaying tail as the fixed point
\[
 v(x)=b e^{-ax}+
       T\bigl(-v'(x)/(R+x)-h(v(x))\bigr).
 \tag{7.1}
\]
Take \(R\) large and then the radius of a small \(C_0^1\)-ball small: the operator norm contribution of \((R+x)^{-1}v'\) is \(O(R^{-1})\), and the Lipschitz contribution of \(h(v)\) is \(O(\|v\|_\infty^2)\). Thus (7.1) is a contraction on that ball for all small \(b\). Its unique small fixed point depends real analytically on \(b\) by the analytic implicit function theorem: the nonlinear map is analytic by its convergent power series on the small sup-norm ball, and identity minus its derivative is invertible by a norm-convergent series. The same small-ball contraction in one fixed exponential norm yields exponential decay, as the weighted fixed point lies in the unweighted ball, where uniqueness applies. Define \(g_R(b)=v_b'(0)\); it is analytic. For \(b>0\) small the decaying solution is positive and strictly decreasing: a negative minimum would have \(v''=-f(v)<0\), a zero with zero derivative would give the trivial solution, and a positive critical point in the small strip would be a strict minimum, incompatible with eventual decay to zero without another critical point. These statements use \(vf(v)<0\) at small nonzero values.

Now consider a bound height \(A_*\) with \(k\) nodes, choose \(R\) still larger if needed, and set \(\sigma=(-1)^k\). Near \(A_*\), let \(b(A)=\sigma u(R,A)\) and \(p(A)=\sigma u'(R,A)\). They are analytic in \(A\): the analytic Volterra equation gives analyticity first on a small interval including the origin, then ordinary analytic ODE dependence continues it to \(R\). All nearby heights have their original \(k\) zeros before \(R\), and the signed tail starts positive and decreasing in the small strip. Shrink the neighborhood to guarantee that \(b\) and \(p\) lie strictly within the small bounds. Every nearby bound solution retains exactly \(k\) zeros by Theorem B, and stays positive and decreasing in the strip after \(R\) since any turning point there would give negative energy. Its tail is small in the \(C_0^1\)-norm: the value is at most \(b\), the derivative tends to zero by the shooting classification, and the energy inequality bounds its derivative in magnitude by \((2E(R)+O(b^2))^{1/2}\), small when \(R\) is large and the height is near \(A_*\). Thus it is the decaying fixed point in (7.1). Conversely a trajectory meeting that graph decays by uniqueness of the initial value problem, and is a bound state.

The local analytic defect is
\[
 d_R(A)=p(A)-g_R(b(A)).
\]
It vanishes exactly at the local bound heights. It also distinguishes the two possible local zero counts off those heights. Compare the signed tail with the stable solution at the same value \(b(A)\). Their difference \(D\) satisfies \(D(R)=0\), \(D'(R)=d_R(A)\), and while both values stay in the small positive strip,
\[
 (rD')'=r\,c(r)D,\qquad c(r)>0
\]
by strict negativity of \(f'\) in the small strip. If \(d_R<0\), then \(D<0\) and \(D'(r)\le R d_R/r<0\); the signed trajectory stays decreasing below the stable one until it crosses zero. It must cross in finite radius, by integrating the displayed logarithmically divergent derivative bound. Theorem B then gives exactly one extra zero. If \(d_R>0\), then \(D>0\) and \(D'(r)\ge R d_R/r>0\). The signed trajectory cannot cross zero while in the strip, and it must exit the strip upward in finite radius by the same integral bound. Before exiting it turns (its initial derivative is negative), has negative energy at that turning point, and hence never crosses zero. Thus the local counts are \(k+1\) on the negative-defect side and \(k\) on the positive-defect side.

An infinite compact set of bound heights would have an accumulation point. At that point the local analytic defect has accumulating zeros, hence vanishes identically in a neighborhood. The bound-height set would contain a nonempty interval. A maximal open interval in this compact set has a finite positive endpoint, which lies in the set and has an accumulation of bound heights from inside the interval. Analyticity at this endpoint extends the interval, a contradiction. Therefore the bound-height set is finite and every local defect has a finite positive vanishing order at its zero.

This order is independent of the sufficiently large choice of \(R\): analytic finite-radius ODE flow is a local analytic diffeomorphism of the two scalar phase coordinates, maps the decaying-tail curve to the decaying-tail curve, and a local defining function with nonzero partial derivative in the transverse slope direction is changed by a nonvanishing analytic factor. To see the last statement directly, in coordinates \((b,p-g_R(b))\), any analytic function vanishing on the curve has the transverse coordinate as a factor by the fundamental theorem of calculus, and the factor is nonzero if the transverse derivative is nonzero. Composing with an analytic diffeomorphism preserving the curve retains this condition (its derivative maps tangents to tangents and has a nonzero transverse derivative). The same argument applies when the sign \(\sigma\) is used. Thus the vanishing order along the analytic shooting curve is intrinsic.

Finally an analytic defect changes sign at its zero exactly when its vanishing order is odd. At a bound height of node count \(j\), the preceding local result gives neighboring counts in \(\{j,j+1\}\), with the switch between them precisely for odd order. For fixed \(k\), membership in \(U_k\) can switch only at an odd-order \(k\)-node bound height: for \(j<k\) both counts are at most \(k\), and for \(j>k\) both exceed \(k\). Even-order roots make no left/right switch. Since all bound heights are finite in number, one counts these switches along the increasing height axis. For \(k\ge1\), membership is false at small and at large heights, hence the number of odd-order \(k\)-node roots is even, equivalently their total multiplicity is even. For \(k=0\) membership goes from false at small heights to true at large heights, so the corresponding total is odd. This proves Theorem D.

## 8. Prior-art scope and exact verification

- Mohamed Majdoub, [Bound states at Trudinger–Moser growth: obstructions, pairing and bubbling, arXiv:2611.01575v1, 1 November 2026](https://arxiv.org/html/2611.01575v1). The exact equation, standard shooting facts (Prop. 4.3), lower semicontinuity and local constancy off bound heights (Lemma 4.5), pairing principle (Thm. 4.8 and Cor. 4.11), core expansion and flux correction (Lemmas 5.1–5.2) are credited. In §5.3 Eq. (5.3) the limiting coefficient is predicted formally, and §5.4 gives a formal mechanism for the single-zero law. Conjecture 6.2 and Hypothesis 4.10 explicitly remain unproved there. Sections 2–4 above replace the formal matching by a controlled logarithmic-neck estimate with uniform error, and prove the negative-energy barrier. Sections 5–7 supply the local additional-zero bound, actual all-near-one nodal pairs, and the finite analytic-height parity law.
- Valentino Badalucco, [arXiv:2610.13813v2, 29 October 2026](https://arxiv.org/html/2610.13813v2), Thm. 2.2, power-growth existence including the planar cubic case; §6 develops an analogous additional-zero estimate. We claim no novelty for the general concept of a shooting staircase or at-most-one-extra-zero lemma for subcritical power growth. The exponential-growth problem is not within that theorem's asymptotic power hypothesis. The proof in Section 5 is direct for the present scalar equation.
- The classical Berestycki–Lions uniqueness result for powers due to Tang, [Invent. Math. DOI 10.1007/s00222-025-01379-0](https://link.springer.com/article/10.1007/s00222-025-01379-0), concerns polynomial growth. Its hypotheses, as discussed in Majdoub §3, fail at critical exponential growth. The present theorem does not claim their positive ground-state uniqueness, nondegeneracy, or the exact lower threshold of sign-changing-solution existence.
- Targeted current primary-source searches on 2027-01-01 for the exact equation, Majdoub Conjecture 6.2/Hypothesis 4.10, logarithmic neck first-zero law and paired radial states located the November paper and the separate power-growth references; no equal proved result was found. This is a conservative current search, not a claim of exhaustive historical priority.
- Run python3 -B verify.py | cmp - evidence.json and sha256sum -c SHA256SUMS. The exact rational controls check the Liouville differential identities, the moment/flux calculation, the two ranges and exact square completion in the neck proof, the phase and energy coefficient arithmetic, and the constant-damping comparison / tail kernels. They do not replace the analytic proof, do not integrate a numerical trajectory, and are not GPU/LLM or hardware benchmarks.

For the Badalucco comparator, direct latest-version full text was checked in the [v2 PDF, printed pages 7–8, Theorem 2.2 and Remark 2.3](https://arxiv.org/pdf/2610.13813v2#page=7); the HTML reader did not return v2. Theorem 2.2 and §6 are confirmed in the PDF, including the planar cubic case and power-growth assumption.
