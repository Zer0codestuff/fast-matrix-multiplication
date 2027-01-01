# Sharp Gaussian Khintchine comparison with \(L_1\) for every real \(p\ge5\)

## Main result

For every nonzero finite real coefficient sequence \(a=(a_i)\), independent uniform signs, \(S=\sum_i a_i\varepsilon_i\), and every real \(p\ge5\),
\[
 \frac{\|S\|_p}{\|S\|_1}<\frac{\|G\|_p}{\|G\|_1},
 \qquad G\sim N(0,1).
\]
The right hand side is the sharp dimension-uniform constant: its value is approached by equal-weight sums of increasing length by the central limit theorem and uniform moment integrability. This resolves the entire **Open Problem 7.1**, including the arbitrary-weight critical endpoint \(p=5\), of Lluis Eriksson, *Sharp Lp-L1 Khintchine Inequalities, Beta-Wallis Stability, and the Universal Lp-Lq Lattice-Edgeworth Resonance*, [AIRR ARR-2026-4ZVY9CP8YS9YK90A v1, December 9, 2026](https://airr.science/papers/ARR-2026-4ZVY9CP8YS9YK90A/versions/v1/ARR-2026-4ZVY9CP8YS9YK90A-v1.pdf), §7, PDF page 20. This source explicitly proves the result for even integers \(p\ge6\), and at \(p=5\) only for the equal-weight even walks. Its Theorem 1.3(ii) already gives failure of Gaussian optimality for every \(1<p<5\). Combined with the theorem here, the critical threshold \(5\) is exact for all weights and all real \(p>1\). The exact extremizers and sharp constants within \(4<p<5\) remain separate questions (Eriksson Problem 7.3).

The one major recent input we credit is Peigan Gao and Jian Qian, *Fourth-Moment Geometry of Rademacher Sums*, [arXiv:2608.17802v1, August 18, 2026](https://arxiv.org/abs/2608.17802), Theorem 1.2 and Proposition 4.1: the sharp fixed-fourth-mass comparison for even test functions with convex fourth derivative (see §3 below). We also use the classical Haagerup first-moment comparison (with the stated Wallis envelope, independently checked here). The new machinery is the exact third/fifth moment defect identity, its threshold-5 implication, and a positive fifth-deficit transfer combined with a scalar log-concave Mellin comparison and a one-dimensional certified inequality. Targeted current arXiv/GitHub/Hexagon/AIRR searches before and after the proof found no later equal-scope theorem; the December 28 arXiv:2612.45451 is the distinct complex roots-of-unity \(L_1\) problem. This is pure scalar analysis; no implementation, actual sampling, hardware or end-to-end performance claim.

## 1. Normalizations and the first-moment bound

By homogeneity take \(\sum_i a_i^2=1\), \(a_i\ge0\), discard zeros, let \(M_r=\mathbb E|S|^r\), \(\mu_r=\mathbb E|G|^r\), \(m=M_1/\mu_1\), \(q=\sum_i a_i^4\), \(s=\sqrt q\). Thus \(\mu_1=\sqrt{2/\pi}\), \(\mu_5=8\mu_1\), \(\mu_6=15\). In this paper \(q\) denotes the fourth power mass, not the lower norm exponent (which is always 1).

We use
\[
 m\ \ge\ m_0:=1-q/4+q^2/32. \tag{1}
\]
Indeed the known Haagerup coordinate bound and Beta–Wallis evaluation, as explicitly written in Eriksson v1 §2 equation (18) and the immediately following evaluation, give \(M_1\ge\sum_i a_i^2 F(a_i^2)\), with \(F(z)/\mu_1=\sqrt{x}\Gamma(x+1/2)/\Gamma(x+1)\), \(x=1/(2z)\). For completeness the needed Wallis estimate has a short exact proof: writing \(g(x)=\sqrt{x}\Gamma(x+1/2)/\Gamma(x+1)\) and \(l(x)=1-1/(8x)+1/(128x^2)\), one has \(g(x+1)/g(x)=(x+1/2)/\sqrt{x(x+1)}\). For \(x\ge1/2\),
\[
 l(x+1)>\frac{x+1/2}{\sqrt{x(x+1)}}l(x).
\]
Both sides are positive. Upon squaring and clearing positive denominators the required positive polynomial is
\[
 x^5(128x^2+240x+113)^2-(x+1/2)^2(x+1)^3(128x^2-16x+1)^2
\]
whose coefficients in \(x-1/2\) are
\((2725/32,11245/16,17503/8,12583/4,2036,480)\), all positive. Consequently \(g(x)/l(x)\ge\lim_{k\to\infty}g(x+k)/l(x+k)=1\) by the standard Stirling ratio, giving \(F(z)/\mu_1\ge1-z/4+z^2/32\). Cauchy–Schwarz gives \(\sum a_i^6\ge q^2\), yielding (1). Eriksson Theorem 1.4 also explicitly yields (1).

If \(m>1\), classical sharp \(L_p/L_2\) Khintchine for \(p\ge2\) immediately gives strictness. For \(q\ge16/25\), \(\max_i a_i^2\ge q\), while \(\mathbb E|S|\ge\max_i a_i\) by conditioning on any one sign and using \((|R+a|+|R-a|)/2=\max(|R|,a)\). Thus \(M_1\ge4/5>\mu_1\) (use \(\pi>157/50\)), and this case is finished. We may assume \(m\le1\), \(0<s\le4/5\). In particular \(\max a_i^2\le s\le4/5\) and \(m_0\ge21/25\).

## 2. New exact odd-moment defect lemma

For a fixed \(i\), denote by \(R_i\) the sum of all the other terms, and write \(x=|R_i|\), \(b=a_i\), \(h_i=(b^2-R_i^2)_+\). The following are exact identities (with normalization \(\sum b_i^2=1\)):
\[
\begin{aligned}
 M_3&=2 M_1-\sum_i a_i\mathbb E h_i,\\
 M_5&=(8-8q) M_1+\sum_i a_i\mathbb E[h_i(5a_i^2-R_i^2-4)].
\end{aligned} \tag{2}
\]
Here is a direct proof. Expand the factor \(S\) in \(S\cdot S|S|\) and in \(S\cdot S|S|^3\). For a conditional remainder of absolute value \(x\), the contributions of a single sign of magnitude \(b\) are respectively
\[
 C_2=\begin{cases}2b^2x&x\ge b,\\b^3+bx^2&x<b,\end{cases}
\qquad
 C_4=\begin{cases}4b^2x^3+4b^4x&x\ge b,\\b^5+6b^3x^2+bx^4&x<b.\end{cases}
\]
The conditional first and third absolute moments are \(m_1=\max(x,b)\) and \(m_3=\max(x,b)^3+3\max(x,b)\min(x,b)^2\). The literal algebra gives \(C_2=2b^2m_1-b(b^2-x^2)_+\) and \(C_4=4b^2m_3-8b^4m_1+b(b^2-x^2)_+(5b^2-x^2)\). Sum over the coordinates, integrate and substitute the third-moment identity into the fifth. This proves (2). In the source certificate the identities are additionally tested on the actual finite signed sums without normalization, where the factors in the second identity are \(8V^2-8Q_4\) and \(5b^2-R_i^2-4V\) with \(V=\sum a_i^2,\ Q_4=\sum a_i^4\).

In our case every \(5a_i^2\le4\), so the entire last sum in (2) is nonpositive:
\[
 M_5\le 8(1-q)M_1,\qquad
 M_5/\mu_5\le (1-q)m <m^5 . \tag{3}
\]
The strict inequality follows from \(m\ge1-q/4>0\) and strict Bernoulli \((1-q/4)^4>1-q\) for \(q>0\). This alone proves the arbitrary-real-weight critical exponent \(p=5\). The new defect term accounts for exactly the configurations not covered by the equal-weight odd-moment telescoping law in Eriksson §5.

## 3. Fixed-fourth-mass comparison and the Gaussian-shift Mellin inequality

Use the fixed-\(q\) theorem of Gao–Qian cited above. For \(Y=q^{1/4}\epsilon+\sqrt{1-\sqrt q}\,G=\sqrt s\,\epsilon+\sqrt{1-s}\,G\), any even \(C^4\) test function with convex fourth derivative and polynomial growth has \(\mathbb E\Phi(S)\le\mathbb E\Phi(Y)\). In particular set \(U_p=\mathbb E|Y|^p\), \(u=U_5/\mu_5\), \(v=U_4/\mu_4=1-2q/3\), and obtain \(M_p\le U_p\) for all \(p\ge5\), and
\[
 \Delta(t):=\mathbb E(|Y|-t)_+^5-\mathbb E(|S|-t)_+^5\ge0,\quad t\ge0. \tag{4}
\]
Indeed the fourth derivative of \((|x|-t)_+^5\) is \(120(|x|-t)_+\), convex and continuous also for \(t=0\). Both fourth moments equal \(3-2q\), so differentiation gives
\[
 |\Delta'(t)|\le 5(3-2q)\le15. \tag{5}
\]
We have \(\Delta(0)=U_5-M_5\), so by (3), for \(D=(u-m(1-q))_+\) and (4), \(\Delta(t)\ge(\mu_5D-15t)_+\). All these are one-dimensional expectations, not an actual random-number, graph, or numerical computation problem.

Next show that the Gaussian-normalized spike moment has a log-concave Mellin profile. This uses only a scalar density shape. The density of \(Y^2\) on \(y>0\) is \(y^{-1/2}f(y)\), where \(f(y)\) is a positive constant times
\[
 e^{-y/(2(1-s))}\cosh\!\left(\frac{\sqrt{s}\sqrt y}{1-s}\right).
\]
It is log-concave: the derivative with respect to \(y\) of \(\log\cosh(c\sqrt y)\) is \((c^2/2)\tanh(c\sqrt y)/(c\sqrt y)\), decreasing for \(y>0\), since \(\tanh t/t\) is decreasing. For clarity the precise normalized Mellin inequality follows without using an unproved continuous analogue of the even-moment log-concavity of Rademacher sums. If \(0<b_0<b_1\), choose \(A,b>0\) so \(Ae^{-by}\) matches the integrals of \(f(y)y^{b_j-1}\), \(j=0,1\); these constants exist by the explicit positive gamma moment ratio \(b^{-(b_1-b_0)}\Gamma(b_1)/\Gamma(b_0)\). Log-concavity of the ratio \(f/(Ae^{-by})\) implies that the signed density difference is negative, positive, negative, allowing zeros. Unless identically zero it must have both crossings in \((0,\infty)\), since otherwise the two matching moments cannot both vanish (multiply the difference by \(y^{b_0-1}\) and \(y^{b_1-b_0}\) minus its value at a single crossing). For any \(b_2>b_1\), after dividing by \(y^{b_0-1}\), subtract from \(y^{b_2-b_0}\) the secant affine function of \(y^{b_1-b_0}\) through the two crossings. Strict convexity of the resulting power function gives the sign pattern positive, negative, positive. Thus the product with the signed density difference is nonpositive, and the two subtracted terms integrate to zero. This proves that the \(b_2\) Mellin integral of \(f\) is no larger than that of \(Ae^{-by}\). The gamma-normalized exponential moments of the latter have affine logarithm. Taking \(b_j=(p_j+1)/2\) proves the desired extrapolation with the Gaussian normalizing moments \(\mu_{p_j}\).

In particular, for \(0\le\delta\le1\),
\[
 U_{5+\delta}/\mu_{5+\delta}\le u^{1+\delta}v^{-\delta}, \tag{6}
\]
and for every \(p\ge6\),
\[
 U_p/\mu_p\le (U_6/\mu_6)^{p/6}. \tag{7}
\]
For \(s=0\) these assertions hold by equality, though this endpoint is not a finite nonzero unit vector.

## 4. Real orders 5 to 6: transfer of the fifth deficit

Let \(p=5+\delta\), \(0<\delta\le1\). The positive identity \(\int_0^\infty (|x|-t)_+^5 t^{\delta-1}dt=|x|^{5+\delta} B(\delta,6)\) and (4)–(5) give
\[
 U_p-M_p\ge \mu_5 D\,(\mu_5D/15)^\delta K_\delta,\qquad
 K_\delta=\frac{(\delta+2)(\delta+3)(\delta+4)(\delta+5)}{120}\ge1.
\]
To see this, integrate the lower triangle \(\mu_5 D-15t\) from \(0\) to \(\mu_5D/15\), and divide by \(B(\delta,6)=120/[\delta(\delta+1)\cdots(\delta+5)]\). The formula holds also for \(D=0\) by using the zero right side. Log-convexity of the ordinary Gaussian moments gives \(\mu_{5+\delta}\le\mu_5(\mu_6/\mu_5)^\delta\), and \(\mu_5^2/(15\mu_6)=128/(225\pi)>1/6\) using \(\pi<22/7\). Dividing and applying (6) yields
\[
 M_p/\mu_p\le u^{1+\delta}v^{-\delta} -
 \frac{(u-m(1-q))_+^{1+\delta}}{6^\delta}. \tag{8}
\]

We give an elementary polynomial upper bound for \(u\) needed in the scalar verification:
\[
 u\le U(s):=1-\tfrac54s^2+\tfrac13s^3+\tfrac3{40}s^4,\quad 0\le s\le4/5. \tag{9}
\]
Put \(g(z)=\mathbb E|G+z|^5/\mu_5\), so Gaussian integration by parts gives \(g''+zg'-5g=0\) (differentiate and use \(\mathbb E[G(G+z)|G+z|^3]=4\mathbb E|G+z|^3\)). Evenness and \(g(0)=1\) give \(g''(0)=5\). If \(j(w)=g(\sqrt w)\), then \(2w j''+(1+w)j'-(5/2)j=0\). The function \(f(s)=(1-s)^{5/2}j(s/(1-s))=u\) satisfies \(f(0)=1,f'(0)=0\) and
\[
 {\cal L}f=0,\qquad {\cal L}=2s(1-s)^2\frac{d^2}{ds^2}+[1+6s(1-s)]\frac{d}{ds}+\tfrac{15}{2}s.
\]
Direct polynomial differentiation gives \({\cal L}U=s^3(29/40-13s/10+9s^2/16)\ge0\) on \([0,4/5]\) (the quadratic decreases there and its right endpoint is positive). Since \(f>0\), the Wronskian \(W=fU'-Uf'\) satisfies \(W'+[1+6s(1-s)]/[2s(1-s)^2]\,W=f{\cal L}U/[2s(1-s)^2]\ge0\). The integrating factor near \(s=0\) is a positive constant times \(\sqrt s(1+O(s))\) and \(W(0)=0\), so its integrated equation gives \(W\ge0\). Therefore \(U/f\) is nondecreasing from 1, proving (9).

To prove \(M_p/\mu_p<m^p\) from (8), it remains to show
\[
 u^{1+\delta}v^{-\delta}-\frac{(u-m(1-q))_+^{1+\delta}}{6^\delta}-m^{5+\delta}<0. \tag{10}
\]
For fixed \(m\), the left side is nondecreasing in \(u\): the derivative in the positive-part regime is \((1+\delta)((u/v)^\delta-((u-m(1-q))/6)^\delta)\ge0\), and outside it the same conclusion is immediate. For \(m_0\le m\le1\), \(u\le U(s)\le1\), its derivative in \(m\) is at most \(-5(21/25)^5+2<0\), including the zero-boundary limit. Thus (10) reduces to \(u=U(s)\), \(m=m_0\).

For this reduced case use names
\[
 M=m_0,\quad V=1-2s^2/3,\quad
 D=U-M(1-s^2),\quad E=U-M^5,\quad
 R=U/(MV),\quad A=U(1-R),\quad L=\log(6/D).
\]
For \(0<s\le4/5\) the following polynomial identities show that \(D>0,\,0<R<1,\,U\le1\):
\[
 D=s^3(1/3-33s/160+s^3/32),\qquad
 MV-U=s^2((1-s)/3+59s^2/480-s^4/48).
\]
In particular \(E<D\), since \(M^4>1-s^2\) by Bernoulli. If \(E\le0\), (10) is immediate (strictly so since \(D>0\)). Otherwise
\[
 U^{1+\delta}/V^\delta-M^{5+\delta}
 =M^\delta [E-U(1-R^\delta)].
\]
If its bracket is nonpositive we are already done. If positive, \(M^\delta\le1\), and \(1-R^\delta\ge\delta(1-R)\) by convexity of \(R^\delta\) in \(\delta\) on \([0,1]\). It is therefore sufficient to prove
\[
 A\delta+D e^{-L\delta}>E,\qquad 0\le\delta\le1. \tag{11}
\]

We verify (11) rigorously, over its entire continuous domain, not just at a mesh of exponents or coefficients. If \(A\ge DL\), the left side is nondecreasing for \(\delta\ge0\), so its minimum is \(D>E\). Otherwise its minimum over the larger half-line is
\[
 (A/L)[1+\log(DL/A)]\ge (A/L)(3z-1)/(z+1),\qquad z=DL/A>1,
\]
by \(\log z\ge2(z-1)/(z+1)\).

For \(0<s\le2/25\), \(D\le s^3/3\) and \(A\ge(1-5s^2/4)(1-s)s^2/3\) from the displayed factorizations, \(MV\le1\) and \(U\ge1-5s²/4\). Since \(x\log(6/x)\) increases on this small domain, \(DL\le (s^3/3)\log(18/s^3)\). The function \(s\log(18/s^3)\) increases for these \(s\), and its value at \(2/25\) is strictly smaller than \((1-5(2/25)^2/4)(1-2/25)\), as checked exactly by rational log enclosure; hence \(A>DL\).

For \(2/25\le s\le4/5\) use the included exact rational interval checker, independently replayable with default Python and no numerical libraries. It covers the whole compact interval with 72 initial intervals of length \(1/100\), adaptively splits 9 times and accepts 81 intervals: 26 certify \(E\le0\) and 55 strictly certify (11). The latter evaluate the factored polynomials for \(D,E,MV-U\) by rational interval operations. On a given interval let \(E_+\) be an upper bound and \(A_-,D_->0\) lower bounds, \(L_+\) an upper bound on \(\log(6/D_-)\). Uniformly the left side of (11) is at least \(A_-\delta+D_-e^{-L_+\delta}\). Compute \(z=D_-L_+/A_-\). If \(z\le1\), use \(D_-\); otherwise use \((A_-/L_+)(3z-1)/(z+1)\). Each bound strictly exceeds \(E_+\); the minimum of all rational margins has positive floor \(159678161/10^{14}\). Log bounds are rational only: reduce the argument to \([1,2]\) by a power of 2; for \(w=(x-1)/(x+1)\in[0,1/3]\), the 14-term sum \(2\sum_{j=0}^{13}w^{2j+1}/(2j+1)\) plus \(2w^{29}/[29(1-w^2)]\) is an upper bound, with the same formula also for \(\log2\). Thus no continuous-domain or transcendental sign test is left numerical. This proves (11), then (10), completing all real \(5<p\le6\).

## 5. All remaining real orders at least 6

The sixth moment of the comparator is exact, \(U_6=15-30q+16q^{3/2}\), by the Gaussian and symmetric two-point moment expansions. We have
\[
 U_6/\mu_6=1-2q+\tfrac{16}{15}q^{3/2}<(1-q/4)^6
 \qquad(0<q\le1).
\]
Indeed the sixth power is at least \(1-\frac32q+\frac{15}{16}q^2-\frac5{16}q^3\) by its literal binomial expansion (the remaining terms are nonnegative in sum). Subtract the proposed upper moment, divide by \(q\), and put \(s=\sqrt q\): the polynomial \(\frac12-\frac{16}{15}s+\frac{15}{16}s^2-\frac5{16}s^4\) has strictly positive degree-four Bernstein coefficients on \([0,1]\), checked exactly in the certificate. Thus by (7), \(M_p/\mu_p\le U_p/\mu_p\le(U_6/\mu_6)^{p/6}<(1-q/4)^p\le m^p\) for every real \(p\ge6\). Together with §§2,4 and the dominant-coefficient cases in §1 this proves strict optimality over the entire requested range.

## 6. Reproducibility

`verify.py` performs **733 exact assertions**: 81 exhaustive continuous-interval certificates for the scalar comparison, polynomial and rational sign controls for the Wallis recurrence, ODE supersolution and sixth-moment Bernstein bound, and the actual third/fifth defect identities for 209 literal deterministic finite signed-sum lists and the corresponding 200 nonpositive-defect cases. No floating operations, no numerical optimization, no search-dependent root inference. The included rational pi enclosure uses Machin's identity, alternating arctan series. `replay.sh` verifies SHA256SUMS, regenerates the JSON evidence and compares the bytes. The exact checker is evidence supporting the finite algebra and complete scalar threshold; the analytic steps are proved above. No Lean formalization is claimed at this checkpoint.
