# Ditzian's conjugate-exponent conjecture is false: sharp asymmetric endpoint laws for the classical Landau constant

## Main theorem

For \(1<p<\infty\), let
\[
C_p=\sup_{0\ne f\in W^{2,p}(\mathbb R)}
 \frac{\|f'\|_p^2}{\|f\|_p\,\|f''\|_p},\qquad R_p=(C_p/2)^p.
\]
Use either real or complex functions; the constants are equal, as explained below. The classical endpoint constants are \(C_1=C_\infty=2,\ C_2=1\).

**Theorem.** The following two sharp endpoint asymptotics hold:
\[
\boxed{\lim_{p\to\infty}p^{3/2}R_p=\frac{4}{\sqrt{\pi e}}}
\tag{1}
\]
and, writing \(\epsilon=p-1\downarrow0\),
\[
\boxed{\log R_{1+\epsilon}
=\epsilon\log\epsilon+
  \left(\frac12-\log4\right)\epsilon+o(\epsilon).}
\tag{2}
\]
Moreover, if \(p'=p/(p-1)\), then
\[
\boxed{C_{p'}>C_p\quad\text{for every real }p\ge2^{42}.}
\tag{3}
\]
In particular Ditzian's 2000 conjecture of equality of the sharp whole-line Landau–Kolmogorov constants at conjugate exponents is false, already for first versus second derivatives. Indeed \(\log(C_p/2)=-\frac32(\log p)/p+O(1/p)\), whereas \(\log(C_{p'}/2)=-(\log p)/p+O(1/p)\). The theorem proves sharp rates and leading coefficients, not an explicit constant at every interior exponent, nor a statement about higher derivative orders, discrete differences, or numerical differentiation.

### Direct primary context and novelty limits

* Z. Ditzian, [Remarks, questions and conjectures on Landau–Kolmogorov-type inequalities](https://files.ele-math.com/articles/mia-03-02.pdf), Math. Inequal. Appl. 3 (2000), 15–24, §1 equation (A), printed p. 17, asks equality of \(K(n,k,L_p(\mathbb R))\) and \(K(n,k,L_q(\mathbb R))\) for \(1/p+1/q=1\). His \(K(2,1,L_p)^2\) is the \(C_p\) above. Theorem 1.1 there proves equality of the real-line and periodic constants. The present proof uses literal monotone arcs and periodic test functions; it does not depend on the conjecture or a duality assertion.
* F. Gesztesy, R. Nichols and J. Stanfill, [A survey of some norm inequalities](https://arxiv.org/pdf/2102.00125v2), 2021, Example 3.3, equations (3.5)–(3.6), gives the endpoint values, continuity in \(p\), and identifies the interior exact-constant problem as unresolved. No operator-theoretic extension is asserted here.
* Z. M. Franco, H. G. Kaper, M. K. Kwong and A. Zettl, [Bounds for the best constant in Landau's inequality on the line](https://doi.org/10.1017/S030821050001297X), Proc. Roy. Soc. Edinburgh A 95 (1983), 257–262. The official abstract states explicit upper/lower bounds and a disproof of the earlier Gindler–Goldstein conjecture; it predates Ditzian's distinct 2000 conjecture. Full text of these historical bounds was not accessible on the publisher landing page, so individual historical finite-\(p\) bounds are not claimed to be surpassed and their asymptotic details are not reconstructed.
* H. Castro, [Simple proofs of a Gagliardo–Nirenberg inequality and their extensions](https://arxiv.org/html/2610.40849v1), Oct 29, 2026, §2, equation (3) and Remark 3, gives non-sharp elementary and other proofs for same exponents. The ODE argument in §2.3 proves an inequality with constant 2 in the unsquared normalization; it does not determine the sharp endpoint rates above.
* [Eriksson's December 2026 preprint](https://airr.science/papers/ARR-2026-5PW8XKC0C688HTTN/versions/v1/) concerns the **discrete** Landau–Kolmogorov inequality, expressly distinct from the present continuous problem. The December 2026 Karlin endpoint result concerns a finite interval with uniform bounds, [Hexagon 2612.04803](https://hexagonmath.org/pdf/2612.04803v1), not conjugate whole-line \(L^p\) constants.
* Direct current arXiv/GitHub/2025–26/December searches for Ditzian conjugacy and the whole-line same-\(p\) endpoint asymptotics found no equal-scope answer. The cited older 1983 abstract and later open discussion are recorded conservatively; this is a bounded literature screen, not an absolute priority guarantee.

All derivations below are scalar real-variable integration and changes of variables. No discrete operator, spectral method, Fourier transformation, Gram certificate, optimizer, numerical derivative implementation, or measured hardware claim.

## 1. Exact reduction to monotone arcs

Take a smooth real compactly supported nonconstant \(f\); density then gives the inequality on \(W^{2,p}(\mathbb R)\). Decompose the open set \(f'\ne0\) into interval components (possibly countably many). Each component is a strictly monotone arc, with zero endpoint derivatives. On one arc normalize the ordinate and speed:
\[
 f=L(t+c),\quad -1<t<1,\quad |f'|=V\sqrt{h(t)},\qquad L,V>0,
\]
where \(L\) is half the height difference, \(V=\max|f'|\) on the arc, and \(c\) is its scaled midpoint height. Thus \(h\) is continuous, \(0<h\le1\) on the interior, \(h(\pm1)=0,\ \max h=1\). On compact subarcs it is differentiable and \(f''=V^2 h'(t)/(2L)\), for either traversal direction; the absolute Jacobian is \(L/(V\sqrt h)\).

Define
\[
 A=A_p(h,c)=\int_{-1}^1 |t+c|^p h^{-1/2}\,dt,\quad
 B=B_p(h)=\int_{-1}^1 h^{(p-1)/2}\,dt,\quad
 D=D_p(h)=\int_{-1}^1 |h'|^p h^{-1/2}\,dt.
\tag{4}
\]
The three physical \(p\)-th-power integrals on this arc are respectively
\[
 (L^{p+1}/V)A,\quad LV^{p-1}B,\quad
 2^{-p}V^{2p-1}L^{1-p}D.
\]
Consequently the squared middle integral divided by the product of the other two equals \(2^p B^2/(AD)\). Since \(D<\infty\) and \(h\le1\), ordinary \(W^{1,p}\) regularity holds through the two endpoints by integrating the derivative; it also follows by restriction to compact interior intervals and passage to the endpoints. All changes of variables may first be made on such intervals and then passed by nonnegative integration.

Let \(S_p\) be the supremum of \(B^2/(AD)\) over all such positive interior \(W^{1,p}\) profiles with finite \(A,D\), and all real \(c\). This enlarged class suffices for upper bounds. By Cauchy's inequality applied to the sum of the arc-wise inequalities for the middle integrals,
\[
 \left(\int_{\mathbb R}|f'|^p\right)^2
 \le 2^p S_p\int_{\mathbb R}|f|^p\int_{\mathbb R}|f''|^p .
\]
Indeed the middle integral is the sum over the arcs, and any contributions from their complement to the extreme integrals are nonnegative. Hence
\[
 R_p\le S_p .
\tag{5}
\]
Conversely, for each explicit profile used below, \(h^{-1/2}\) is integrable. Parametrize the increasing arc by the inverse of \(\int_{-1}^t h^{-1/2}\,dt\), giving a function with derivative \(\sqrt h\) and second derivative \(h'/2\). Reflect the arc in time at its endpoints to obtain a periodic \(W^{2,p}\) function; the first derivative is zero at the two joins and the second derivative has the integrals displayed above, so no extra derivative measures arise. Its quotient is the chosen value of \(B^2/(AD)\) in the normalization of \(R_p\). Taking increasingly many periods and cutting off over two fixed-length end intervals shows that the same value is a lower bound for \(R_p\) on the line (the three integrals have the original periodic terms times the number of periods plus \(O(1)\)). Alternatively use Ditzian's Theorem 1.1. Thus every explicit profile used in the lower bounds is physically realized, not just a formal test.

For complex \(f\), apply the scalar real inequality to \(\operatorname{Re}(e^{i\theta}f)\) for every \(\theta\), after writing it in terms of its three \(p\)-th-power integrals. Integrate the resulting middle-integral bound over the circle and use Cauchy. The integral of \(|\operatorname{Re}(e^{i\theta}z)|^p\) is a fixed positive multiple of \(|z|^p\), the same for all three derivatives. It cancels, proving the same constant. Real functions give the reverse lower bound. This is just an average of scalar real inequalities.

## 2. Large \(p\): uniform coarse estimate and explicit comparison

Here \(p\ge2\). Let \(W(s)\) be the length of \(\{t:h(t)\ge s\}\), for \(0<s<1\). The first and last points where the level \(s\) is reached are separated by a distance at least \(W(s)\). If the two outer intervals have lengths \(\ell_1,\ell_2\), their total is at most \(2-W(s)\); the change of \(h\) from zero to \(s\) on each requires, by Hölder,
\[
 D\ge \int |h'|^p
 \ge s^p(\ell_1^{1-p}+\ell_2^{1-p})
 \ge 2s^p(1-W(s)/2)^{1-p}.
\tag{6}
\]
The same calculation at a point of maximum gives \(D\ge2\). Set \(\beta=(p-1)/2\), \(a=p/(p-1)\), \(d=(D/2)^{1/(p-1)}\). Then
\[
 W(s)\le2(1-s^a/d),\qquad
 B=\beta\int_0^1 s^{\beta-1} W(s)\,ds
 \le2\left(1-\frac{\beta}{(\beta+a)d}\right)
 \le\frac{16(1+\log D)}p .
\tag{7}
\]
For the last inequality use \(d\ge1\), \(1-1/d\le\log d\le2\log(D)/p\), \(a/\beta\le8/p\).

By the endpoint Hölder inequality \(h(-1+s),h(1-s)\le D^{1/p}s^{1-1/p}\) for \(0<s<1\). At least one endpoint has \(|t+c|\ge1\) there; on its inward segment of length \(1/p\), \(|t+c|\ge1-1/p\). Thus
\[
 A\ge\frac14 D^{-1/(2p)}p^{-1/2-1/(2p)} .
\tag{8}
\]
Here \((1-1/p)^p\ge1/4\) for \(p\ge2\), and the elementary integral of \(s^{-(p-1)/(2p)}\) gives the displayed power.

Combining,
\[
 \frac{B^2}{AD}
 \le 1024\,p^{-3/2+1/(2p)}(1+\log D)^2D^{-1+1/(2p)}
 \le 2^{14}p^{-3/2}.
\tag{9}
\]
Indeed \(p^{1/(2p)}\le2\), \(D^{-1+1/(2p)}\le D^{-3/4}\), and \((1+y)^2 e^{-3y/4}\le8\) for \(y\ge0\), by elementary differentiation. In particular the stronger first bound in (9), after multiplication by \(p^{3/2}\), tends to zero uniformly whenever \(D\to\infty\).

Already \(h=1-|t|,\ c=0\) gives
\[
 B=\frac4{p+1},\quad D=4,\quad A=2\int_0^1 t^p(1-t)^{-1/2}\,dt\le4/\sqrt p,
 \qquad B^2/(AD)\ge\frac1{4p^{3/2}} .
\tag{10}
\]
This follows from \(t^p\le \exp(-p(1-t))\) and the Gaussian integral. It is not yet sharp in its leading constant.

## 3. Exact large-\(p\) limit

Put \(s_p=1-1/(2p)\) and \(g=h^{s_p}\). Its ordinary derivative energy is
\[
 L_g:=\int_{-1}^1 |g'|^p=s_p^p D\ge2,\qquad
 B=\int_{-1}^1 g^{b_p},\quad b_p=\frac{p-1}{2s_p}.
\tag{11}
\]
The equality follows by the chain rule on the strictly positive interior. It is valid globally: the derivative is \(L^p\) by \(D<\infty\), and \(g\) is continuous to zero at the endpoints, so integration gives \(W^{1,p}\) regularity. Alternatively use \((h+\delta)^{s_p}-\delta^{s_p}\) and weak compactness. This is a scalar reparametrization, not a numerically applied smoothing operator.

By (9)–(10), to obtain a positive limiting normalized supremum it suffices to consider sequences of profiles with bounded \(D\) and hence bounded \(L_g\). Along a subsequence take \(L_g\to L\in[2,\infty)\). Applying the width calculation (6) to \(g\) (ordinary derivative energy \(L_g\)) and integrating against \(b_p\) gives
\[
 B\le 2\left(1-\frac{b_p}{b_p+p/(p-1)}(2/L_g)^{1/(p-1)}\right),
 \quad\limsup p B\le2(2+\log(L/2)).
\tag{12}
\]
For the denominator, endpoint Hölder gives \(g(-1+s),g(1-s)\le L_g^{1/p}s^{1-1/p}\) on \(0<s<1\). Using \(h=g^{1/s_p}\), and the convex even power inequality
\[
 |1-s+c|^p+|-1+s+c|^p\ge2(1-s)^p,
\]
gives the stronger symmetric lower estimate, even for arbitrarily moving \(c\),
\[
 A\ge 2 L_g^{-1/(2ps_p)} \int_0^1 (1-s)^p s^{-(p-1)/(2p-1)}\,ds.
\tag{13}
\]
Consequently \(\liminf \sqrt p\, A\ge2\sqrt\pi\). For completeness, substituting \(y=ps\) in the integral gives integrand \((1-y/p)^p y^{-b}\) with \(b=(p-1)/(2p-1)\to1/2\) and prefactor \(p^{b-1}\). Domination by \(e^{-y}\max(1,y^{-2/3})\) on \(y>0\), together with \(p^{b-1/2}\to1\), gives the claimed beta-integral limit. Also \(D=s_p^{-p} L_g\to\sqrt e\,L\). Combining,
\[
 \limsup p^{3/2}\frac{B^2}{AD}
 \le \frac{2(2+\log(L/2))^2}{\sqrt{\pi e}\,L}
 \le\frac4{\sqrt{\pi e}} .
\tag{14}
\]
The last maximum is attained at \(L=2\): with \(y=\log(L/2)\ge0\), \((2+y)^2 e^{-y}\) is nonincreasing.

The sharp constructive lower choice is
\[
 g(t)=1-|t|,\quad h(t)=(1-|t|)^{1/s_p},\quad c=0.
\]
It has \(L_g=2\), \(D=2s_p^{-p}\to2\sqrt e\), \(B=2/(1+b_p)\sim4/p\), and
\[
 A=2\int_0^1 t^p(1-t)^{-1/(2s_p)}\,dt\sim2\sqrt{\pi/p}.
\]
The same dominated substitution applies with exponent \(1/(2s_p)=p/(2p-1)\to1/2\). The inverse arc time is finite because that exponent is less than one for \(p>1\). §1 realizes these profiles. Combining the upper and lower proves (1).

## 4. Small \(p-1\): reduce to a single peak and control the defect

Write \(r=1+\epsilon\), initially \(0<\epsilon<1/2\). We may restrict the supremum \(S_r\) to \(h\) nondecreasing up to some maximum and nonincreasing thereafter. In fact fix a point \(t_*\) with \(h(t_*)=1\); replace \(h(t)\) on the left by its running maximum from \(-1\), and on the right by its running maximum backwards from \(1\). This replacement is pointwise greater or equal, so \(B\) increases and \(A\) decreases. Running maxima of absolutely continuous functions are absolutely continuous: an increase between two points is bounded by the integral of the absolute derivative on the intervening interval. Their derivative is zero a.e. away from the contact set, and equals the old derivative a.e. on it (the derivatives of two AC functions coincide a.e. on their equality set). Therefore \(D\) cannot increase. The boundary traces remain zero and the maximum remains one.

Put \(v=\sqrt h\). It is now monotone on each side, continuous, and absolutely continuous there. For instance apply the scalar chain rule with \(\sqrt{h+\delta}\) and let \(\delta\downarrow0\); monotone substitution gives the total derivative integral exactly equal to the difference of the endpoint square roots, so there is no singular part. Equivalently a monotone AC composition with the increasing AC square-root function has the null-set property and bounded variation. Define
\[
 a_r(c)=\int_{-1}^1 |t+c|^r\,dt,\quad
 E=A-a_r(c)=\int |t+c|^r(1/v-1)\,dt,\quad
 J=\int(1-v)\,dt .
\tag{15}
\]
Always \(B=\int v^\epsilon\le2\) and
\[
 D=2^r\int |v'|^r v^\epsilon.
\tag{16}
\]

First suppose \(|c|\le1/2\). On the leftmost quarter unit of the interval, \(|t+c|\ge1/4\); on the rightmost quarter the same holds. Since \(1-v\) is nonincreasing before the peak and nondecreasing after it, its integral on each side is at most eight times its integral on the outermost quarter unit of that side (or simply the integral itself when the side is shorter). Since \(1/v-1\ge1-v\), we have
\[
 J\le8\cdot 4^r E\le128 E .
\tag{17}
\]
Here \(E>0\), since a continuous \(v\) starts from zero and \(|t+c|>0\) near at least one endpoint.

Hölder with the weight \(1-v\) gives
\[
 \left(\int |v'|[v(1-v)]^{\epsilon/r}\right)^r
 \le\int |v'|^r v^\epsilon\cdot J^\epsilon .
\tag{18}
\]
The numerator's unpowered integral is \(2\int_0^1[z(1-z)]^{\epsilon/r}\,dz\) by the ascent and descent. Jensen's inequality for the exponential, using \(\int_0^1\log(z(1-z))\,dz=-2\), gives it at least \(2e^{-2\epsilon/r}\). Therefore
\[
 D\ge4^r e^{-2\epsilon} (128 E)^{-\epsilon}.
\tag{19}
\]
Since \(a_r(c)\ge a_r(0)=2/(r+1)=:a_0\),
\[
 \frac{B^2}{AD}\le e^{O(\epsilon)}\frac{E^\epsilon}{a_0+E}
 \le e^{O(\epsilon)}\epsilon^\epsilon .
\tag{20}
\]
The second inequality follows by maximizing the one-variable expression at \(E=\epsilon a_0/(1-\epsilon)\) and noting \(a_0\to1\).

If \(|c|>1/2\), there is a uniform strict gap below one for all sufficiently small \(\epsilon\): \(a_r(c)\ge a_r(1/2)\to5/4\). Hölder without the weight \(1-v\) gives from total variation \(\int |v'|v^{\epsilon/r}=2r/(2r-1)\) that
\[
D\ge 2^{r+1}(r/(2r-1))^r\to4 .
\tag{21}
\]
Hence \(B^2/(AD)\le 4/(a_r(1/2)D)<1\) by a fixed amount as \(\epsilon\to0\). This bound is uniform for all shifts of this size.

A coarse explicit lower profile, also used later for the explicit disproof, is
\[
 h(t)=\min(1,(1-|t|)/\epsilon),\quad c=0.
\tag{22}
\]
It gives
\[
 B=2\left(1-\epsilon^2/(2+\epsilon)\right),\quad
 D=4\epsilon^{-\epsilon},\quad A\le2/(2+\epsilon)+2\epsilon\le1+2\epsilon .
\]
For \(A\), the change from the all-one speed on either outer interval is at most the integral of \((s/\epsilon)^{-1/2}-1\), namely \(\epsilon\). Thus
\[
 R_{1+\epsilon}\ge B^2/(AD)\ge e^{-4\epsilon}\epsilon^\epsilon
 \qquad(0<\epsilon\le1/2).
\tag{23}
\]
The last step uses \(B^2\ge4(1-\epsilon)\ge4e^{-2\epsilon}\), and \(A\le e^{2\epsilon}\). The inverse arc has finite length.

## 5. Exact small-\(\epsilon\) coefficient: boundary layers and total variation

To establish the sharp next term in (2), consider any sequence of profiles approaching the enlarged supremum to a multiplicative factor \(e^{o(\epsilon)}\). By (23) and (5), they satisfy \(\log(B^2/(AD))\ge\epsilon\log\epsilon-O(\epsilon)\). We may use the monotone replacement in §4 and must have \(|c|\le1/2\) eventually by (21). Inequality (19) yields
\[
 \log(a_r(c)+E)\le\epsilon\log(E/\epsilon)+O(\epsilon).
\tag{24}
\]
This forces \(E=\Theta(\epsilon)\) and \(c=O(\sqrt\epsilon)\), as follows. If \(E\ge2\), \(\log(a_r(c)+E)\ge\log E\) contradicts (24) for all sufficiently small \(\epsilon\); thus \(E\) is bounded. The right of (24) then has upper bound tending to zero, so \(a_r(c)+E\le1+o(1)\), while \(a_r(c)\ge a_0\to1\). Consequently \(E=o(1)\) and \(c=o(1)\). More quantitatively, \(a_r''(c)=r[(1+c)^{r-1}+(1-c)^{r-1}]\ge1\) on \(|c|\le1/2\) for small \(\epsilon\), hence \(a_r(c)\ge a_0+c^2/2\). On these small-deviation profiles \(\log(a_r(c)+E)\ge c_0(E+c^2)-O(\epsilon)\) for an absolute \(c_0>0\). Substituting into (24) shows \(E/\epsilon+c^2/\epsilon\le C(1+\log(E/\epsilon))\). The right grows sublinearly for \(E/\epsilon\to\infty\) and tends to negative infinity for \(E/\epsilon\to0\), proving the claim. Constants may depend on the bounded near-maximizing gap but not on the sequence index.

Split the total variation of \(v\) at level \(a=1-\delta\), where \(\delta=\sqrt\epsilon\). The left portion from the endpoint up to the **first** hitting of \(a\), and the right portion backwards to its last hitting, both lie within distance \(O(\sqrt\epsilon)\) of the corresponding endpoint: before hitting, \(1/v-1\ge1-v\ge\delta\). On a fixed outer quarter interval \(|t+c|^r\) is bounded below (since \(c=o(1)\)), and \(E=O(\epsilon)\), so the length before the hit is \(O(E/\delta)\). This also ensures the first hit occurs in that quarter interval for small \(\epsilon\). Call these two portions the low portions. All of their unweighted defect obeys
\[
 \int_{\rm low}(1/v-1)\le(1+O(\sqrt\epsilon))E
\tag{25}
\]
because \(|t+c|^r\ge1-O(\sqrt\epsilon)\) there. Plateaus at the splitting level can be assigned to the high portion; their derivative vanishes.

Use Hölder on the low portions, this time with the weight \(1/v-1\), which cancels the factor of \(v\) in the first power:
\[
 \int_{\rm low}|v'|^r v^\epsilon
 \ge
 \frac{\left(2\int_0^a (1-z)^{\epsilon/r}\,dz\right)^r}
      {[(1+O(\sqrt\epsilon))E]^\epsilon}.
\]
The unpowered numerator equals \(2(1-\delta^{1+\epsilon/r})/(1+\epsilon/r)=2a(1-\epsilon/r+o(\epsilon))\), since \(\delta\log\delta=o(1)\). Hence the corresponding part of \(D\) is at least
\[
 D_{\rm low}\ge4^r a^r E^{-\epsilon} e^{-\epsilon+o(\epsilon)}.
\tag{26}
\]
We cannot simply discard the high variation: its mass \(\delta\) is larger than \(\epsilon\). On the remaining high portion use ordinary Hölder with interval length at most two and weighted variation at least \(2\int_a^1 z^{\epsilon/r}\,dz\ge2\delta a^{\epsilon/r}\). It gives
\[
 D_{\rm high}\ge 2^{r+1}\delta^r a^\epsilon .
\tag{27}
\]
Divide (26) and (27) by \(4^r E^{-\epsilon}e^{-\epsilon}\). The low contribution is at least \(a^r(1+o(\epsilon))=1-\delta+o(\epsilon)\). The high contribution is at least
\[
 \delta\exp\{\epsilon(-\log2+\log\delta+\log a+\log E+1)\}
 =\delta+o(\epsilon).
\]
Here \(E=\Theta(\epsilon)\) and \(\delta |\log\epsilon|\to0\). This is the essential full-variation guard. Together,
\[
 D\ge4^r E^{-\epsilon}e^{-\epsilon+o(\epsilon)}.
\tag{28}
\]
Using \(B\le2\), \(A\ge a_0+E=1-\epsilon/2+E+O(\epsilon^2)\), and \(E=\Theta(\epsilon)\), we obtain along every near-maximizing sequence
\[
 \log(B^2/(AD))
 \le \epsilon\log E-E+(3/2-\log4)\epsilon+o(\epsilon)
 \le \epsilon\log\epsilon +(1/2-\log4)\epsilon+o(\epsilon).
\tag{29}
\]
The final elementary maximum uses \(E=\epsilon\). The near-maximizing sequence argument applies to the enlarged supremum, and consequently to \(R_r\), without assuming attainment.

### Literal sharp boundary profile

Fix \(r=1+\epsilon,\ k=\epsilon/2,\ \eta=\epsilon^2,\ a=1-\eta\). Starting at the left endpoint define the increasing part of \(v\) implicitly by
\[
 dt/dz=k z/(1-z),\qquad 0\le z\le a,\quad v=z .
\tag{30}
\]
Its width is \(k(-a-\log(1-a))=O(\epsilon|\log\epsilon|)=o(1)\). Then increase \(v\) from \(a\) to \(1\) linearly at slope one (width \(\eta\)). Reflect at the other endpoint and fill the intervening interval by \(v=1\). This gives a continuous \(h=v^2\) with the required zero endpoints, positive interior, maximum one, and finite inverse arc time. On a ramp \(dt/v=k/(1-z)\,dz\), so the latter assertion also holds at zero. Take \(c=0\).

On either initial ramp the unweighted defect integration is exactly
\[
 \int (1/v-1)\,dt=k a.
\]
The multiplier \(|t|^r\) tends uniformly to one on the two ramps, and the short linear completion contributes \(O(\eta^2)\). Hence \(E=\epsilon+o(\epsilon)\), \(A=1+\epsilon/2+o(\epsilon)\).

Also \(0\le2-B\le\epsilon\int-\log v\,dt=O(\epsilon^2)\). For the initial ramps this follows by (30), since \(\int_0^1(-\log z)z/(1-z)\,dz<\infty\), while the small completions contribute \(O(\eta^2)\). On the ramps \(v v'=(1-z)/k\), giving the literal energy
\[
 D_{\rm ramps}
 =2^{r+1}k^{-\epsilon}\frac{1-\eta^{1+\epsilon}}{1+\epsilon}.
\tag{31}
\]
The completion energy is \(O(\eta)\); the plateau contributes zero. Consequently
\[
 \log D=r\log4-\epsilon\log\epsilon-\epsilon+o(\epsilon).
\]
The quotient of this actual reflected periodic profile therefore satisfies
\[
 \log(B^2/(AD))
 =\epsilon\log\epsilon+(1/2-\log4)\epsilon+o(\epsilon),
\tag{32}
\]
which combined with (29) and §1 proves (2).

## 6. Explicit disproof for every sufficiently large conjugate exponent

For every \(p\ge2\), (9) gives
\[
 C_p^p \le 2^p 2^{14}p^{-3/2}.
\]
For \(p\ge3\), apply (23) at \(r=p/(p-1)\), \(\epsilon=1/(p-1)\), and raise the result to the power \(p/r=p-1\). This gives literally
\[
 C_{p'}^p \ge 2^p e^{-4}/(p-1).
\]
If \(p\ge2^{42}\), then \(\sqrt p\ge2^{21}>2^{14}e^4\), since \(e^4<64\). Therefore the latter bound strictly exceeds the former. This proves (3), including a fully specified pair \(p=2^{42}\) and conjugate \(p/(p-1)\), without relying on numerical root finding or on an ineffective asymptotic threshold. The stronger exact asymptotics of §§3 and 5 also give the divergence of their normalized endpoint losses.

## 7. Exact finite reproducibility controls

The standard-library replay verifies rational physical scalar profile integrals in (4), the literal running-maximum modification, level widths and estimates (6), the rational-power beta profiles attaining the large-\(p\) law, the exact threshold comparison from §6, and the elementary piecewise ramp integration identities. All checks use integer or rational arithmetic (including exact rational bounds for a few rational powers), no numerical differential system or fitting procedure. Asymptotic passages and all-function quantifiers are established by the analytic proof, not by finite checks.

Run python3 -B verify.py > fresh.json and compare fresh.json byte-for-byte with evidence.json; check SHA256SUMS.
