# Arbitrary-order clamped one-dimensional extremals: Hamiltonian sign-change rigidity

## Result and scope

For a positive integer \(n\), let \(X_{n,p}\) consist of real functions on \([0,1]\) with \(n\)-th weak derivative in \(L^p\) and traces \(u^{(j)}(0)=u^{(j)}(1)=0\), \(0\le j<n\). At \(p=1\) also consider the usual relaxed space: extend \(u\) by zero outside \([0,1]\), and require its distributional \(n\)-th derivative to be a finite signed measure of total variation at most one. For finite \(q\ge1\) put
\[
C_{n,p,q}=\sup_{u\ne0}\frac{\|u\|_q}{\|u^{(n)}\|_p}.
\]

**Theorem A.** For every \(n\ge1\), \(1<p<\infty\), \(1\le q<\infty\), the extremals form exactly one nonzero scalar ray (allowing negative scalar multiples). Its positive normalized element is strictly positive in the open interval, even about \(1/2\), strictly increasing on \([0,1/2]\), and strictly decreasing on \([1/2,1]\). For \(p=\infty\) the same conclusions hold; in fact a single positive function \(v_n\), independent of \(q\), dominates \(|u|\) pointwise whenever \(\|u^{(n)}\|_\infty\le1\). For \(p=1\), \(n\ge2\), the relaxed problem has a midpoint-even extremal, and the original Sobolev supremum is unchanged by restriction to even functions. We do not assert that every relaxed \(p=1\) extremal is even or unique.

The main assertion is stronger than extremal symmetry. Write \(p'=p/(p-1)\), \(\phi_p(t)=|t|^{p-2}t\), and \(\psi=\phi_{p'}\).

**Theorem B.** Let \(1<p<\infty\), and let \(f:[0,\infty)\to\mathbb R\) be continuous, nondecreasing, positive on \((0,\infty)\), and locally Lipschitz on \((0,\infty)\). Every positive clamped weak solution of
\[
w=\phi_p(u^{(n)}),\qquad w^{(n)}=(-1)^n f(u)
\tag{1}
\]
is midpoint-even and strictly midpoint-unimodal in values. Moreover two positive solutions of the same equation with the same Hamiltonian value (defined in §3) are identical. This includes singular endpoint slopes of power nonlinearities \(f(t)=\lambda t^{q-1}\), \(1<q<2\), and the constitutive law with \(p>2\) at its interior zeroes.

No claim for the other derivative orders \(k>0\) of the Nazarov–Shcheglova conjecture, explicit general numerical best constants, a computational differential solver, or measured hardware performance.

### Primary context (checked 2027-01-01)

* A. Nazarov and A. Shcheglova, [Steklov-type 1D inequalities (a survey)](https://arxiv.org/html/2101.10752v3), §4 Conjecture 1, asks midpoint-evenness of extremals for even derivative order \(k\). The present \(k=0\) branch is the undifferentiated quotient (8). Their survey was published in Proc. Steklov Inst. Math. 331 (2025), 134–147, [DOI](https://doi.org/10.1134/S0081543825601509). Classical \(n=1\) and Hilbert special cases are not new.
* T. Garmanova, [arXiv:2612.02815v1](https://arxiv.org/html/2612.02815v1), Dec 1, 2026, proves the separate first-derivative \(L^1\)/undifferentiated \(L^\infty\) constant-identity conjecture. The introduction explicitly identifies the resulting \(k=0,q=\infty\) slice of Conjecture 1; §§3,6 develop sign changes and comparison. Its Theorems 8.6 and 8.8 cover the corresponding endpoint \(p=\infty\) uniqueness and \(p=1\) symmetric measure existence for \(q=\infty\). We credit that prior, do not claim priority for this slice, and use elementary sign counting inspired by the established oscillation method. The new ingredient here is matching two flux values by an autonomous Hamiltonian, gaining two sign changes even without a prescribed pointwise forcing, including singular zero-accumulation guards.
* Garmanova and Sheipak, [arXiv:2606.22646](https://arxiv.org/abs/2606.22646), \(p=2,q=\infty\), all intermediate derivative orders. Mukoseeva and Nazarov, [J. Math. Sci. 210 (2015)](https://doi.org/10.1007/s10958-015-2589-9), concerns Hilbert-to-uniform embeddings. Neither is the finite-\(q\) theorem above.
* Boulton and Lang, [Nonlinear Anal. 236 (2023), 113362](https://doi.org/10.1016/j.na.2023.113362), prove symmetry and uniqueness for the second-derivative **Navier** boundary conditions \(u=u''=0\) at both ends; these are not the clamped boundary conditions \(u=u'=0\). Their exact equation and Theorems 2.1, 5.1 were checked.
* Eriksson, [Dec 2026 AIRR preprint](https://airr.science/papers/ARR-2026-3BADM8NJY39VGA5B/versions/v1/), despite broad title, treats the first-derivative \(L^1\)/undifferentiated \(L^\infty\) identity and special orders/exponents, not this finite-\(q\) theorem. Jleli and Samet [arXiv:2609.34516](https://arxiv.org/abs/2609.34516) similarly address that identity in one case.
* Searches on current arXiv, GitHub, December 2026 preprints and historical clamped nonlinear positive-solution symmetry found no equal-scope arbitrary-order finite-\(q\), arbitrary-\(p\) theorem. This is a bounded literature check, not an absolute priority guarantee.

## 1. Strict signs and forced comparison

For a continuous real function \(h\) let \(S(h)\) be the supremum of lengths minus one of strictly alternating nonzero sign samples in the interval, disregarding zeros; a nonzero constant-sign function has \(S=0\). When needed use essential sign samples for an a.e. derivative. The following three elementary facts follow by taking differences between alternating samples and invoking the mean-value theorem, or the integral of the derivative for an absolutely continuous function.

1. \(S(h')\ge S(h)-1\) when the right side is nonnegative. More precisely, \(r+1\) alternating samples beginning with sign \(\sigma\) give \(r\) ordered derivative samples beginning with sign \(-\sigma\).
2. If \(h(0)=h(1)=0\) and there are \(r+1\) alternating samples beginning with \(\sigma\), the two endpoint differences give \(r+2\) derivative samples beginning with \(\sigma\); hence \(S(h')\ge S(h)+1\). This is an assertion for every finite alternating list, also when the supremum is infinite.
3. For nonzero \(U\) with all \(n\) clamped traces, iterating the second fact gives \(S(U^{(n)})\ge S(U)+n\), preserving the first sign in the oriented sample version. These arguments apply also to \(U\in W^{n,\infty}\) at the last derivative, using intervals of positive measure for strict signs.

Suppose two real clamped functions \(u_i\) satisfy \(w_i=\phi_p(u_i^{(n)})\), \(w_i^{(n)}=(-1)^n F_i\), with bounded measurable \(F_1\ge F_2\). Put \(U=u_1-u_2\), \(W=w_1-w_2\). In the weak formulation \(w_i\in W^{n,\infty}\) (integrate the distributional identity), and \(u_i^{(n)}=\psi(w_i)\) is continuous. Strict increase of \(\psi\) gives \(\operatorname{sgn}U^{(n)}=\operatorname{sgn}W\). If \(U\) has a negative value, fact 3 gives \(n+1\) alternating samples of \(W\) beginning with a negative sign. Fact 1 iterated \(n\) times produces a derivative value of sign \(-(-1)^n\) for \(W^{(n)}\), impossible. Thus \(U\ge0\). Also \(S(W)\le n\), by fact 1 and the one sign of \(W^{(n)}\).

If \(U\not\equiv0\), then \(U>0\) in the interior. Indeed an interior zero with positive values on both sides gives four ordered derivative samples \(+,-,+,-\) from the endpoint and interior differences. With the \(n-1\) remaining clamped derivative steps this gives \(S(W)\ge n+2\). Otherwise \(U\) is identically zero from that interior zero to at least one endpoint. There \(W\) and its derivatives through \(n-1\) vanish; on the remaining interval the fixed sign of \(W^{(n)}\) and repeated integration from the boundary of the zero interval imply one weak sign of \(W\), again impossible because a nonzero clamped \(U\) gives at least \(n\ge1\) strict sign changes of \(W\). In particular ordered different forces give strict interior order. No linear inverse or positivity-preserving projection is used.

For any bounded real force \(F\), existence and uniqueness of the weak forced solution follow by minimizing the strictly convex coercive functional
\[
\frac1p\int |v^{(n)}|^p-\int Fv
\]
on the reflexive clamped Sobolev space. Coercivity follows from repeated integration from the left endpoint; compact uniform convergence and weak lower semicontinuity prove attainment. This also supplies §6's positive-force family.

## 2. Extremals are positive without rearrangement

For \(1<p<\infty\), normalize \(\|u^{(n)}\|_p=1\). Repeated integration and Hölder give uniform bounds and compactness in \(C[0,1]\) for a maximizing sequence; weak lower semicontinuity gives a maximizer, with unit norm by rescaling. Write \(M=C_{n,p,q}>0\).

For \(q>1\) put \(g=|u|^{q-2}u\), and at \(q=1\) put \(g=\operatorname{sgn}u\) including zero at zero. In either case \(\int gu=M^q\); Hölder shows \(u\) maximizes this linear functional on the unit derivative-norm ball. Differentiating the \(p\)-energy quotient (not the possibly nonsmooth \(L^1\) objective) yields
\[
(\phi_p(u^{(n)}))^{(n)}=(-1)^n\lambda g,\qquad
\lambda=M^{-q}.
\]
Let \(v\) be the forced solution for \(\lambda |g|\). By §1 \(v\ge u,-u\) and \(v>0\) in the open interval. If \(u\) has any interior zero then \(\|v\|_q>M\) by continuity. Testing the forced equation on \(v\) gives
\[
\|v^{(n)}\|_p^p=\lambda\int|g|v
\le M^{-1}\|v\|_q
\]
(the same proof at \(q=1\), where \(|g|\le1\)). Thus \(\|v\|_q/\|v^{(n)}\|_p\ge M(\|v\|_q/M)^{1-1/p}>M\), impossible. Consequently \(u\) has one strict sign throughout the interior. Change sign if needed. The force is \(f(u)=\lambda u^{q-1}\) for \(q>1\), and the constant \(\lambda\) when \(q=1\). Both meet (1).

## 3. Hamiltonian and boundary flux

For every positive solution of (1), \(u\in C^n\), \(w\in C^n\), by repeated integration of its continuous scalar force. Fact 3 gives at least \(n\) strict sign changes of \(w\), and \(w^{(n)}=(-1)^n f(u)\) is strictly of its fixed sign on the interior. Hence \(w\) has exactly \(n\) distinct interior roots, all simple, and no endpoint roots. Indeed an additional distinct zero, or a zero of multiplicity at least two at one of these roots, gives \(n+1\) zeros counted with multiplicity on the closed interval, so repeated Rolle gives a zero of \(w^{(n)}\) in the interior. The first sign of \(w\) is positive and its last sign \((-1)^n\), from the oriented version of fact 3. Therefore \(u^{(n)}(0)>0\) and \(u^{(n)}(1)\) has sign \((-1)^n\).

Put \(F(t)=\int_0^t f(s)\,ds\) and define
\[
\mathcal H[u](x)=\frac{|w(x)|^{p'}}{p'}
 +\sum_{j=1}^{n-1}(-1)^j w^{(j)}(x)u^{(n-j)}(x)+F(u(x)).
\tag{2}
\]
It is constant in \(x\). All terms are differentiable even when \(u^{(n)}=\psi(w)\) is not differentiable at an interior root: the first term differentiates to \(\psi(w)w'\), and all derivatives of \(u\) in the sum have order at most \(n-1\). That first derivative cancels the \(j=1\) product derivative of \(u^{(n-1)}\); consecutive terms telescope; the remaining derivative is \(\bigl((-1)^{n-1}w^{(n)}+f(u)\bigr)u'=0\). For \(n=1\) the sum is empty and the same remaining expression is immediate.

At both clamped endpoints every term except the first vanishes. Thus
\[
 w(0)>0,\quad w(1)=(-1)^n w(0),\quad
 \mathcal H[u]=|w(0)|^{p'}/p'.
\tag{3}
\]
For \(f(t)=\lambda t^{q-1}\) (constant at \(q=1\)), integrating (2) over the interval and integrating each summand \(j\) times by parts, with all boundary products containing a vanishing clamped trace, gives
\[
\mathcal H[u]=(n-1/p)\int |u^{(n)}|^p+\frac{\lambda}{q}\int u^q
 =(n-1/p+1/q)\int |u^{(n)}|^p .
\tag{4}
\]
The last equality is the weak equation tested on \(u\).

## 4. Rigidity at fixed Hamiltonian

Let \(u_1,u_2\) be positive solutions of (1) with the same constant (2). Set \(U=u_1-u_2\), \(W=w_1-w_2\). By (3), \(W(0)=W(1)=0\). Moreover
\[
\operatorname{sgn}U^{(n)}=\operatorname{sgn}W,\qquad
S(W^{(n)})\le S(U)
\tag{5}
\]
because \((-1)^n W^{(n)}=f(u_1)-f(u_2)\) has the weak sign of \(U\). If \(U\ne0\) and \(r=S(U)<\infty\), fact 3 gives \(S(W)\ge r+n\). Fact 2 on \(W\) and fact 1 on each of its \(n-1\) successive derivatives give
\[
 S(W^{(n)})\ge S(W)-n+2\ge r+2,
\]
contradicting (5). This applies to arbitrarily many finite samples of \(W\) if its sign count itself is infinite.

Here is the guard against an infinite sign count of \(U\). If infinitely many sign alternations occur, compactness yields a point \(a\in[0,1]\) in every neighborhood of which there are arbitrarily many such alternations. Repeated local Rolle shows vanishing jets \(U^{(j)}(a)=0\) for \(0\le j<n\); iterating fact 1 locally gives arbitrary alternations of \(U^{(n)}\), and by (5) of \(W\), so \(W^{(j)}(a)=0\) for \(0\le j<n\) as well. We use
\[
 U^{(n)}=A(x)W,\qquad W^{(n)}=(-1)^n B(x)U,
\]
where \(A\) is the secant slope of \(\psi\) between \(w_1,w_2\), \(B\) the secant slope of \(f\) between \(u_1,u_2\). Set the slopes to zero when the two arguments agree; the identities are unchanged.

On any compact interior interval \(B\) is bounded by the local Lipschitz condition and positivity. \(A\) is locally integrable. This is immediate if \(p'\ge2\), or at points where at least one flux is nonzero (use bounded derivative away from zero when the two arguments approach one another). At a common root \(a_0\) the roots of both fluxes are simple by §3; hence \(|w_i(x)|\) lies between positive constants times \(|x-a_0|\) near the root. If \(1<p'<2\) and the two arguments have the same sign, the derivative bound on the interval between them is \(O(|x-a_0|^{p'-2})\); if opposite signs, the secant denominator is \(|w_1|+|w_2|\) and the numerator at most \(O(|x-a_0|^{p'-1})\), yielding the same bound. The exponent is greater than \(-1\). The functions have only finitely many roots. The sum of absolute values of the \(2n\) lower jets then satisfies the usual integral Gronwall inequality between any two points of a compact interior interval, in either direction. Zero jets at an interior accumulation point force all jets identically zero there, and hence on \((0,1)\).

If the accumulation is at \(0\), both fluxes are bounded away from zero there, so \(A\) is bounded. Both positive functions satisfy \(u_i(t)\asymp t^n\), \(u_i'(t)\asymp t^{n-1}\) for small positive \(t\), by their nonzero positive endpoint \(n\)-th derivative and their lower clamped traces. For the convex interpolation \(g_\theta(t)=(1-\theta)u_1(t)+\theta u_2(t)\), uniformly in \(0\le\theta\le1\),
\[
g_\theta(t)\le Ct^n,\qquad g_\theta'(t)\ge c t^{n-1}>0.
\]
At points \(u_1\ne u_2\), the secant \(B=\int_0^1f'(g_\theta(t))\,d\theta\) by local absolute continuity on positive arguments; when equal we already set \(B=0\). With the nonnegative a.e. derivative of \(f\), changing variables in a strictly increasing scalar function gives
\[
\int_0^x t^n B(t)\,dt
\le (x/c)\int_0^1\int_0^x f'(g_\theta(t))g_\theta'(t)\,dt\,d\theta
\le (x/c)(f(Cx^n)-f(0)).
\tag{6}
\]
This follows first on positive truncated intervals and then by monotone convergence and continuity of \(f\) at zero; define \(f'\) as zero at nondifferentiability points, a null set whose preimage under each strictly increasing \(g_\theta\) has measure zero locally away from zero. The same bound includes the points at which \(B=0\).

All lower jets of \(U,W\) vanish at zero. For \(M_x=\sup_{0\le t\le x}|W(t)|\), repeated integration gives \(|U(t)|\le C_1t^nM_x\). Using the second identity and integrating \(n\) times with zero initial jets gives
\[
 M_x\le C_2 x^{n-1}M_x\int_0^x t^n B(t)\,dt.
\]
The factor on the right tends to zero by (6); hence \(M_x=0\) for small \(x\). This supplies an interior zero-jet point, handled above. Reflection gives exactly the same endpoint argument at \(1\). Thus any infinite alternations also force \(U=W=0\). Together with the finite case this proves fixed-Hamiltonian uniqueness.

The reflection \(u_2(x)=u_1(1-x)\) preserves (1) with reflected flux \(w_2(x)=(-1)^n w_1(1-x)\), and (3) gives its same Hamiltonian. Therefore every positive solution is even. For \(n\ge2\), apply the clamped sign-count fact \(n-1\) times to \(u'\); the bound \(S(w)=n\) implies \(S(u')\le1\). For \(n=1\) this is immediate. The reflected signs and boundary asymptotics imply \(u'\ge0\) on the first half, \(u'\le0\) on the second. No constant nonempty interior interval is possible, since that would give an interval of zeros of \(w\), contrary to \(f(u)>0\). Hence the increase and decrease are strict in values. This completes Theorem B.

For any two positive normalized extremals, \(\lambda=M^{-q}\) is the same, and formula (4) gives the same Hamiltonian \(n-1/p+1/q\). Theorem B proves equality. §2 and homogeneity finish the interior portion of Theorem A.

## 5. The endpoint \(p=\infty\): one envelope for every finite \(q\)

For each finite \(p>1\), take the forced solution for constant \(F=1\) as in §1. It is positive, and its flux \(w_p\) is a polynomial with \(n\)-th derivative \((-1)^n\), exactly \(n\) simple roots in \((0,1)\) by §3. Hence
\[
w_p(x)=\frac{(-1)^n}{n!}\prod_{i=1}^n(x-r_{p,i}),\qquad
u_p^{(n)}=\operatorname{sgn}(w_p)|w_p|^{1/(p-1)} .
\]
Choose a subsequence \(p\to\infty\) for which all ordered roots converge in \([0,1]\). Their limit polynomial \(w_*\) has the same nonzero leading coefficient, and outside its finite root set the last displayed derivative converges to \(\operatorname{sgn}(w_*)\). It is uniformly bounded for \(p\ge2\), so convergence holds in \(L^1\). Repeated integration from zero gives a clamped limit \(v_n\) with \(v_n^{(n)}=\operatorname{sgn}(w_*)\), of norm one. The clamped sign count forces at least \(n\) strict sign changes, so the limit roots are again distinct and interior. Its derivative alternates signs on \(n+1\) intervals, beginning positive.

For any clamped \(u\) with \(|u^{(n)}|\le1\) a.e., \(D=v_n-u\) has \(n\)-th derivative weakly positive on the first such interval, weakly negative on the second, and so forth through the \(n+1\) intervals. If \(D\) had any negative value, the oriented clamped sign fact would supply \(n+1\) alternating derivative sign samples beginning negative. The first such sample would have to belong to an interval numbered at least two; all later alternating samples must belong to strictly later intervals. There are insufficient intervals. Therefore \(D\ge0\); apply this also to \(-u\) to obtain the desired \(|u|\le v_n\) pointwise. This includes the weak derivative at the last step by using essential samples.

Taking \(u\) to be the reflection of \(v_n\) gives, by reflecting the resulting inequality, equality; hence \(v_n\) is symmetric. The same sign-count arguments as §1 give its strict positivity in the interior (an interval of zero function would contradict \(|v_n^{(n)}|=1\) a.e.) and §4 gives strict monotonicity on the two halves. Pointwise domination immediately gives maximality for every finite \(q\), and equality of \(L^q\) norms forces \(|u|=v_n\) throughout by continuity. Since \(v_n>0\) inside, \(u=\pm v_n\). Thus the endpoint result does not rely on uniqueness of a limiting subsequence. The uniform-norm slice itself was already obtained by Garmanova; this common pointwise envelope supplies every finite target exponent.

## 6. The relaxed endpoint \(p=1\)

For \(n\ge2\) the standard measure interpretation is used in the survey. For clarity, its sharp supremum is the ordinary \(W_0^{n,1}\) supremum: if a relaxed \(u\) is extended by zero, contract its support slightly into \((0,1)\) by affine change of variable and then approximate by smooth compactly supported functions by the usual density theorem for the distributional derivative measure. The derivative total variation does not increase in the interior approximation, and the preliminary affine factor tends to one. Equivalently, average translates against a nonnegative smooth unit-integral density supported inside the remaining endpoint margin; the derivative norm is bounded by the original measure variation and the functions converge in \(L^q\). This is solely the standard analytic density statement, no computational procedure. The ordinary \(W_0^{n,1}\) supremum also equals its smooth compactly supported test-function supremum.

Let \(p_j\downarrow1\) and take the positive normalized symmetric extremals of §4. On the unit interval \(\|u_j^{(n)}\|_1\le1\). The constants \(C_{n,p_j,q}\) tend to \(C_{n,1,q}\): the upper bound follows from this norm inequality, and the lower bound follows by testing every fixed smooth compactly supported function and taking the supremum after the limit. In particular the ordinary \(p=1\) supremum equals the one restricted to even functions. Repeated integration gives equicontinuity (the \((n-1)\)-st derivative is bounded, so the functions are uniformly Lipschitz for \(n\ge2\)). Extend by zero. A subsequence converges uniformly to an even \(u_*\), with distributional \(n\)-th derivative a signed measure supported in \([0,1]\) of variation at most one by weak compactness/lower semicontinuity of the measures. Its \(L^q\) norm is the limiting positive sharp constant. It therefore is a relaxed extremal with variation one, by the density equality and scaling. This proves symmetric attainment, not uniqueness in the relaxed endpoint. The case \(n=1\) is classical; no new endpoint assertion is needed there.

## 7. Exact controls

The standard-library replay checks the oriented derivative sign-count combinatorics on finite integer value lists, the physical coefficient identities of (2)–(4) for explicit clamped scalar polynomials with constant forcing, the local Hamiltonian cancellation for non-Hilbert constitutive powers on arbitrary exact rational polynomial jets, and the pointwise envelope on literal bounded piecewise-constant derivative examples for orders one and two. These finite controls test specific proof identities and guards, not the general analytic proof or its novelty. There is no numerical ODE solver, Gram computation, matrix operation, or hardware claim.

Run python3 -B verify.py > fresh.json and compare fresh.json byte-for-byte with evidence.json; check SHA256SUMS.
