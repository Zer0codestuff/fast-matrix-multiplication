# Sharp universal fourth-order Hoeffding-range tail asymptotics

Pure scalar probability inequalities. January 1, 2027 independent research review.

Let \(X_i\) be independent centered real random variables, each supported in a deterministic interval of length at most \(2a_i\), with \(a_i>0\) and \(\sum_i a_i^2=1\). These are the normalized assumptions of the classical Hoeffding bound; no symmetry, identical law, or relation between the interval midpoint and the mean is assumed. The dimension is finite but unrestricted. Write \(\varphi,\overline\Phi\) for the standard normal density and upper tail.

## 1. Main theorem

**Theorem.** For either strict or inclusive upper tails, the supremum over this entire class is
\[
 \boxed{
 \sup\frac{\Pr(\sum_i X_i\triangleright x)}{\overline\Phi(x)}
 =1+\frac9{x^2}+\frac{81}{2x^4}+o(x^{-4}),\qquad x\to\infty .
 }\tag{1}
\]
If one restricts the whole class to **centered support intervals** \(|X_i|\le a_i\), even without assuming symmetry of the laws, the corresponding sharp expansion is
\[
 \boxed{
 \sup\frac{\Pr(\sum_i X_i\triangleright x)}{\overline\Phi(x)}
 =1+\frac3{x^2}+\frac{21}{2x^4}+o(x^{-4}) .
 }\tag{2}
\]
Thus for the general Hoeffding range budget the exact logarithmic fourth-order coefficient is zero, whereas for the centered-interval budget it is \(6\). The error terms are uniform in dimension and all admissible laws. Equal-range two-point variables attain each expansion for every sufficiently large real threshold, with strict tails. No exceptional sequence of thresholds or numerical optimization is assumed.

We prove necessary microscopic rigidity as well. Choose containing intervals of the specified lengths and write \(X_i=a_i(Z_i-b_i)\), \(-1\le Z_i\le1\), \(b_i=\mathbb E Z_i\), \(e_i=1-\mathbb E Z_i^2\). For the centered-interval case choose \(b_i=0\). Set \(k=3\) for (1), \(k=1\) for (2), and
\[
 b^\circ(t)=
 \begin{cases}
  1/t-\coth t,&k=3,\\
  0,&k=1.
 \end{cases}
\]
A sequence achieving the leading correction \(1+(3k+o(1))/x^2\), or better, must satisfy
\[
 \sum_i a_i^2(x^3a_i-6k)^2=o(1),\qquad
 \sum_i a_i^2\{e_i+(b_i-b^\circ(xa_i))^2\}=o(x^{-4}).
 \tag{3}
\]
If it attains the full fourth-order expansion (or is within \(o(x^{-4})\) of the supremum), these improve to \(o(x^{-2})\) and \(o(x^{-6})\), respectively. In particular asymptotic optimality selects microscopic near-endpoint Bernoulli laws and, for general ranges, a specific small negative base bias. These are aggregate weighted statements, not claims of pointwise equality of all coefficients or a complete characterization of finite-threshold maximizers.

### Primary comparisons and limitations

- Hoeffding, *Probability inequalities for sums of bounded random variables*, JASA 58 (1963), [DOI](https://doi.org/10.1080/01621459.1963.10500830), Theorem 2 gives the exponential upper bound \(e^{-x^2/2}\) in our normalization. This misses the asymptotically correct \(1/(\sqrt{2\pi}x)\) prefactor. The present theorem determines the full unrestricted supremum asymptotically including the next two sharp relative coefficients. This is not a finite-threshold optimal-bound formula.
- Bentkus, *On Hoeffding's inequalities*, Ann. Probab. 32 (2004), [arXiv:math/0410159](https://arxiv.org/abs/math/0410159), improves bounded-summand comparisons by constant-factor (possibly interpolated) binomial-tail bounds. Fan–Grama–Liu, *Sharp large deviation results for sums of independent random variables*, [arXiv:1206.2592](https://arxiv.org/abs/1206.2592), Theorem 2.5 gives sharp expansions under Bernstein moment conditions with an explicit scale-dependent error, and Section 3 compares with Pinelis's normal/Poisson refinement of Bennett–Hoeffding. The latter is not the unrestricted range-budget supremum here.
- Pinelis, *An asymptotically Gaussian bound on the Rademacher tails*, Electron. J. Probab. 17 (2012), [DOI](https://doi.org/10.1214/EJP.v17-2026), [arXiv:1007.2137v3](https://arxiv.org/pdf/1007.2137), Theorem 1.1 proves the leading Gaussian equivalent in the normalized Rademacher case with relative \(1+O(x^{-1})\); Corollary 1.3 gives a factor-two comparison for bounded i.i.d. variables. Exponential tilting itself is classical and explicitly credited.
- The strict Rademacher extremal-tail function is asked for in Keller–Klein, Adv. Math. 407 (2022), Problem 9.1, [published article](https://www.sciencedirect.com/science/article/pii/S0001870822003759), and Hollom–Portier, Random Structures & Algorithms (2025), Section 6, Problem 1, [DOI](https://doi.org/10.1002/rsa.70024). Nichols December 20, 2026 [Hexagon 2612.05340v1](https://hexagonmath.org/pdf/2612.05340v1), Theorem 1 and corollary, claims exact finite strict-tail plateaus in a bounded threshold interval, not this unrestricted large-threshold result. Pinelis's counterexample to the all-threshold equal-coefficient claim [arXiv:1204.1761](https://arxiv.org/abs/1204.1761) is not contradicted by our asymptotic witnesses.
- The unshifted truncated-exponential entire-majorant theorem of Graham–Vaaler, in Carneiro–Littmann [arXiv:1309.1527v1](https://arxiv.org/pdf/1309.1527), Theorem 2(ii), equation (2.7), is used directly. No novelty is claimed for that analytic theorem.

Independent prior-art searches before and after the proof on January 1, 2027 included arXiv/GitHub/2025–26 preprints, December 2026 Hexagon, unrestricted bounded-range Hoeffding/Gaussian prefactor and Rademacher tail asymptotics, and the classical bounded-summand large-deviation comparisons. No equal sharp unrestricted range-budget fourth-order theorem was located. Bounded searches do not establish absolute priority. This source is pure mathematics about scalar independent laws, not an actual sampler, numerical approximation method, frequency implementation, statistics pipeline, or GPU/LLM experiment. In particular no practical measured claim is made.

This proof generalizes the separately preserved earlier Rademacher-only source (README SHA256 5c105815105d599a08fb6cff1358140ea76a911aef57c776370953e308ff628a), which used the same analytic majorant but did not cover arbitrary interior/non-symmetric support laws or free interval midpoints. The present source is self-contained through proof of both claimed classes.

## 2. Two moment-generating envelopes and uniform localization

Let \(t_i=xa_i>0\) and \(\ell_i(t)=\log\mathbb E e^{tZ_i}-b_i t\). For every \(t\ge0\), the chord inequality gives
\[
 \mathbb E e^{tZ_i}\le \cosh t+b_i\sinh t.
\]
Write \(\ell_b^{\rm end}(t)=\log(\cosh t+b\sinh t)-bt\) for the actual endpoint law with mean \(b\). In the centered case its upper envelope is \(H_1(t)=\log\cosh t\). In the general range case, a one-variable derivative calculation gives the exact maximum
\[
 H_3(t)=\log(\sinh t/t)+t\coth t-1.
 \tag{4}
\]
Indeed the derivative in \(b\) is \(\sinh t/(\cosh t+b\sinh t)-t\), and the unique zero \(b^\circ(t)=1/t-\coth t\) belongs to \((-1,0)\) for \(t>0\). Strict concavity in \(b\) proves this is the maximum. The lower endpoint follows from \(\coth t-1=2/(e^{2t}-1)<1/t\), and the upper from \(t\cosh t>\sinh t\).

Define \(d_k(t)=t^2/2-H_k(t)\). In both classes \(d_k(t)>0\) on \(t>0\). Indeed the centered endpoint cumulant function has value and derivative zero at zero and second derivative equal to the tilted endpoint variance, at most 1; equality in the integrated bound at positive \(t\) would require variance identically 1 on an interval, impossible for an endpoint law. The supremum envelope in (4) is attained at a genuine law, so also has strict deficit. Direct expansions and large-\(t\) growth give
\[
 d_k(t)=\frac{t^4}{12k}+O(t^6),\qquad
 b^\circ(t)=-t/3+O(t^3)\quad (k=3),\qquad
 d_k(t)\sim t^2/2\ \ (t\to\infty).
 \tag{5}
\]
For \(k=3\) the expansion of \(\log(\sinh t/t)\) is \(t^2/6-t^4/180+O(t^6)\), and \(t\coth t-1=t^2/3-t^4/45+O(t^6)\).

The nonnegative interior and bias defects are
\[
 g_i^{\rm int}= \ell^{\rm end}_{b_i}(t_i)-\ell_i(t_i),\quad
 g_i^{\rm bias}=H_k(t_i)-\ell^{\rm end}_{b_i}(t_i),\quad
 G=\sum_i(g_i^{\rm int}+g_i^{\rm bias}),\quad
 D=\sum_i d_k(t_i)+G.
\]
For the centered case \(g_i^{\rm bias}=0\). For \(0<t\le1\), there is an absolute \(c>0\) such that
\[
 g_i^{\rm int}\ge c t_i^2 e_i,\qquad
 g_i^{\rm bias}\ge c t_i^2(b_i-b^\circ(t_i))^2.
 \tag{6}
\]
For the first inequality the difference between the chord and \(e^{tz}\) is at least \(\tfrac12 t^2e^{-t}(1-z^2)\): subtract that expression by comparing the second derivative of \(e^{tz}\) with \(t^2e^{-t}\), or apply convexity to the function after subtracting its quadratic. Averaging the chord gap and using \(\log M_b-\log M\ge(M_b-M)/M_b\) proves the claim. The second follows from the second derivative in \(b\), \(-\sinh^2 t/(\cosh t+b\sinh t)^2\le-c t^2\) uniformly on the box, integrating from the interior maximizer. In the centered case both sides of that second inequality are zero.

Let \(\mathbb P_x\) be the exponential tilt of the sum \(S=\sum X_i\) by density \(e^{xS}/\mathbb E e^{xS}\). Under it the laws remain independent. Let \(Y=S-x\), and let \(m,v\) be its mean and variance under the tilt. Then
\[
 m=\sum_i a_i\ell_i'(t_i)-x,\quad
 v=\sum_i a_i^2\ell_i''(t_i),\qquad
 \Pr(S\triangleright x)=e^{-x^2/2-D}I,\quad
 I=\mathbb E_x e^{-xY}{\bf1}_{Y\triangleright0}.
 \tag{7}
\]
Throughout the tilt, \(\ell_i''(t)=\operatorname{Var}_t Z_i\le1\); since \(\ell_i'(0)=0\), \(m\le0,v\le1\).

We claim
\[
 1-v=O(D/x^2),\qquad -m=O(D/x),\qquad
 R:=\sum_i\mathbb E_x|X_i-\mathbb E_x X_i|^3
 \le C(D+\sqrt D)/x^2.
 \tag{8}
\]
For \(t_i\le1\), the tilted expectation of \(1-Z_i^2\) is at most \(e^2 e_i\), and the tilted mean differs from \(b_i\) by at most \(t_i\), by the variance bound. Thus
\[
 1-\operatorname{Var}_{t_i} Z_i
 =\mathbb E_{t_i}(1-Z_i^2)+(\mathbb E_{t_i}Z_i)^2
 \le C(e_i+(b_i-b^\circ(t_i))^2+t_i^2).
\]
The same bound holds at all intermediate tilt parameters \(0\le s\le t_i\), using \(|b^\circ(t_i)|=O(t_i)\). Multiply by \(t_i^2\), use (5)–(6), and sum. For \(t_i>1\) use the trivial variance deficiency at most one and \(t_i^2=O(d_k(t_i))\). This proves the variance assertion and, by integrating the intermediate variance deficiency against \(a_i\,ds\), the mean assertion. For \(R\), the centered tilted summands have absolute value at most \(2a_i\). Also
\(\sum_i t_i^4=O(D+D^2)\): use (5) for small \(t_i\), and for large \(t_i\), \(\max t_i^2\le CD\) and \(\sum_{t_i>1}t_i^2\le CD\). Cauchy–Schwarz with \(\sum t_i^2=x^2\) bounds \(\sum a_i^3\le C\sqrt{D+D^2}/x^2\). This proves (8).

Put
\[
 I_0=e^{x^2/2}\overline\Phi(x)
 =\int_0^\infty e^{-xy}\varphi(y)\,dy
 =\frac{\varphi(0)}x(1-x^{-2}+3x^{-4}+O(x^{-6})).
 \tag{9}
\]
The last formula follows from \(s=xy\) and Taylor expansion of \(e^{-s^2/(2x^2)}\) with alternating bounded remainder.

If \(D\ge2\log x\), the tail ratio in (7) is \(O(x^{-1})\) because \(I\le1\). Otherwise \(v\) is bounded away from zero by (8). Apply ordinary Berry–Esseen to the independent tilted variables and compare their weighted positive-tail integral with \(I_{m,v}=\mathbb E[e^{-xN}{\bf1}_{N>0}]\) for \(N\sim N(m,v)\). The test has variation two, so the error is at most \(C R\), for both endpoint conventions (using the left limit at zero for inclusive). On \(y\ge0\), the Gaussian density of \(N(m,v)\) is at most \(v^{-1/2}\varphi(y)\) since \(m\le0,v\le1\). Therefore the tail ratio is at most
\[
 e^{-D}\bigl(1+O(D/x^2)+O((D+\sqrt D)/x)\bigr).
\]
Any array whose ratio is at least one must have \(D=O(x^{-2})\) by taking logs, absorbing the \(D/x\) term, and dividing by \(\sqrt D\). Hence for the rest of the upper proof we have uniformly
\[
\begin{gathered}
 \max t_i=O(x^{-1/2}),\quad M_4:=\sum a_i^4=O(x^{-6}),\quad
 L:=\sum a_i^3\le\sqrt{M_4}=O(x^{-3}),\\
 m=O(x^{-3}),\quad 1-v=O(x^{-4}),\quad
 E=\sum a_i^2 e_i=O(x^{-4}),\quad
 U=\sum a_i^2(b_i-b^\circ(t_i))^2=O(x^{-4}).
\end{gathered}
\tag{10}
\]
Indeed (5) bounds \(\max t_i\) and \(M_4\), (6) bounds \(E\) and \(U\), and (8) bounds \(m,v\). In particular \(\sum a_i^2 b_i^2=O(x^{-4})\).

## 3. Sharp effective-frequency control for ordinary bounded laws

The next step works for arbitrary laws on the containing interval, not only endpoint Bernoulli laws.

Let \(\chi(u)=\mathbb E_x e^{iuY}\) and \(g(u)=e^{imu-vu^2/2}\). For a real random variable \(Z\) supported on \([-1,1]\), writing \(\mu=\mathbb E Z,\,e=1-\mathbb E Z^2\), the signed third centered moment is \(-2\mu(1-\mu^2)+O(e)\), uniformly: use \(|\mathbb E Z^3-\mu|\le e\) in the exact centered-moment formula. For the tilted \(Z_i\) bound its \(|\mu|\le |b_i|+t_i\) and its interior defect by \(C e_i\). Consequently
\[
 \sum_i|\mathbb E_x(X_i-\mathbb E_x X_i)^3|
 \le C\left(xM_4+\max a_i\,E+\sqrt{M_4 U}\right)
 =O(x^{-5}),\qquad
 \sum_i\mathbb E_x|X_i-\mathbb E_x X_i|^4=O(M_4).
 \tag{11}
\]
Here \(|b^\circ(t_i)|=O(t_i)\), and Cauchy–Schwarz controls
\(\sum a_i^3|b_i-b^\circ(t_i)|\le\sqrt{M_4 U}\).
On \(|u|\le x^{1/2}\), all \(|u|a_i=O(x^{-1})\). Taylor expanding each centered characteristic function and its logarithm gives
\[
 \chi(u)=g(u)\exp\left((iu)^3\sum_i\mathbb E_x(X_i-\mathbb E_xX_i)^3/6
                        +O(M_4u^4)\right).
\]
The logarithm's quadratic error is bounded by the same fourth-order term, since \(|X_i-\mathbb E_xX_i|\le 2a_i\). Integration with the Gaussian factor yields
\[
 \int_{-x^{1/2}}^{x^{1/2}}|\chi(u)-g(u)|\,du=O(x^{-5}).
 \tag{12}
\]

For larger frequencies use a literal difference identity on the scalar product probability laws. If \(W_i=X_i-X_i'\) where \(X_i,X_i'\) have the same tilted marginal and are independent in this mathematical product law, then
\[
 |\chi(u)|\le\exp\left(-\sum_i\mathbb E\sin^2(uW_i/2)\right).
\]
This follows from \(|\mathbb E e^{iuX_i}|^2=1-2\mathbb E\sin^2(uW_i/2)\) and \(1-z\le e^{-z}\). It is only an identity of scalar laws; no sampling or coupling procedure is undertaken.

For \(s\ge0\), \(|\sin s|\ge(2/\pi)s(1-s/\pi)_+\) by the concavity chord bound on \([0,\pi]\), and a zero right side thereafter. The total difference second moment is \(2v\). Also \(|W_i|\le2a_i\), hence
\(\sum_i\mathbb E|W_i|^3\le4\sum_i a_i\operatorname{Var}_{t_i}X_i\le4L\).
Jensen's inequality for \((1-z)_+^2\) under the normalized positive weights with masses \(W_i^2/(2v)\) now gives
\[
 \sum_i\mathbb E\sin^2(uW_i/2)
 \ge \frac{2v u^2}{\pi^2}
       \left(1-\frac{|u|\sum_i\mathbb E|W_i|^3}{4\pi v}\right)_+^2
 \ge \frac{2v u^2}{\pi^2}(1-|u|L/(\pi v))_+^2.
 \tag{13}
\]
This uses actual interval lengths, and the final bound is uniform even with highly unequal supports or arbitrarily many tiny summands.

Choose \(\eta=x^{-5/2}\), \(T=(1-\eta)\pi v/L\). On the interval \(x^{1/2}\le |u|\le\pi v/(2L)\), (13) yields \(|\chi(u)|\le e^{-c u^2}\); on \(\pi v/(2L)\le |u|\le T\), it yields \(e^{-c\eta^2u^2}\). Integrating the latter after the change \(w=\eta u\), with lower endpoint \(\eta\pi v/(2L)\ge c'x^{1/2}\), gives an exponentially small bound up to the polynomial factor \(\eta^{-1}\). The Gaussian characteristic function itself has negligible tail outside the low interval. Thus
\[
 \int_{-T}^T|\chi(u)-g(u)|\,du=O(x^{-5}).
 \tag{14}
\]

By the unshifted truncated-exponential majorant, Carneiro–Littmann Theorem 2(ii), set its parameters \(\lambda=x,c=0,\delta=T/(2\pi)\). There is an integrable real entire majorant \(A\) of exponential type at most \(T\) for \(f(y)=e^{-xy}{\bf1}_{y>0}\), with
\[
 \int (A-f)= h/(1-e^{-xh})-1/x,\qquad h=2\pi/T.
 \tag{15}
\]
Its continuity forces \(A(0)\ge1\), so the inclusive test is also majorized. It is nonnegative, and \(\|A\|_1=h/(1-e^{-xh})=O(1/x)\). By Paley–Wiener its angular-frequency transform is supported on \([-T,T]\), bounded by \(\|A\|_1\) and hence integrable. Fourier inversion and (14) imply
\[
 |\mathbb E_x A(Y)-\mathbb E A(N(m,v))|=O(x^{-6}).
\]
Comparing the positive surplus to the Gaussian's maximum density produces
\[
 I\le I_{m,v}+
 \frac{\varphi(0)}{\sqrt v}\left(\frac h{1-e^{-xh}}-\frac1x\right)+O(x^{-6})
 = I_{m,v}+\varphi(0)\left(L+\frac{xL^2}{3}\right)+o(x^{-5}).
 \tag{16}
\]
Indeed \(h=2L/[v(1-\eta)]\), and \(h/(1-e^{-xh})-1/x=h/2+xh^2/12+O(x^3h^4)\). The perturbations \(v-1=O(x^{-4})\) and \(\eta=x^{-5/2}\) are negligible at the stated order. This extracts both lattice-correction terms without postulating a common lattice.

## 4. Universal upper expansion and extremizer rigidity

On \(y\ge0\), the density ratio of \(N(m,v)\) to the standard normal is
\[
 v^{-1/2}\exp(-m^2/(2v)+my/v-(1-v)y^2/(2v)).
\]
Under the unit Gaussian exponentially weighted half-line density normalized by \(I_0\), the \(j\)-th moment of \(y\) is \(O_j(x^{-j})\), with first moment \(1/x+O(x^{-3})\). The exponent is nonpositive, so expansion with global remainder \(0\le e^{-s}-1+s\le s^2/2\), \(s\ge0\), gives uniformly in (10)
\[
 \frac{I_{m,v}}{I_0}=1+\frac{1-v}{2}+\frac m x+O(x^{-6}).
 \tag{17}
\]

Evaluate this correction *without* assuming individual biases small. Write \(V_i=\operatorname{Var} Z_i=1-e_i-b_i^2\) and \(\kappa_{3,i},\kappa_{4,i}\) for its centered cumulants of orders three and four. All fixed derivatives through order five of \(\ell_i(t)\) on \([-1,1]\) are bounded by absolute constants, by bounded support and the positive lower bound for \(\mathbb E e^{tZ_i}\). Hence
\[
 \ell'_i(t)=V_i t+\kappa_{3,i}t^2/2+\kappa_{4,i}t^3/6+O(t^4),\quad
 \ell''_i(t)=V_i+\kappa_{3,i}t+\kappa_{4,i}t^2/2+O(t^3).
\]
The signed third cumulant cancels exactly in the combination relevant to (17):
\[
 \frac{1-v}{2}+\frac m x
 =\sum_i a_i^2\left(-\frac{e_i+b_i^2}{2}
                         -\frac{\kappa_{4,i} t_i^2}{12}+O(t_i^3)\right).
\]
For any supported \(Z_i\), \(\kappa_{4,i}=-2+O(e_i+b_i^2)\). To check this, use \(\mathbb E Z_i^4=1+O(e_i)\), \(\mathbb E Z_i^3=b_i+O(e_i)\), expand the fourth centered moment and subtract \(3V_i^2\). The summed errors satisfy \(\sum a_i^2 t_i^3\le(\max t_i)x^2M_4=o(x^{-4})\) and \(\sum a_i^2 t_i^2(e_i+b_i^2)\le (\max t_i)^2 O(x^{-4})=o(x^{-4})\). It follows that
\[
 \frac{I_{m,v}}{I_0}
 =1+\frac{x^2M_4}{6}-\frac12\sum_i a_i^2(e_i+b_i^2)+o(x^{-4}).
 \tag{18}
\]
This evaluation also permits rare large-bias summands with very small weights.

Divide (16) by (9), use (7), (18), and expand the logarithm about 1. We get
\[
 \log\frac{\Pr(S\triangleright x)}{\overline\Phi(x)}
 \le -\sum_i d_k(t_i)-G+xL+J+o(x^{-4}),
 \quad
 J=\frac{x^2M_4}{6}-\frac12\sum_i a_i^2(e_i+b_i^2)
      +\frac Lx-\frac{x^2L^2}{6}.
 \tag{19}
\]
Here \(J=O(x^{-4})\) uniformly.

The principal optimization has an exact scalar decomposition:
\[
 -\sum_i d_k(t_i)+xL
 =\sum_i a_i^2(t_i-x^2d_k(t_i)/t_i^2).
\]
For \(t=O(x^{-1/2})\), (5) gives \(d_k(t)\ge t^4/(24k)\). If \(t>36k/x^2\), use that lower bound and put \(z=x^2t/k\), where \(z-z^2/24\le 3-(z-6)^2/48\) for \(z\ge36\) by elementary quadratic algebra. Otherwise use \(d_k(t)=t^4/(12k)+O(t^6)\) and complete the square. In both regimes
\[
 t-x^2d_k(t)/t^2
 \le 3k/x^2-\frac{x^2}{48k}(t-6k/x^2)^2+O(x^{-6}).
\]
Summing yields
\[
 -\sum_i d_k(t_i)+xL
 \le \frac{3k}{x^2}
  -\frac1{48k x^2}\sum_i a_i^2(x^3a_i-6k)^2+O(x^{-6}).
 \tag{20}
\]
Every sequence reaching the leading correction \(3k/x^2\), or exceeding it, now has \(x^2G\to0\) and the first assertion in (3) by (19)–(20), and the other assertion there by (6). In particular
\[
 x^3L\to6k,\qquad x^6M_4\to36k^2 .
\]
For \(k=1\), \(b_i=0\) and \(E=o(x^{-4})\), so \(x^4J\to6\). For \(k=3\), \(\sum a_i^2(b_i-b^\circ(t_i))^2=o(x^{-4})\); use weighted Cauchy–Schwarz and \(b^\circ(t_i)=-t_i/3+O(t_i^3)\) to conclude
\(x^4\sum_i a_i^2 b_i^2\to 324/9=36\). Also \(x^4E\to0\). Thus
\[
 \lim x^4J=324/6-36/2+18-324/6=0\quad(k=3).
\]
Consequently the uniform log upper bound is \(3k/x^2+c_k/x^4+o(x^{-4})\), with \(c_1=6,c_3=0\). To see uniformity, any sequence violating this bound by a fixed positive multiple of \(x^{-4}\) would itself reach the leading correction, contradicting (19)–(20) and the displayed evaluations of \(J\). Arrays with ratio below one are irrelevant. Exponentiating gives exactly the upper bounds in (1)–(2).

For a sequence attaining the full expansion, (19)–(20) and \(x^4 J\to c_k\) force \(G=o(x^{-4})\) and the shape deficit in (20) to be \(o(x^{-2})\) before multiplication by \(x^{-2}\). Equation (6) then gives the strengthened second assertion of (3).

## 5. Sharp lower witnesses in both classes

For both classes take equal \(a=1/\sqrt n\), \(n=x^6/(36k^2)+O(x^4)\), and independent endpoint signs \(Z_i\in\{-1,1\}\) with common base mean \(b\). We need strict positive first lattice surplus \(\Delta=o(x^{-5})\), not merely \(O(a)\).

**Free midpoint (\(k=3\)).** Choose \(n\) an even integer nearest \(x^6/324\), \(t=xa\), and \(b_*=b^\circ(t)\). For sufficiently large \(x\), choose the even integer \(s\) nearest \(x\sqrt n+n b_*\). Set
\[
 b=(s-x\sqrt n-x^{-4})/n .
\]
Then \(|b-b_*|=O(n^{-1})\), \(|b|<1\), and \(s\) lies strictly between \(-n\) and \(n\). The exact first lattice value of \(\sum Z_i\) above the required threshold \(x\sqrt n+nb\) is \(s\), with normalized surplus \(\Delta=a x^{-4}=O(x^{-7})>0\). The actual \(X_i=a(Z_i-b)\) have centered mean and support interval width \(2a\). By the uniform small-\(t\) second derivative in \(b\), the total bias loss \(G=O(n t^2(b-b_*)^2)=O(x^{-10})\), and there is no interior loss.

**Centered midpoint (\(k=1\)).** Set \(n_*=x^6/36,j_*=x^4/12\). Choose integer \(\ell\) nearest \(4j_*/x^2\), integer \(j_0\) nearest \(\ell x^2/4\), and \(e_0=4j_0/x^2-\ell\), so \(|j_0-j_*|\le x^2/8+1/2,\ |e_0|\le2/x^2\). For integer \(0\le r\le\lceil x\rceil\) put \(z(r)=2j_0^2/x^2+e_0 r+2r^2/x^2\). The increments are nonnegative and at most \(5/x\) for \(x\ge4\), and total increase exceeds one. Set \(q=\lfloor z(0)\rfloor+1\), choose the first \(r\) with \(z(r)>q\), and put \(j=j_0+r,\ s=2j,\ n=2(q+\ell r)\). Then
\[
 0<s^2/x^2-n=2(z(r)-q)\le10/x,\qquad n=x^6/36+O(x^4).
\]
In particular \(s<n\) for large \(x\), \(s-x\sqrt n=O(x^{-3})<2\), and the first strict positive surplus for the equal unbiased sign law is \(\Delta=s/\sqrt n-x=O(x^{-6})>0\). Set \(b=0\). This covers all real thresholds, including exact lattice ties, by using a strict crossing.

In both constructions \(u=x^3a=6k+O(x^{-2})\). Thus
\[
 -\sum_i d_k(t)-G+xa
 = x^{-2}(u-u^2/(12k))+O(x^{-6})
 = 3k/x^2+O(x^{-6}).
 \tag{21}
\]
The laws satisfy the appropriate leading rigidity conditions, in particular \(E=0\), \(U=o(x^{-4})\), so \(x^4J\to c_k\).

It remains to show that the actual tilted discrete probability attains the two lattice-correction terms of (16), with equality to the needed order. Under the tilt the number of plus signs \(K\) is binomial \(\operatorname{Bin}(n,p)\) with \(p=1/2+O(x^{-2})\): explicitly the tilted sign mean is \((b+\tanh t)/(1+b\tanh t)\). The scalar variable \(Y=a(2K-n-nb)-x\) has mean \(m\), variance \(v=4p(1-p)\), and positive lattice points \(y=\Delta+2aj\). For \(0<y\le 12\log x/x\) with corresponding \(K=l\), let \(q=l/n\), so \(q-p=a(y-m)/2=O(x^{-4}\log x)\). Both \(p,q\in[1/3,2/3]\). Uniform Stirling gives
\[
 \Pr_x(K=l)=\frac{\exp[-n H(q|p)]}{\sqrt{2\pi n q(1-q)}}(1+O(n^{-1})),
 \quad H(q|p)=q\log(q/p)+(1-q)\log((1-q)/(1-p)).
\]
Taylor expansion in \(q-p\) gives \(nH(q|p)=(y-m)^2/(2v)+O(x^{-6}\log^3 x)\). The prefactor differs relatively from \(1/\sqrt{2\pi n p(1-p)}\) by \(O(x^{-6}\log x)\), using
\(q(1-q)-p(1-p)=(1-2p)(q-p)-(q-p)^2\).
Consequently
\(\Pr_x(Y=y)=2a\,\varphi_{m,v}(y)(1+O(x^{-6}\log^3 x))\) uniformly on these points.
The actual weighted probability from larger points is at most \(x^{-12}\); extending the equally spaced Gaussian density sum to infinity past that threshold costs \(O(x^{-12}/x)\). The density sum weighted by the step size is \(O(1/x)\). We obtain
\[
 I=h_0\sum_{j\ge0}f_0(\Delta+jh_0)+o(x^{-5}),\qquad
 h_0=2a,\ f_0(y)=e^{-xy}\varphi_{m,v}(y).
\]
Because \(|f_0'(y)|\le C(x+y+1)e^{-xy}\) on \(y\ge0\), replacing \(\Delta\) by zero costs \(O(\Delta)=o(x^{-5})\), by summing the derivative bound on this grid. Euler–Maclaurin through order two gives
\[
 h_0\sum_{j\ge0} f_0(jh_0)
 =I_{m,v}+\tfrac12h_0 f_0(0)-\tfrac1{12}h_0^2 f_0'(0)+O(x^{-7}).
\]
The remainder is \(O(h_0^3\int|f_0'''|)=O(h_0^3 x^2)=O(x^{-7})\), and no terms survive at infinity. Since \(f_0(0)=\varphi(0)(1+O(x^{-4}))\) and \(f_0'(0)=(-x+m/v)f_0(0)\), this is exactly
\[
 I=I_{m,v}+\varphi(0)(a+xa^2/3)+o(x^{-5}).
\]
Substitute into (9), (18), (19) **with equality** at this order, and combine (21) with \(x^4J\to c_k\). The log ratio for these actual strict-tail lists is \(3k/x^2+c_k/x^4+o(x^{-4})\). This matches the upper bound, proves the inclusive lower bound by monotonicity, and completes the theorem.

## 6. Exact reproduction

The default-Python fixture performs finite exact rational and integer controls on the physical laws/moment corrections, difference-weight Jensen argument, both envelopes' Taylor-series coefficients and scalar deficit, and actual biased binomial lower witnesses. The latter compare exact finite tail counts against rationally certified Gaussian intervals. The independently preserved earlier Rademacher-only verifier is included byte-identically as a second check of the centered construction and its exact finite counts. Neither verifier evaluates the analytic majorant, discretizes frequencies, uses a sampler, or supplies a proof of the limiting theorem. The analytic proof above is what proves the uniform assertion.

Run the SHA256SUMS verification and replay script. All inputs are direct exact mathematical data from this proof; no external data, benchmark, or GPU/LLM implementation is needed.

