# Sharp forward Hölder inequalities for centered log-concave laws

January 1, 2027. Independent scalar probability proof. No sampling algorithm, numerical optimization, hardware, or measured performance claim.

## 1. Statement and scope

For every nondegenerate real log-concave random variable \(X\) of mean zero and every \(0<p<q<\infty\),
\[
 \boxed{\frac{\|X\|_p}{\|X\|_q}\le
 \frac{(q+1)^{1/q}}{(p+1)^{1/p}}.}
\]
Every centered uniform interval of positive length attains equality. Degenerate centered laws satisfy the cross-multiplied statement.

This resolves the entire positive-order range of the forward Hölder question posed in Melbourne–Roysdon–Tang–Tkocz, *From simplex slicing to sharp reverse Hölder inequalities*, J. London Math. Soc. 113 (2026), §3.2, [DOI 10.1112/jlms.70461](https://doi.org/10.1112/jlms.70461), [arXiv:2505.00944v2](https://arxiv.org/abs/2505.00944v2). The authors explicitly suspect the centered uniform extremizer for \(0<p<q\), while their main theorems go in the opposite direction. Their §3.2 also credits the even-unimodal forward comparison as known. No claim is made for negative moment orders, where they suspect different extremizers, or for equality-case uniqueness among general laws.

Direct current exact-scope searches on arXiv, GitHub/OpenAI math, 2025–26 preprints and Hexagon before and after the proof (January 1, 2027) found the above primary statement rather than a later solution of its positive-order question. This is a literature search conclusion, not a claim that absence of a web result proves priority.

The proof reduces by one-constraint localization to centered exponential densities on intervals. A signed Mellin derivative measure then proves log-convexity from a *single* scalar inequality at order zero. The latter is proved analytically at both unbounded ends of the interval-length parameter and by certified rational lower bounds covering its entire remaining compact range. There is no inference from a finite collection of point samples of the target function.

## 2. Localization to an exponential needle

Let \(M_u=\mathbb E|X|^u\) and \(C=(p+1)^{q/p}/(q+1)>0\). The desired inequality is
\[
 M_q\ge C M_p^{q/p}.
\]
For compactly supported centered laws, the functional
\[
 \Phi(\mu)=C\left(\int|x|^p\,d\mu\right)^{q/p}
    -\int|x|^q\,d\mu
\]
is convex and weakly continuous on probabilities supported in a fixed compact interval \([-R,R]\), \(R>0\). Suppose it has a positive value \(\delta>0\) at a centered log-concave probability.

Maximize instead
\[
 \Phi(\mu)-K\int x\,d\mu
\]
over log-concave probabilities on \([-R,R]\) with \(\int x\,d\mu\ge0\). This is still convex and continuous. The one-linear-constraint localization theorem of Fradelizi–Guédon, *The Extreme Points of Subsets of s-Concave Probabilities and a Geometric Localization Theorem*, Discrete Comput. Geom. 31 (2004), 327–335, Theorem 2, [direct author PDF](https://perso.math.u-pem.fr/fradelizi.matthieu/pdf/localizationDCG.pdf), with \(s=0\) and linear test \(x\), gives a maximizing Dirac at \(x\ge0\), or a log-affine probability on a segment with \(\int x\,d\mu=0\).

The Dirac value is \((C-1)|x|^q-Kx\). Its supremum over \(0\le x\le R\) tends to zero as \(K\to\infty\): for any small positive cutoff \(\varepsilon\), values on \([0,\varepsilon]\) are at most \(|C-1|\varepsilon^q\), and on \([\varepsilon,R]\) they are at most \(|C-1|R^q-K\varepsilon\). Choose \(K\) ruling out Dirac values \(\ge\delta\). The original centered measure still obtains \(\delta\). It therefore suffices to prove the inequality for centered exponential needles.

General nondegenerate log-concave laws have all positive moments finite by exponential tail decay. Truncate to growing compact intervals and subtract the truncated mean, preserving log-concavity; all fixed positive moments then converge by dominated convergence. Thus the compact-support result implies the assertion.

If the needle is uniform it is centered on a symmetric interval and equality follows by integration. Otherwise reflection, scaling and normalization give a density proportional to \(e^{-x}\) on \([-a,b]\), where
\[
 L=a+b>0,\quad
 a=1-\frac{L}{e^L-1}\in(0,1),\quad b=L-a\ge a.
\]
The mean condition gives
\[
 (1-a)e^a=(1+b)e^{-b}.
\]
Both \(a\) and \(b\) increase with \(L\): \(a\) is the mean of a decreasing exponential conditioned on \([0,L]\), and \(b\) is the mean of an increasing exponential conditioned on the same interval. Either mean increases when the upper cutoff increases. Reflection of pairs \(x,L-x\) shows \(a\le L/2\).

## 3. Signed Mellin derivative measure

The unnormalized absolute-radius density \(g(t)\) equals \(2\cosh t\) on \([0,a)\), \(e^{-t}\) on \((a,b)\), and zero beyond \(b\). For \(u\ge0\), integration by parts gives
\[
 (u+1)\int_0^\infty t^u g(t)\,dt =-\int t^{u+1}\,dg(t).
\]
There are downward jumps at \(a\) and \(b\) of sizes \(e^a\) and \(e^{-b}\), respectively. The signed derivative measure has a negative continuous part on \((0,a)\) and positive continuous part on \((a,b)\).

Set \(A=ae^a\), \(x=t/a\). Dividing the right side by \(A a^u\) gives the Mellin transform
\[
 M(u)=1+P_0(u)-N_0(u)>0
\]
of \(\delta_1+P-N\), with:
- \(P\): atom \(be^{-b}/A\) at \(b/a\), plus density \(a^2x e^{-ax}/A\) on \([1,b/a]\).
- \(N\): density \(2a^2 x\sinh(ax)/A\) on \([0,1]\).

Write
\[
 P_j(u)=\int x^u(\log x)^j\,dP(x),\qquad
 N_j(u)=\int x^u(-\log x)^j\,dN(x)
\]
for \(j=0,1,2\). Both \(P,N\) are positive measures. The derivatives are \(M'=P_1+N_1\) and \(M''=P_2-N_2\); differentiation is justified by bounded supports and the integrable \(O(x^2)\) density near zero.

The log-convexity determinant is
\[
 \begin{split}
 M M''-(M')^2={}&(1-N_0)P_2-(1+P_0)N_2-2P_1N_1\\
 &+(P_0P_2-P_1^2)+(N_0N_2-N_1^2).
 \end{split}
\]
The last two terms are nonnegative by Cauchy. Setting \(s=\sqrt{P_2/P_0}\) and using \(P_1/P_0\le s\), the determinant divided by \(P_0>0\) is at least
\[
 (1-N_0)s^2-2N_1s-(1+1/P_0)N_2. \tag{1}
\]
For \(u\ge0\), \(P_0(u)\) is nondecreasing. So is \(P_2(u)/P_0(u)\): tilting a nonnegative log-coordinate by its exponent increases its second moment, by pairwise covariance. Each \(N_j(u)\) is nonincreasing.

Convexity of sinh on \([0,a]\) gives \(\sinh(ax)\le x\sinh a\) for \(0\le x\le1\). Using \(\int_0^1 x^{2+u}(-\log x)^j dx=j!/(3+u)^{j+1}\), we have at all \(u\ge0\)
\[
 N_0(u)\le n_0=\tfrac13 a(1-e^{-2a}),\quad
 N_1(u)\le n_1=n_0/3,\quad N_2(u)\le n_2=2n_0/9.
\]
In particular \(n_0<1\). Thus if \(r\le P_0(0)\), \(s_0\le\sqrt{P_2(0)/P_0(0)}\), where \(r>0,s_0\ge0\), it suffices to prove
\[
 (1-n_0)s_0^2-2n_1s_0-(1+1/r)n_2>0. \tag{2}
\]
The upward quadratic on the left has nonpositive constant and nonpositive linear coefficient. A positive value at \(s_0\ge0\) places it above its nonnegative root; it remains positive at all \(s\ge s_0\). By monotonicity noted above, (1) is positive for every \(u\ge0\).

Therefore \(\log M(u)\) is convex. Multiplication by a positive constant and by \(a^u\) preserves log-convexity. For the normalized needle, it follows that
\[
 H(u)=\log((u+1)\mathbb E|X|^u)
\]
is convex and \(H(0)=0\). Its secant \(H(u)/u=\log((u+1)^{1/u}\|X\|_u)\) increases on positive \(u\); this is exactly the desired sharp inequality.

## 4. Scalar certificate over the entire interval-length parameter

Write \(W=P_2(0)/P_0(0)\). Explicitly,
\[
 \begin{split}
 P_0(0)&=\frac{(a+1)e^{-a}-e^{-b}}{ae^a},\\
 P_2(0)&=\frac{be^{-b}\log^2(b/a)+
              \int_a^b te^{-t}\log^2(t/a)\,dt}{ae^a}.
 \end{split}
\]

### 4.1. Small lengths: \(0<L\le1/10\)

Then \(a\le1/20\). Also \(b\ge a/(1-2a/3)\): write
\[
 \psi_-(a)=-\log(1-a)-a,\qquad
 \psi_+(b)=b-\log(1+b).
\]
They coincide by the mean condition. For \(b_0=a/(1-2a/3)\),
\[
 (\psi_+(b_0))'=\frac{a}{(1+a/3)(1-2a/3)^2}
 \le \frac{a}{1-a}=\psi_-'(a)
\]
because the denominator on the left is \(1-a+4a^3/27\). Both functions vanish at zero, and \(\psi_+\) increases; hence the stated bound on \(b\). In particular \(\ell=\log(b/a)\ge 2a/3\).

We have \(P_0(0)\ge (b/a)e^{-L}\ge9/10\). The ratio of \(P\)'s continuous mass to its atom is at most \((b-a)e^{b-a}\le(1/10)e^{1/10}<1/8\): in the continuous numerator integral bound \(t\le b\) and \(e^{-t}\le e^{-a}\), then divide by the atom numerator \(be^{-b}\). Consequently \(W\ge(8/9)(2a/3)^2>(3a/5)^2\).

Choose \(s_0=3a/5\), \(r=9/10\). Since \(1-e^{-2a}\le2a\),
\[
 n_0\le2a^2/3,\quad n_1\le2a^2/9,\quad n_2\le4a^2/27.
\]
The left side of (2) divided by \(a^2\) is at least
\[
 (1-1/600)(9/25)-(1+10/9)(4/27)
       -2(3/5)(2/9)(1/20)>0.
\]

### 4.2. Large lengths: \(L\ge7\)

Since \(a(7)>99/100\), monotonicity gives \(99/100<a<1\). Also \(b=L-a\ge6\).

The explicit formula bounds \(26/100<P_0(0)<28/100\): use lower \((2/e-e^{-6})/e\) and upper \(\frac{199}{99}e^{-198/100}\). Additionally, \(a\le1\) and \(b\ge6\) give
\[
 P_2(0)\ge e^{-1}\int_1^6 te^{-t}\log^2 t\,dt
 > (56/100)/(272/100).
\]
The last strict integral bound is certified by the 500-term lower sum on intervals \([i/100,(i+1)/100]\), using the right endpoint for decreasing \(te^{-t}\) on \(t\ge1\) and the left endpoint for increasing \(\log^2 t\). Also \(e<272/100\).

Hence \(W>(85/100)^2\); choose \(s_0=85/100,r=26/100\). The rational bounds \(n_0<289/1000,n_1<97/1000,n_2<65/1000\) imply (2) by substitution with positive strict margin. These elementary endpoint numerical claims are verified in the exact replay.

### 4.3. Middle range: \(1/10\le L\le7\)

Cover this interval with scaled rational endpoints (integer scale \(10^{20}\)); at left \(L\) use the smaller of \(L^2/100\) rounded down to the grid, \(1/50\), and the remaining interval. This gives 1212 closed intervals covering the compact range, with positive steps.

Monotonicity of \(a,b\) allows directed endpoint bounds \(a_0\le a\le a_1,\ b_0\le b\le b_1\). The code verifies \(b_0>a_1>0\) for every cell. Put \(A_0\le a_0e^{a_0}\), \(A_1\ge a_1e^{a_1}\). Lower and upper bounds \(r,R\) of \(P_0(0)\) follow using the decreasing function \((a+1)e^{-a}\) and the above exact formula.

A lower bound \(J\) on \(P_2(0)\) is obtained from the atom using \(b_0e^{-b_1}\log^2(b_0/a_1)\), and from the integral by dropping the outside of \([a_1,b_0]\) and partitioning it into 64 grid intervals \([v,w]\). On each interval the integrand is at least \(v e^{-w}\log^2(v/a_1)\), so multiply by its exact positive length and sum. Divide both contributions by \(A_1\). Thus \(W_0=J/R\le W\).

With upward rational bounds on \(n_j\) from \(a_1\), verify
\[
 D=(1-n_0)W_0-(1+1/r)n_2>0,\qquad
 D^2>4n_1^2 W_0.
\]
These strict inequalities imply (2) for \(s_0=\sqrt{W_0}\); no numerical square-root approximation is involved.

All quantities in the checker are rational bounds with outward rounding. Positive exponential Taylor terms are bounded in both directions for 60 terms. For inputs in \([0,7]\), after term 60 each successive ratio is at most \(7/61<1/2\), so the entire omitted positive tail is bounded by term 60. Negative exponential bounds are reciprocals. The log lower bound for \(x\ge1\) takes 64 positive terms in
\[
 \log x=2\operatorname{atanh}\left(\frac{x-1}{x+1}\right).
\]
Outward rounding uses only nonnegative arithmetic for these functions, and the log is used only as a lower bound. All divisions in the final determinant comparison have positive denominators; the checker takes the lower bound on \(D\) and its square and the upper bound on the right. Every interval is checked independently. This gives a certificate for every real \(L\) in the middle range, not a statistical numerical estimate.

## 5. Exact reproduction

The self-contained default-Python checker uses only integer arithmetic (and exact rational endpoint constants). It proves positivity on 1212 middle cells, bounds 77,568 middle integral subcells and 500 large-tail integral cells. Expected exact output is in evidence.json. Replay:

    shasum -a 256 -c SHA256SUMS
    bash replay.sh

The final minimum lower \(D\) among middle cells in scale \(10^{20}\) units is 33462232487399321; the smallest lower squared-comparison margin in the same fixed scale is 11087576822554. The lower integral bound from 500 subcells is 56372146191082988798 / \(10^{20}\), exceeding \(56/100\). These are deterministic certificate values, not floating estimates.
