# Below-two universal normal spectral matching: signed radial test and exact angular-control certificate

**Theorem.** For arbitrary equal-sized complex normal matrices A,B, with spectra counted with multiplicity,
```math
d_\infty(A,B)<\frac{200}{103}\,w(A-B)
\ \le\ \frac{200}{103}\|A-B\|_2
\qquad (d_\infty(A,B)>0).
```
Thus $C_{\rm normal}\le 200/103=1.941747\ldots<2$, improving the previously reported classical universal upper 2.9038872828 by approximately 33.1%. This is the named extreme open problem SP-07's **upper-bound** side, not its sharp-value resolution. The improved perturbation measure is still numerical radius $w(E)=\max_{\lVert v\rVert=1}|v^*Ev|$. No lower-bound improvement or arithmetic/hardware speed is asserted.

The finer angle grid and exact endpoint tail-energy guard strengthen an initial signed-kernel bound of 200/101. It also strengthens the separate [positive disk profile proof](../positive-disk-localization/README.md), which has a smaller, simple analytic certificate and gives 2.21. The new ingredient is that the entire radial overlap angle is Lipschitz, so one can test against a **signed** compactly supported radial Fourier kernel and prove positivity by a finite exact one-dimensional control certificate. No numerical optimization is assumed sound by itself.

**Prior gate:** the direct [SP-07 problem and Nov 28, 2026 bound](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/eigenvalues-and-inverse-problems/SP-07/README.md), [Tang arXiv:2609.09177v2](https://arxiv.org/html/2609.09177v2), [Holden Sep 14 continuation](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-sp-continuations-2026-09-14/SP-07/report.tex), [Bhatia–Davis–Koosis JFA 1989](https://doi.org/10.1016/0022-1236(89)90095-5), [Bondarenko et al. 2504.05205v2](https://arxiv.org/abs/2504.05205), [Parusiński–Rainer 2603.23056](https://arxiv.org/abs/2603.23056) and [Bhatia–Holbrook 1987](https://doi.org/10.1016/0024-3795(87)90026-7) are discussed in the first proof. Fresh searches of all-dimensional normal spectral matching, numerical radius, Fourier disk/band-stop localization and 2025–26 arXiv/GitHub located no equal-scope bound below 2. As before this is a bounded prior check, not a proof of historical novelty. In particular the ordinary Fourier extrapolation or inverse Sylvester constant is **not** claimed improved.

## 1. Hall vector, radial overlap and a genuinely Lipschitz angle

Rescale by the positive bottleneck distance so $d_\infty(A,B)=1$; numerical radius scales identically. The labels in a failed perfect matching using edges of distance strictly less than 1 give Hall subsets I,J of combined size greater than n, with all cross-center distances at least 1. Their orthonormal eigenbasis spans contain a common unit vector x. Multiplicities are counted by rank-one labels throughout.

For a real unit direction $e=(e_1,e_2)$ let
```math
H_A(e)=e_1(A+A^*)/2+e_2(A-A^*)/(2i)
```
and similarly B. Put into the unit sphere of the real Hilbert space of square integrable complex vector functions on the direction circle, with normalized angular measure,
```math
y(t,e)=e^{itH_B(e)}e^{-itH_A(e)}x,\qquad
h(t)=\frac{1}{2\pi}\int_0^{2\pi}\operatorname{Re}
\langle x,y(t,e_\varphi)\rangle\,d\varphi.
```
Here the constant vector function x has norm 1 and $h(t)$ is the actual real inner product of that constant function with y(t). The directional Hermitian difference has norm at most $w(A-B)$. Differentiating the relative unitary product gives
```math
\|\partial_t y(t,e)\|=\|(H_A(e)-H_B(e))e^{-itH_A(e)}x\|
\le w(A-B).
```
Thus the real unit-sphere path is Lipschitz in spherical distance with speed at most $w(A-B)$. Consequently
```math
\theta(t)=\arccos h(t)\in[0,\pi],\qquad
\theta(0)=0,\qquad
|\theta(t)-\theta(s)|\le w(A-B)|t-s|.
\tag{1}
```
This follows directly by the triangle inequality for sphere distances to the constant x. It is not merely a pointwise lower cosine estimate from time zero. We will use the stronger temporal constraint.

Writing the two orthonormal eigenprojections $P_i,Q_j$, normality gives scalar directional phases in their respective eigenbases. Upon angular averaging the complex exponentials,
```math
h(t)=\sum_{i\in I,j\in J}
\operatorname{Re}\langle P_i x,Q_j x\rangle
J_0(t|a_i-b_j|), \tag{2}
```
where $J_0(t)$ is the angular average of $\cos(t\cos\varphi)$. Depending on the inner-product convention the phase may have opposite sign, but J0 is real and even. The coefficients in (2) need not be positive; the proof does not assume that.

## 2. Signed test kernel and exact global L1 guards

In the two-dimensional label plane set $K(s)=(1-|s|^2)^2$ for $|s|\le1$, and zero elsewhere. Define Bessel functions of nonnegative integer order by the convergent series
```math
J_\nu(t)=\sum_{j=0}^\infty
\frac{(-1)^j(t/2)^{2j+\nu}}{j!(j+\nu)!}.
```
The angular moment expansion of J0 is the same series at order zero. Polar coordinates for the unitary Fourier convention $(2\pi)^{-1}\int e^{-iu\cdot s}\cdot\,ds$ give
```math
\widehat K(u)=\int_0^1 r(1-r^2)^2J_0(r|u|)\,dr
=\frac{8J_3(|u|)}{|u|^3},\qquad
k(t)=\frac{8 J_3(t)}{t^2}.
\tag{3}
```
The equality follows termwise by integrating the finite radial moments: $\int_0^1 r^{2j+1}(1-r^2)^2dr=1/[(j+1)(j+2)(j+3)]$. At zero the removable limit is used.

For explicit integrability and tail control, termwise differentiation of the same entire series gives $J_0'=-J_1$, $2J_\nu'=J_{\nu-1}-J_{\nu+1}$ and $2\nu J_\nu/t=J_{\nu-1}+J_{\nu+1}$ for positive t and $\nu\ge1$. Hence the following finite sum telescopes:
```math
S(t)=J_0(t)^2+2J_1(t)^2+2J_2(t)^2+J_3(t)^2,\quad
S'(t)=-6J_3(t)^2/t.
```
Since S(0)=1 and S(t) is nonnegative, $\int_0^\infty J_3(t)^2/t\,dt\le1/6$, no asymptotic Bessel estimate needed. Cauchy–Schwarz gives for every positive T
```math
\int_T^\infty |k(t)|\,dt
\le 8\sqrt{1/6}\sqrt{\int_T^\infty t^{-3}dt}
=\frac4{\sqrt3 T}<\frac7{3T}. \tag{4}
```
For t in [0,2], the alternating series for J3 gives $0\le J_3(t)\le t^3/48$ because the term ratio after the first term is at most 1/4. Thus the integral of |k| on [0,2] is at most 1/3; (4) at T=2 gives the remaining at most 7/6. In particular
```math
\int_0^\infty |k(t)|\,dt\le 3/2. \tag{5}
```
This proves that $\widehat K$ is integrable. Fourier inversion holds for the continuous compactly supported K at every point. Using the angular J0 integral in that inversion,
```math
\int_0^\infty k(t)J_0(t|z|)\,dt=K(z).
```
By (2), and because every active cross-distance is at least 1, the **signed** test identity is
```math
\int_0^\infty k(t)h(t)\,dt=0. \tag{6}
```
The test is not a probability density, and no positive Fourier mass assumption is made. The linear combination (2) is finite and (5) ensures all interchanges are legitimate.

## 3. Exact discrete control lower bound for every angular path

Assume for contradiction $w(A-B)\le d=103/200$. Let $H=200$, mesh width $b=1/H$, horizon T=128, $N=TH=25600$, $t_i=(i+1/2)b$ for $i=0,\ldots,N-1$. Define $\eta=db=103/40000$ and
```math
j_i=\lfloor\theta(t_i)/\eta\rfloor.
```
By (1), $j_0=0$ and $|j_i-j_{i-1}|\le1$ exactly: two real numbers at distance at most one have floor integers differing by at most one. All j lie between zero and $J=\lceil(22/7)/\eta\rceil$, an upper relaxation of the angle range. The excess state is harmless because we minimize over a superset. Cosine is globally 1-Lipschitz. For every t in cell i,
```math
|h(t)-\cos(j_i\eta)|\le d b/2+\eta=3\eta/2.
\tag{7}
```

Set $Q=2^{32}$. We produce signed dyadic cell weights $w_i/Q$ for the **integral** of k (not a sampled quadrature). The exact series antiderivative at 0 is
```math
L_k(t)=\sum_{\ell=0}^\infty
\frac{(-1)^\ell t^{2\ell+2}}
{(2\ell+2)4^\ell\ell!(\ell+3)!}.
```
At horizon T, truncating after $\ell=m=200$ has uniform absolute error at most its first omitted term
```math
e_k=\frac{T^{2m+4}}
{(2m+4)4^{m+1}(m+1)!(m+4)!}<2^{-80}.
```
Indeed the omitted terms decrease in magnitude, by the explicit successive ratio bounded by $T^2/[4(\ell+1)(\ell+4)]<1$ for $\ell\ge m+1$. The endpoints are $i/H$. Use a common integer denominator of the polynomial evaluation at these endpoints, evaluate by Horner in $i^2$, subtract adjacent endpoint numerators, and floor after scaling by Q. Therefore
```math
\left|\int_{ib}^{(i+1)b} k(t)dt-w_i/Q\right|
\le 2 e_k+1/Q. \tag{8}
```
The included verifier checks the tail and computes all weights literally as huge integers, not through Bessel floating approximations.

For each j from 0 to J, let $c_j/Q$ be the dyadic floor of the cosine Taylor polynomial through degree 24 at $j\eta$. The argument is less than 16/5, and Taylor's remainder through degree 25 is at most $(16/5)^{26}/26!<1/Q$, so
```math
|c_j/Q-\cos(j\eta)|\le 2/Q. \tag{9}
```

Now minimize the integer cost
```math
V=\min_{j_0=0,\ |j_i-j_{i-1}|\le1,\ 0\le j_i\le J}
\sum_{i=0}^{N-1} w_i c_{j_i}.
\tag{10}
```
This finite path problem has the exact elementary dynamic program: initialize only state 0, then to arrive at j add $w_i c_j$ to the minimum of the preceding j and its two neighbors (omit neighbors beyond the range). The finite sentinel $2^{200}$ in the checker cannot influence the minimum: from (5),(8) the sum of absolute weights divided by Q is less than 2, and from (9) every $|c_j/Q|\le1+2/Q$; hence every accumulated genuine or spurious finite-cost increment in absolute value totals less than $3Q^2$. The sentinel therefore stays strictly greater than any genuine finite path.

Using (5),(7),(8),(9), for the actual angle path,
```math
\left|\int_0^T k(t)\cos\theta(t)dt
-\sum_i w_i c_{j_i}/Q^2\right|
\le \frac32\left(\frac32\eta+\frac2Q\right)
+2N(2e_k+1/Q).
\tag{11}
```
In detail, replace $\cos\theta(t)$ by $c_{j_i}/Q$ within each cell, using absolute Fourier mass and the first term. Then use (8) and $|c_j/Q|<2$. The negative weights are handled in exactly the same absolute-error budget. A sharper tail at this actual horizon follows directly from the same telescope $S'=-6J_3^2/t$: the remaining squared Bessel integral is at most $S(T)/6$. Evaluate $J_0(T),\ldots,J_3(T)$ by their exact degree-200-index series with absolute errors bounded by the first omitted terms (the successive ratios are below one thereafter). The checker verifies the exact upper from squaring the absolute interval endpoints is $S(T)<1/64$. Therefore the Cauchy–Schwarz tail in (4) gains a factor $1/8$, so beyond T the debit is at most $7/(24T)$. Combining (10)–(11),
```math
\int_0^\infty k(t)h(t)dt\ge
V/Q^2-\frac32\left(\frac32\eta+\frac2Q\right)
-2N(2e_k+1/Q)-\frac7{24T}
> 1/1000. \tag{12}
```
The last strict sign is certified by ordinary integer and rational arithmetic in verify.py. The exact integer optimum is 277911638688871899; the lower bound in (12), rounded *down* to a 10^(-9) grid solely for display, is 0.006981302. There are 25600 literal signed-integral cells and 1222 angle states; all integer min computations are exact. A short enumeration independently checks the DP update identity on eight cells. No experimental matrix sample or floating optimization establishes (12).

Equation (12) contradicts (6). Hence $w(A-B)>103/200$ after rescaling, proving the theorem. The same proof gives zero intersection for any two normal spectral subspaces with cross-center separation at least 1 at or below this numerical-radius scale. The no-common-vector conclusion is the exact assertion used in Hall's theorem. Nothing here resolves which finite examples approach the **sharp** constant.

