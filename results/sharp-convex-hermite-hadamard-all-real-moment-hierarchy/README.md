# Sharp volume-normalized convex Hermite–Hadamard inequality, with an all-real moment hierarchy

Frozen original, 2027-01-01. Pure integral inequality. No claim about subharmonic functions in general, physical implementations, or GPU/LLM performance.

## 1. Statement and priority

Let \(K\subset\mathbb R^n\), \(n\ge1\), be compact and convex with nonempty interior. Let \(f:K\to[0,\infty)\) be continuous, convex, and not identically zero. Let \(\psi\) be any norm on \(\mathbb R^n\), with closed Wulff body \(W=\{x:x\cdot v\le\psi(v)\ \forall v\in\mathbb R^n\}\) and \(w=|W|\). Define
\[
I_r=\int_K f^r\,dx\quad(r>0),\qquad I_0=|K|,\qquad
S_r=\int_{\partial K}\psi(\nu_K)f^r\,d\mathcal H^{n-1}.
\]
The outer unit normal \(\nu_K\) exists almost everywhere on the boundary. For \(n=1\) use the ordinary counting measure on the two endpoints.

**Theorem.** For every real \(p\ge1\),
\[
\boxed{S_p\ \ge\ n w^{1/n}\,\frac{I_p^{(n+p-1)/n}}{I_{p-1}^{p/n}}.}\tag{1}
\]
The constant is optimal. Every translate and positive dilate of \(W\) with positive constant \(f\) attains it; for \(p>1\) these are exactly the equality cases.

For Euclidean \(\psi\) and \(p=1\), with \(\omega_n\) the unit ball volume, (1) gives the exact volume-power normalization
\[
\int_K f\,dx\ \le\ \frac{|K|^{1/n}}{n\omega_n^{1/n}}\int_{\partial K}f\,d\sigma.
\]
Thus the sharp constant in the continuous nonnegative convex class is \(1/(n\omega_n^{1/n})\), asymptotic to \(1/\sqrt{2\pi e n}\). In particular, this tends to zero. This is the convex part of the second Hermite–Hadamard question in [Steinerberger, Some open problems, §25, p. 28 (March 31, 2026)](https://faculty.washington.edu/steinerb/openproblems.pdf) and [AIM Shape optimization with surface interactions, Problem 6.1](https://aimath.org/pastworkshops/shapesurfacerep.pdf). We make no claim to determine the sharp constant for the larger subharmonic class.

For \(p>1\), applying the \(p=1\) result to the convex function \(f^p\) would give only \(S_p\ge n w^{1/n} I_p/|K|^{1/n}\). The factor gained by (1) is
\[
\left(\frac{|K| I_p^{p-1}}{I_{p-1}^p}\right)^{1/n}\ge1,
\]
by Hölder, with strict gain for nonconstant \(f\). The theorem controls consecutive interior moments in an ordinary real (not merely integer) parameter.

**Public primary input.** Giulia Anastasi, Vesa Julin and Massimiliano Morini, [The isoperimetric inequality for anisotropic capillarity outside convex sets, arXiv:2612.14760v1, December 9, 2026](https://arxiv.org/html/2612.14760v1), Theorem 1.1 at \(\lambda=0\), equation (1.5). In dimension \(D\), for any norm \(\Phi\), any closed convex obstacle \(C\) with nonempty interior, and every finite-measure, finite-perimeter set \(E\subset\mathbb R^D\setminus C\), their theorem gives
\[
P_\Phi(E;\mathbb R^D\setminus C)
 \ge D\left(\frac{|W_\Phi|}{2}\right)^{1/D}|E|^{(D-1)/D}.\tag{2}
\]
We use only this published preprint theorem as a black box, with its arbitrary-norm generality, not its proof method. Our new argument chooses a parameter-dependent anisotropy and tapered lift. The following is a deduction from (2); should the cited theorem change, the dependence is explicit.

## 2. A scalar minimization and the endpoint \(p=1\)

For positive \(A,B,p,q\), set \(D=p+q\). Elementary differentiation gives
\[
\min_{e>0} \frac{A+B e}{e^{q/D}}
 = D\,p^{-p/D}q^{-q/D} A^{p/D}B^{q/D},
 \qquad e_*=\frac{q A}{p B}.\tag{3}
\]
The function diverges at both endpoints, and its derivative changes sign precisely once. When \(A=pJ\), the minimum is \(Dq^{-q/D}J^{p/D}B^{q/D}\).

Fix \(h>0\), and in dimension \(n+1\) let
\[
E_e=\{(x,t):x\in\operatorname{int}K,\ 0<t< e f(x)\},\qquad
C_e=\{(x,t):x\in K,\ t\ge e f(x)\}.
\]
Convexity and continuity of \(f\) make \(C_e\) closed and convex with nonempty interior. Use the norm \(\Phi(a,b)=h\psi(a)+|b|\), whose Wulff body is \(hW\times[-1,1]\). The set \(E_e\) has volume \(eI_1\); its top on \(t=e f(x)\) is excluded from relative perimeter in (2). The bottom contributes at most \(|K|\); the horizontal side contributes \(h e S_1\). These assertions also hold when \(f\) vanishes: the bottom portion is only present where \(f>0\); upper corners have no additional area. Finite perimeter follows since \(E_e\) agrees almost everywhere with the difference of the compact convex cylinder \(K\times[0,T]\) and its closed convex intersection with \(C_e\), for any \(T> e\max f\). The side area formula follows by continuity of \(f\) and the product boundary measure, with \(\nu_K\) at regular boundary points.

Write \(V=I_0\). Applying (2) to this set, for every \(e>0\),
\[
V+h e S_1\ge(n+1)(h^n w)^{1/(n+1)}(e I_1)^{n/(n+1)} .
\]
Here \(S_1>0\), since a nonzero nonnegative continuous convex function cannot vanish on all of \(\partial K\). Using (3) with \(p=1,\ q=n,\ A=V,\ B=hS_1\) gives
\[
hS_1\ge n(h^n w)^{1/n} I_1/V^{1/n}.
\]
Cancel \(h\) to obtain (1) at \(p=1\).

## 3. The tapered lift for every real \(p>1\)

Fix \(p>1\), and choose *any* integer \(m>p\). Define
\[
\alpha=\frac{p-1}{m-1},\qquad \delta=m-p,\qquad q=n+\delta,\qquad D=n+m=p+q.
\]
Thus \(0<\alpha<1\), \(\delta>0\), \(\alpha(m-1)=p-1\). Let \(B_{m-1}\) be the Euclidean unit ball in \(\mathbb R^{m-1}\), with volume \(b_{m-1}\). The centrally symmetric body
\[
U=\{(u,z)\in\mathbb R\times\mathbb R^{m-1}:|u|\le1,\ |z|\le(1-|u|)^\alpha\}
\]
is convex. Indeed, the nonnegative radius is a concave function of \(u\); the triangle inequality gives convexity of the full body. It has interior. Its half-volume is
\[
c=\frac{|U|}{2}=\int_0^1 b_{m-1}(1-u)^{\alpha(m-1)}\,du=\frac{b_{m-1}}p.
\]
Its support norm is the exact formula
\[
\phi(a,b)=\sup_{0\le s\le1}\big(|a|(1-s)+|b|s^\alpha\big).
\tag{4}
\]
For \(h>0\) the norm \(\Phi(v,a,b)=h\psi(v)+\phi(a,b)\) has Wulff body \(hW\times U\), with half-volume \(h^n w c\).

In \(\mathbb R^D\) with coordinates \((x,t,z)\), take
\[
E_e=\{x\in\operatorname{int}K,\quad 0<t< e f(x),\quad |z|< t^\alpha\},
\qquad
C_e=\{x\in K,\quad t\ge e f(x),\quad z\in\mathbb R^{m-1}\}.
\]
We have \(E_e\cap C_e=\varnothing\); \(C_e\) is closed and convex with nonempty interior. By the volume of each cross-section and Fubini,
\[
|E_e|=\int_K\int_0^{e f(x)} b_{m-1} t^{p-1}\,dt\,dx = c e^p I_p.\tag{5}
\]
These are admissible finite-perimeter sets even if \(f\) is not differentiable at the boundary. Indeed, for \(T>e\max_K f\), the set \(Q=K\times\{0\le t\le T,\ |z|\le t^\alpha\}\) is compact convex with interior. The two compact convex sets \(Q\) and \(Q\cap C_e\) have finite perimeter, and \(E_e\) agrees almost everywhere with their difference. Locally off the closed obstacle, the difference agrees with \(Q\). Thus only portions of the boundary of \(Q\) outside \(C_e\) contribute to (2); the top cap \(t=T\) contributes nothing. The set at \(t=0,z=0\) has dimension \(n<D-1\); mixed corners at \(x\in\partial K,\ |z|=t^\alpha,\ t>0\) have dimension at most \(D-2\). The latter statement follows by the countably locally Lipschitz parametrizations of the convex boundary and the smooth taper on \(t>0\). The portion on the obstacle itself is excluded. On the horizontal sides the normal is \((\nu_K,0,0)\), and their relative anisotropic perimeter is
\[
h c e^p S_p.
\]

For the remaining taper, parameterize \(|z|=t^\alpha\) by \((t,\vartheta)\) with \(|\vartheta|=1\). Its outward normal before unit normalization is \((0,-\alpha t^{\alpha-1},\vartheta)\). Formula (4) and the supporting tangent to \(s^\alpha\) at \(s=t\) give
\[
\phi(-\alpha t^{\alpha-1},\vartheta)
 \le \alpha t^{\alpha-1}+(1-\alpha)t^\alpha.\tag{6}
\]
For \(0<t\le1\) this is equality, as \(s=t\) is available in (4). For \(t>1\) it is strict, by strict concavity and compactness of the maximizing interval. The Euclidean area factor is \(t^{\alpha(m-2)}\sqrt{1+\alpha^2 t^{2\alpha-2}}\); homogeneity cancels the square root in the norm of the unit normal. Integrating over the sphere (counting its two points for \(m-1=1\)) and \(t\), and using \(\alpha(m-1)=p-1\), yields
\[
\begin{aligned}
P_{\rm taper}
&\le (m-1)b_{m-1}\int_K\int_0^{e f(x)}
   t^{\alpha(m-2)}\big(\alpha t^{\alpha-1}
            +(1-\alpha)t^\alpha\big)\,dt\,dx\\
&=p c e^{p-1} I_{p-1}+\delta c e^p I_p .\tag{7}
\end{aligned}
\]
All integrals are convergent, as the first power of \(t\) is \(p-2>-1\). If \(e f(x)>1\) on a set of positive interior measure, the inequality in (7) is strict: then the strict pointwise gap in (6) is integrated over a positive-measure collection of taper segments. In particular neither smoothness of the function nor differentiability of the anisotropic norm is needed for this strictness test.

## 4. Eliminate both dilation parameters

Insert (5) and (7), with the horizontal contribution, into (2). Dividing by \(c e^{p-1}\) gives, for every \(e>0\) and \(h>0\),
\[
p I_{p-1}+e(h S_p+\delta I_p)
 \ge D(h^n w)^{1/D}I_p^{(D-1)/D}e^{q/D} .\tag{8}
\]
Apply (3) with \(A=p I_{p-1},B=h S_p+\delta I_p\). All these quantities are positive. Simplifying the resulting powers produces
\[
h S_p+\delta I_p\ge q (h^n w)^{1/q}
                    \frac{I_p^{(D-1)/q}}{I_{p-1}^{p/q}}.
\tag{9}
\]
Let \(s=1/h\), \(L=w^{1/q}I_p^{(D-1)/q}/I_{p-1}^{p/q}\). Then (9) is
\[
S_p\ge q L s^{\delta/q}-\delta I_p s \qquad(s>0).
\]
Since \(0<\delta/q<1\), the right side is strictly concave, with a unique maximizer
\[
s_*=(L/I_p)^{q/n}
 =\left(\frac{w I_p^{p-1}}{I_{p-1}^p}\right)^{1/n}.
\]
Using \(L s_*^{\delta/q}=I_p s_*\) there gives \(S_p\ge n I_p s_*\), exactly (1). The auxiliary integer \(m\) has disappeared entirely. This cancellation is what permits the full continuum of real exponents.

## 5. Sharpness and rigidity at \(p>1\)

Take \(f=a>0\) constant and \(K=x_0+R W\). Write \(V=R^n w\). The support-plane identity and divergence theorem give \(P_\psi(K)=nR^{n-1}w\). Hence \(S_p=a^p n w^{1/n}V^{(n-1)/n}\), which is equality in (1). This works at every \(p\ge1\), including nonsmooth Wulff bodies.

Conversely, suppose \(p>1\) and (1) is equality. At \(h=1/s_*\), the equality value is \(hS_p=nI_p\), and the minimizing \(e\) from (3) is
\[
e_*=\frac{q I_{p-1}}{h S_p+\delta I_p}
    =\frac{I_{p-1}}{I_p}.
\]
At this pair of scales all inequalities leading from (2) through (8) must be equalities. By the strictness in (7), \(e_* f(x)\le1\) almost everywhere. Now write \(M=I_p/I_{p-1}\). Since \(f\le M\) almost everywhere,
\[
0=M I_{p-1}-I_p=\int_K f^{p-1}(M-f)\,dx
\]
forces \(f\in\{0,M\}\) almost everywhere. A continuous function on the convex connected interior, whose open subsets have positive measure, with only these two values almost everywhere and positive integral, is identically \(M\); continuity extends this to all of \(K\). For constant \(f>0\), (1) reduces to equality in the classical anisotropic isoperimetric (Wulff) inequality. For convex bodies, its equality condition is that \(K\) be a translate and positive dilate of \(W\) (the equality case of the first Minkowski mixed-volume inequality, valid for arbitrary full-dimensional convex bodies). No classification from the newer obstacle theorem is assumed. We make no complete classification claim for equality at \(p=1\).

## 6. Current comparison and verification

- [Lu–Steinerberger, arXiv:1905.03216](https://arxiv.org/abs/1905.03216), and [Beck et al., arXiv:1907.06122](https://arxiv.org/abs/1907.06122), give upper estimates for the larger nonnegative subharmonic class. [Larson, arXiv:2005.01853v2](https://arxiv.org/abs/2005.01853), proves the sharp constant \(n\) for the *boundary-mean* normalization, and analyzes the other powers in §4. In particular his cited \(d,1\) (volume-power) bound for the subharmonic class is \(d^{-1/2}\omega_d^{-1/d}\). Our convex upper bound improves that displayed upper constant by \(\sqrt d\). This is not a claim about the sharp subharmonic constant.
- [Ferudun, Convex Near-Extremizers for the Multidimensional Hermite-Hadamard Inequality, Oct 15 2026](https://eulersolve.org/papers/aim-analysis-0032/) proves sharpness of Larson's *boundary-mean* constant also with convex functions, and explicitly leaves both volume-power constants undetermined. We do not claim novelty for the boundary-mean result.
- [Tokmachev, arXiv:2607.08869](https://arxiv.org/abs/2607.08869) treats interior-to-boundary convex order under centroid conditions or special circumscribed polytopes. It does not give the present universal volume-power moment bound.
- The black-box December 9 theorem (2) is explicitly credited; it proves an anisotropic relative isoperimetric inequality, not the consecutive convex moment inequality (1). Targeted 2025–26, January 1 2027, arXiv/GitHub, volume-normalized Hermite–Hadamard, anisotropic convex-function moment, and tapered-lift comparisons did not identify an equal-scope published result. No absolute historical priority claim is made. The contribution asserted here is the sharp convex volume-power frontier and the arbitrary-real-exponent hierarchy with equality for \(p>1\).
- The accompanying deterministic, standard-library Python exact controls separately test the supporting-tangent inequality, strict taper outside \(t\le1\), the powered identities eliminating the two dilation factors, and literal volume/boundary moments for weighted rectangular boxes and continuous affine/ramp functions at rational positive \(p\). All fractional powers in these finite controls are represented through rational bases and integer powers. They are checks of the proof's formulas, not substitutes for the analytic proof or checks of the black-box theorem.
- No physical implementation, empirical benchmark, or GPU/LLM speedup is asserted.

Run \`bash replay.sh\` and compare the emitted output to \`evidence.json\` (the script does this automatically). The manifest binds the four original files, excluding the manifest itself.
