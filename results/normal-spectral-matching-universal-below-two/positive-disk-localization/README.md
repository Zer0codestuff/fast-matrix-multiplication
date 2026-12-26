# Universal 2.21 bound for multiplicity-preserving normal spectral matching

**Theorem.** For any complex normal matrices $A,B\in\mathbb C^{n\times n}$, list the spectra with multiplicity and define
```math
d_\infty(A,B)=\min_{\pi\in S_n}\max_j|a_j-b_{\pi(j)}|,
\qquad
w(E)=\max_{\|x\|=1}|x^*Ex|.
```
Then
```math
d_\infty(A,B)\le \frac{221}{100}w(A-B)
\le \frac{221}{100}\|A-B\|_2.
```
In fact the first inequality is strict whenever $d_\infty>0$. This improves the previously reported universal operator-norm upper bound 2.9038872828 by approximately 23.9%, simultaneously strengthening the perturbation measure to the numerical radius. It does **not** determine the sharp constant: known examples exceed 1, and no new matching lower bound or ordinary matrix multiplication exponent is asserted.

## Prior and scope gate (2026-12-26)

- Bhatia–Davis–McIntosh, *Perturbation of spectral subspaces and solution of linear operator equations*, LAA 52–53 (1983), 45–67; Bhatia–Davis–Koosis, *An extremal problem in Fourier analysis with applications to operator theory*, JFA 82 (1989), 138–150, [DOI](https://doi.org/10.1016/0022-1236(89)90095-5). Their Fourier inverse-equation method gives a dimension-independent bound from an $L^1$ extrapolation problem. The method below is different: two **vector-valued** localized spectral lifts, a common vector from Hall's obstruction, $L^2$ Plancherel, and unit-sphere angle control. It does not claim an improvement for the ordinary inverse-equation Fourier extrapolation constant.
- [Tang 2609.09177v2, Theorem 1.1](https://arxiv.org/html/2609.09177v2) obtains the sharper finite-dimensional truncated singular-value bound. [SP-07 current 2026-11-28 problem and proof](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/eigenvalues-and-inverse-problems/SP-07/README.md) records the further finite-dimensional bound $d_\infty^2\le s_1^2+\frac12\sum_{i=2}^{\lfloor(n+1)/2\rfloor}s_i^2$, the order-three bound, and the classical universal comparator 2.9038872828. Our result is unrestricted in $n$, complementary to those finite-order bounds.
- [Holden Sep 14 primary continuation](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-sp-continuations-2026-09-14/SP-07/report.tex) contains the odd-polygon completion barriers, exact finite lower certificate of order 193, and stationary variational model; the stationary quotient is not an actual finite witness. This paper's lower-bound mechanism is not used.
- [Bondarenko–Ortega-Cerdà–Radchenko–Seip 2504.05205v2](https://arxiv.org/abs/2504.05205) (Jan 2026 revision) studies the classical Hörmander–Bernhardsson $L^1$ extremal function. [Parusiński–Rainer 2603.23056](https://arxiv.org/abs/2603.23056), Proposition 3.4, retains a classical bound below 3. Searches of current arXiv/GitHub, including numerical radius, Plancherel/disk localization and normal matching, located no equal-scope 2.21 upper bound. This is a bounded primary-literature check rather than a proof that no undiscovered prior exists.
- Bhatia–Holbrook, *Unitary invariance and spectral variation*, LAA 95 (1987), 43–68, [DOI](https://doi.org/10.1016/0024-3795(87)90026-7), treat numerical-radius (and other weakly unitarily invariant) **normal-path arclength** inequalities. We do not construct a path of normal matrices or assume short normal paths; we use only two exponentials of Hermitian directional components and their relative vector path.

## 1. Hall's witness and exact vector-valued spectral localization

Put $\Delta=d_\infty(A,B)$; if Δ=0 the conclusion holds. At positive Δ, make a bipartite graph on **label indices**, with an edge exactly when $|a_i-b_j|<\Delta$. It has no perfect matching. By Hall, there exist nonempty index sets I,J of the two label lists with |I|+|J|>n and every cross distance at least Δ. Choose orthonormal eigenbases, including arbitrary orthonormal choices within repeated eigenspaces, and a common unit vector x in the spans of I and J. Write the rank-one eigenprojections $P_i,Q_j$ onto these bases.

Identify complex labels with points in the real plane. Let $R=\Delta/2$, and use a real radial function $\phi_R\in L^2(\mathbb R^2)$, supported in the disk of radius R, normalized to norm one. Define
```math
F_A(s)=\sum_i\phi_R(s-a_i)P_i x,
\qquad
F_B(s)=\sum_j\phi_R(s-b_j)Q_j x.
```
Only i in I and j in J are nonzero. The supports have disjoint interiors because cross-center distances are at least 2R; tangencies are measure zero. Thus their vector-valued inner product is zero. Each has squared norm one by pointwise orthogonality of its own eigencoordinates.

For u in the real plane define $H_A(u)=u_1\operatorname{Re}A+u_2\operatorname{Im}A$, where the real and imaginary parts here are the Hermitian parts $(A+A^*)/2$ and $(A-A^*)/(2i)$. Normality gives simultaneous diagonalization of these two parts, so the Fourier transform with the unitary two-dimensional convention $(2\pi)^{-1}\int e^{-iu\cdot s}(\cdot)\,ds$ is
```math
\widehat F_A(u)=\widehat\phi_R(u)e^{-i H_A(u)}x
```
and likewise B. Vector-valued Plancherel therefore gives the exact identity
```math
0=\int_{\mathbb R^2}|\widehat\phi_R(u)|^2
\operatorname{Re}\langle e^{-iH_A(u)}x,e^{-iH_B(u)}x\rangle\,du. \tag{1}
```
All integrations exist absolutely by the scalar L2 identity and norm-one vectors.

## 2. Relative unitary evolution and angular comparison

For any two Hermitian matrices H,K and a unit vector x, the curve
```math
y(t)=e^{itK}e^{-itH}x,\quad 0\le t\le1
```
lies on the unit sphere of the underlying **real** Hilbert space, and
```math
y'(t)=-i e^{itK}(H-K)e^{-itH}x,
\qquad \|y'(t)\|\le\|H-K\|_2.
```
The sphere distance between endpoints is $\arccos\operatorname{Re}\langle y(0),y(1)\rangle\in[0,\pi]$, no greater than the length (including antipodal endpoints). Consequently
```math
\operatorname{Re}\langle e^{-iH}x,e^{-iK}x\rangle
\ge \cos(\min\{\|H-K\|_2,\pi\}). \tag{2}
```
There is no commutativity assumption between H and K. For E=A-B,
```math
\|H_A(u)-H_B(u)\|_2
=\max_{\|v\|=1}|u_1\operatorname{Re}(v^*Ev)+u_2\operatorname{Im}(v^*Ev)|
\le |u|w(E).
```
Assume for contradiction $w(E)/\Delta\le100/221$. With $t=R|u|$, (2) bounds the integrand in (1) from below by $\cos(\min\{(200/221)t,\pi\})$.

## 3. One explicit disk profile and exact rational certificate

Let $\alpha=4/5$, $f(r)=1+\alpha(1-r^2)$ for $0\le r\le1$, and zero outside that radius. Put
```math
Z=\int_0^1 r f(r)^2\,dr
=\tfrac12+\tfrac\alpha2+\tfrac{\alpha^2}6=\tfrac{151}{150},
\qquad
\phi_R(s)=\frac{f(|s|/R)}{R\sqrt{2\pi Z}}.
```
Define $J_0(v)=(2\pi)^{-1}\int_0^{2\pi}\cos(v\cos\theta)d\theta$ and
```math
G(t)=\int_0^1 r f(r)J_0(tr)\,dr.
```
Direct polar coordinates give $\widehat\phi_R(u)= R G(R|u|)/\sqrt{2\pi Z}$. Hence the normalized radial Fourier mass is exactly $tG(t)^2\,dt/Z$, integrating to one by Plancherel. This needs no numerical Bessel library or computation of a tail integral.

Set $c=200/221,\ T=33/10,\ m=11$. In particular $cT=660/221<3<\pi$. Over the entire half-line the angular lower bound is at least -1. On $[0,T]$ it is exactly $\cos(ct)$, so by (1),(2)
```math
0\ge -1+\frac1Z\int_0^T tG(t)^2(1+\cos(ct))\,dt. \tag{3}
```
We certify that the right hand side is **strictly positive**.

Write the following polynomials in $t^2$:
```math
P(t)=\sum_{j=0}^m p_j t^{2j},
\quad p_j=\frac{(-1)^j}{4^j(j!)^2}
\left[\frac1{2j+2}+\alpha\left(\frac1{2j+2}-\frac1{2j+4}\right)\right],
```
```math
Q(t)=1+\sum_{j=0}^m\frac{(-1)^j c^{2j}t^{2j}}{(2j)!}.
```
Indeed the even cosine Taylor coefficients averaged over the angle have moments
$(2\pi)^{-1}\int_0^{2\pi}\cos^{2j}\theta\,d\theta=\binom{2j}{j}/4^j$; this yields P after integrating $r^{2j+1}f(r)$. Taylor's theorem for cosine through degree $2m+1$ gives the uniform bound
```math
|P(t)-G(t)|\le E_0=\frac{7}{10}\frac{T^{2m+2}}{(2m+2)!}
\quad(0\le t\le T),
```
using $\int_0^1rf(r)dr=7/10$. Also |G|≤7/10 by the angular integral. The omitted cosine terms for Q form an alternating decreasing tail starting with a positive term (m odd, ct<3), hence $Q\le1+\cos(ct)$. We do not need Q or P to be nonnegative. Since $P^2\ge0$ and $0\le1+\cos(ct)\le2$,
```math
G^2(1+\cos(ct))\ge P^2Q-2 E_0(7/5+E_0).
```
Everything in the following certificate is rational:
```math
L=\int_0^T tP(t)^2 Q(t)\,dt
-T^2E_0(7/5+E_0)
> Z+\frac1{1000}. \tag{4}
```
The included verifier calculates the polynomial integral by exact coefficient convolution and monomial integration. It uses only Python integer/rational arithmetic, and separately expands the same polynomial product directly. It also checks the moment identity and the antiderivatives for f. No floating Bessel values, quadrature, or estimated sign decision are used in (4). The margin in (4) makes (3) impossible, proving the theorem.

The logical distinction is essential: the Hall vector is shared by the actual two normal spectral subspaces, so two compactly supported **vector** functions really have zero overlap. An arbitrary rectangular inverse Sylvester equation need not supply such a common vector. Therefore the proof makes no claim to shrink the historical Fourier inverse-equation norm constant.

## 4. General separated-subspace version and finite matching implications

The proof of Sections 1–3 did not use the dimension count after obtaining x. More generally, if spectral subspaces of two normal matrices have cross-label separation at least Δ>0 and $w(A-B)\le100\Delta/221$, their intersection is zero. This applies to any finite portions of orthonormal eigenbases, with repeated labels counted. It also gives matching immediately through Hall. For an actual finite matrix pair, the value $d_\infty$ is attained because permutations form a finite set.

One may combine the new bound with any valid smaller finite-order bound, e.g. the 2026 truncated singular-value bound, without claiming their proof or stronger constant for those specific orders. Only a universal upper improvement is proved here, not the exact value of SP-07.

