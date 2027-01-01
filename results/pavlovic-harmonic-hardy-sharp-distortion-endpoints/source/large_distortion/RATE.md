# The sharp large-\(K\) approach rate

**Integrated successor to ADDENDUM.md, preserved literally.** This final strengthening changes the last lower-bound conclusion of that text to a matching logarithmic rate, without changing its complete transition construction or its upper bound. Combine with the earlier immutable near-conformal manuscript f6abd950…f593 after independent review. This is the new authoritative addenda packet; preserve the -2047 packet unchanged.

For the sharp growth exponent \(a(K)=1/p_0(K)\), the result is
\[
  \boxed{\quad \frac52-a(K)=\Theta(1/\log K),\qquad
     p_0(K)-\frac25=\Theta(1/\log K)\quad(K\to\infty).\quad}
\]
The lower bound on the deficit is the hyperbolic transport proof in ADDENDUM §A (using Zhong's Dec26 preprint eq.(3) as cited); the matching upper bound on the deficit is a quantitative version of the new transition periodization in ADDENDUM §§B–D. It is not inferred solely from the nonquantitative fixed-parameter proof. Together with the already frozen near-conformal expansion \(p_0(K)=1/2-k^2/2+o(k^2)\), this gives the sharp order at both endpoints, and the large-\(K\) limiting constant \(2/5\). No exact leading constant for the logarithmic deficit, intermediate-\(K\) formula, or practical claim is made.

## 1. Uniform robust transition on a slightly wider strip

Fix the parameters \(\alpha,c,\mu,\lambda,\eta\) of ADDENDUM §§B–C, with the boundary cusp removed by the common factor \(\psi_\eta\), all independent of \(\epsilon\). In particular \(\alpha,c\) can be the explicit rational parameters of PARAMETERS.md; \(\lambda\) their specified algebraic root, and \(\eta>0\) then sufficiently small. Take the strict transition exponents as there:
\[
 a=5/2-\epsilon,\ \tau=1-\epsilon,\ p=3-3\epsilon/2,\ m=2-\epsilon/2.
\]
Let \(b_\epsilon=\pi/2+\epsilon/10\). For all sufficiently small \(\epsilon>0\),
\[
  \tau b_\epsilon<\pi/2,\quad \pi<p b_\epsilon<3\pi/2,\quad
  \pi/2<m b_\epsilon<\pi.                                          \tag{R1}
\]
In fact the first margin is \(\pi/2-\tau b_\epsilon=(\pi/2-1/10)\epsilon+\epsilon^2/10\ge \epsilon\); the latter upper margins similarly follow by expanding.

The robust transition (22) is actually injective on the wider closed sector \(|\arg z|\le b_\epsilon,\ z\ne0\), with nonzero Jacobian across finite boundary points, and omits zero there. We justify this stronger domain carefully. All analytic factors except the explicit powers are nonzero and analytic on a fixed slightly wider sector than the original closed half-plane; near infinity and zero this follows from their nonzero leading factors, and on an intermediate compact annulus by continuity from their nonvanishing on the closed half-plane. The derivative ratio in (22) is \((z/(1+\alpha z)^2)^\tau\), whose argument on this wider sector is bounded in modulus by \(\tau|\arg z|\): for any \(|\arg z|<\pi\), the argument of \(1+\alpha z\) lies between 0 and \(\arg z\). Thus (R1) gives positive Jacobian even on its boundary.

The boundary monotonicities \(X_+\) and \(Y_-\) strictly decreasing, \(Y_+\) having one simple zero with positive sign before and negative after, \(X_-\to+\infty\), and the strict gap
\(X_+(r_Y)<\inf X_-\) extend to this widened sector by the same uniform perturbation argument in §C. For precision, the compact-interval strict inequalities at the fixed \(\eta>0\), \(\epsilon=0\) are continuous at the moving angle \(b_\epsilon\). At the ends the derivative expansions are the same two-term expansions with the ray factors \(e^{ip b_\epsilon},e^{im b_\epsilon}\) and their negatives. At zero the signs \(\cos(p b_\epsilon)<0,\sin(m b_\epsilon)>0\) give the correct strict leading signs for upper \(X_+'\), lower \(Y_-'\) and upper \(Y_+'\); at infinity the common phase \(i\) gives \(-\sin(m b_\epsilon)<0,\cos(p b_\epsilon)<0\) for the corresponding upper real and both imaginary derivatives, plus the opposite positive lower real derivative. The next coefficients had strict reinforcing signs at the unperturbed angle and still do by continuity. Uniform derivative expansions with remainder one order smaller than these next terms justify the signs all the way to both ends even as the leading coefficients tend to zero. Consequently the minimum of \(X_-\) lies in a fixed compact interval, the finite simple zero \(r_Y\) persists with its strict gap (no further zeros, using the end signs), and the boundary curves again form a Jordan curve through zero and infinity.

Properness at infinity is immediate from the leading two coordinate profiles: \(\sin(mt),\cos(pt)\) have no common zero for \(|t|\le b_\epsilon\) by (R1); at zero the map tends to zero. The same zero-locus argument of §B applies: near zero \(Y=0\) has exactly the central arc because \(m b_\epsilon<\pi\), near infinity exactly the two arcs at angles \(\pm\pi/(2p)\) because \(p b_\epsilon<3\pi/2\) and \(p b_\epsilon>\pi\). Their \(X\) signs as in §C, with the unique finite upper-boundary \(Y=0\) endpoint negative, and no interior critical point of \(Y\), show the real interval \((X_+(r_Y),0)\) is omitted. The same boundary degree argument gives global injectivity and avoidance of its boundary curve in the interior, hence zero is omitted throughout all finite points. The wider strip version \(w=\log z\) is therefore available.

## 2. A uniform local separation estimate for the wider transition

Use the normalized transition primitives in the \(w\) variable
\[
 H_*'(w)=e^{aw+u(w)+r(w)},\quad
 G_*'(w)=e^{aw+u(w)-r(w)},\qquad
 r(w)=\tau w/2-\tau\ell(w),
\]
with notation \(u,\ell\) and primitive normalization of ADDENDUM §D. This differs by the common positive normalization \(P_0(0)\) from (22), and hence has the widened-domain univalence just proved. For any real \(s\) take the positive coordinate scales
\(A_*(s)=|H_*'(s)|,\ B_*(s)=|G_*'(s)|\), and define the normalized transition \(\mathcal T_s(w)=\Re H_*(w)/A_*(s)+i\Im G_*(w)/B_*(s)\), with **unshifted** argument \(w\).

There are absolute-for-this-fixed-transition constants \(c_1,C_1>0\), independent of sufficiently small \(\epsilon\), of real \(s\) and \(|t|\le b_\epsilon\), such that
\[
 c_1\le |H_*'(s+it)|/A_*(s),\ |G_*'(s+it)|/B_*(s)\le C_1
\]
(the double inequalities apply to each ratio), and the analogous scaled second derivatives are bounded by \(C_1\) on a neighborhood \(|\Re w-s|\le1,\ |\Im w|\le b_\epsilon\). Indeed \(u'\) is bounded on a fixed wider strip, as is \(\ell'\), directly from the analytic nonzero functions and their exponential-tail derivatives in §D; \(a,\tau\) are bounded. Integrate the log derivative over a bounded horizontal/vertical displacement, then differentiate the exponentials to obtain these estimates. Consequently the largest singular value of the real derivative of \(\mathcal T_s\) is at most \(C_2\), and the smallest at least \(c_2\epsilon\) throughout that rectangle: its real Jacobian equals
\[
 |H_*'(w)/A_*(s)|\,|G_*'(w)/B_*(s)|
       \cos(\arg(H_*'(w)/G_*'(w))),
\]
and the argument bound \(|\arg(H_*'/G_*')|\le\tau b_\epsilon\le\pi/2-\epsilon\) yields Jacobian at least \(c\epsilon\) by (R1). Use the product of the two singular values equals the Jacobian. No matrix approximation or numerical calculation is involved; this is the usual two-dimensional differential estimate.

For a point \(w_0=s+it\) in the original closed strip, choose a fixed constant \(\gamma>0\) sufficiently small so the Euclidean disk \(|w-w_0|\le \gamma\epsilon\) lies strictly inside the widened strip, and the derivative variation there is bounded by \(c_2\epsilon/4\) by the uniform second derivative bound. Let \(M=D\mathcal T_s(w_0)\), so \(\|M^{-1}\|\le1/(c_2\epsilon)\). Then
\[
  M^{-1}(\mathcal T_s(w_0+h)-\mathcal T_s(w_0))=h+E(h),
  \quad |E(h)|\le |h|/4,\quad \|DE\|\le1/4 .
\]
The normalized image of the disk contains the Euclidean disk of radius \(c_3\epsilon^2\) about \(\mathcal T_s(w_0)\), for a constant \(c_3>0\): the near-identity map above contains the disk of radius \(\gamma\epsilon/2\) by elementary degree or the inverse function contraction estimate, then use the smallest singular value of \(M\). Since the transition is globally injective on the widened strip and omits zero, two consequences are
\[
 |\mathcal T_s(w_0)|\ge c_3\epsilon^2,\qquad
 |\mathcal T_s(w_1)-\mathcal T_s(w_0)|\ge c_3\epsilon^2
       \quad(w_1\in\overline S,\ |w_1-w_0|\ge\gamma\epsilon).          \tag{R2}
\]
For the second, the image of \(w_1\) is outside the image of the open source disk. These estimates are uniform **for all real positions**, even as the two primitive coordinate sizes become very disparate or the sources approach the original strip boundary. This eliminates the degenerating-limit issue if the plateau exponents approach the Koebe values.

## 3. Uniform exponential approximation of the periodic product

Use the product (23) of ADDENDUM with \(\epsilon=1/L\) for all sufficiently large real \(L\). The functions \(u,\ell\), their asymptotic constants and common \(C>0\) do not depend on \(\epsilon\); \(\tau,a\) remain in fixed compact intervals. In particular every exponential-tail estimate in (26), its versions on larger windows, and every derivative amplitude control of (27),(28) is uniform for this choice. We make the required larger-window comparison explicit.

Write \(c_L=\tau(L/4+\log\alpha/2)\). On the entire window \(|\Re w|\le 7L/8\) in the fixed slightly wider strip, the \(n\ne0\) terms in (23) are bounded in sum by \(C_4 e^{-L/8}\), using their exponential tails and the geometric series from farther transitions; the same bounds hold for their first two analytic derivatives. Thus \(e^{-c_L}H_L'(w)\) and \(e^{c_L}G_L'(w)\) agree with \(H_*'(w),G_*'(w)\) respectively to relative error \(O(e^{-L/8})\) on that window; differentiation yields analogous absolute error bounded by that factor times the corresponding real-coordinate amplitude. For \(s\) in this window the scaled product real amplitudes and the transition real amplitudes are uniformly comparable.

For \(s\in[-3L/4,3L/4]\), this comparison also holds for primitives with error \(O(e^{-\xi L})\) **relative to their respective real-coordinate amplitudes at \(s\)** for an absolute \(\xi>0\) depending only on the fixed transition. To see it, split each horizontal integral for the primitives at \(-7L/8\). The integrals from there to \(s\) have comparison error \(O(e^{-L/8})\) times the real amplitudes at \(s\), because the transition amplitudes grow uniformly at least \(c_0>0\) exponentially up to fixed multiplicative loss: its log amplitude is \(as+\Re u(s)\pm r(s)\), \(u\) is bounded on reals, and \(|r'|\le\tau/2\). The earlier tails below \(-7L/8\) of both products and transition are bounded by a constant times their corresponding amplitudes at the split point, by (27) or that same transition estimate. These latter amplitudes, after the fixed \(e^{\mp c_L}\) scaling, are comparable to the transition amplitudes at the split point, which are \(O(e^{-c_0 L/8})\) relative to those at \(s\). This proves the claimed error with \(\xi=\min(1,c_0)/8\), uniformly for the original strips and their enlarged neighborhoods \(|t|\le b_\epsilon\). For derivatives no tail estimate is needed. In particular
\[
 \begin{split}
 \widehat F_L(w)&=e^{-c_L}\Re H_L(w)+i e^{c_L}\Im G_L(w),\\
 |\widehat F_L(s+it)-T_*(s+it)|_{\text{coordinate scales at }s}
     &\le C_5 e^{-\xi L}\qquad(|s|\le3L/4),                         \tag{R3}
 \end{split}
\]
with the same inequality for real first derivatives on bounded neighborhoods, using the corresponding scales at center \(s\). Here \(|x+iy|_{\text{scales at }s}=|x/A_*(s)+iy/B_*(s)|\).

For clarity the product estimate (27) also has uniform constants for this \(\epsilon=1/L\): \(|R_L'|\le\tau/2\), \(U_L\) differs from its fixed linear-period steps by a uniformly bounded function by the uniform exponential sum tails, and \(a-\tau/2=m>1\). Hence for either product amplitude and \(s_2\ge s_1\) it gives \(D_L(s_1)/D_L(s_2)\le C_6e^{-c_0(s_2-s_1)}\); (28) bounds the primitive by its real-coordinate amplitude. The same two amplitude inequalities hold for the transition, as just shown.

## 4. Quantitative global injectivity and growth

For \(s\in[-L/2,L/2]\), (R2),(R3) show that the norm of the product image normalized by its own positive coordinate amplitudes at \(s\) is at least \(c_7\epsilon^2\) for all \(|t|\le\pi/2\) and large \(L\), since \(e^{-\xi L}=o(\epsilon^2)\) at \(\epsilon=1/L\). The same holds for all real \(s\) by (25): a period shift multiplies both coordinate derivative magnitudes by the same positive \(Ce^{aL}\), interchanges them, and rotates the normalized map by a positive quarter turn. Thus zero is omitted in the entire closed strip.

Suppose two distinct source points \(w_j=s_j+it_j\) in the closed strip have equal product image, \(s_1\le s_2\). Normalize by the later product coordinate amplitudes. The earlier product value has norm at most \(C_8e^{-c_0(s_2-s_1)}\) by (27),(28), whereas the later normalized value has norm at least \(c_7\epsilon^2\). Therefore
\[
 s_2-s_1\le C_9\log(1/\epsilon)+C_{10}.
\]
Translate by an integer multiple of \(L\), preserving equality of images by (25), so that the later \(s_2\in[-L/2,L/2]\). Since \(\epsilon=1/L\), both points then lie in \([-3L/4,3L/4]\) for large \(L\).

Compare the globally rescaled product \(\widehat F_L\) with the transition \(T_*\) there, in positive coordinate scales at \(s_2\). The error bound (R3) at the earlier point holds in this same normalization with at most a fixed multiplicative loss, since each earlier transition coordinate amplitude is at most a constant times its later amplitude. Equality of the product images would therefore imply
\[
  |\mathcal T_{s_2}(w_1)-\mathcal T_{s_2}(w_2)|\le C_{11}e^{-\xi L}.
\]
If \(|w_1-w_2|\ge\gamma\epsilon\), (R2) contradicts this for large \(L\). If the two points lie within \(\gamma\epsilon\), the transition derivative estimate on the disk of that radius from §2 and the uniform derivative comparison (R3) imply local injectivity of the normalized product on this disk: compose its real derivatives with the inverse of the transition derivative at \(w_2\), bounded by \(C/\epsilon\), and all resulting derivatives deviate from identity by less than \(1/2\) for large \(L\), because the original transition disk bound was \(1/4\). Integrate along the straight segment to eliminate the alleged equality. The derivative comparison holds on the disk since it is in the widened strip and enlarged fundamental window. Contradiction in both cases. This proves actual global injectivity for every sufficiently large \(L\) with the **varying** exponent parameter \(\epsilon=1/L\).

We bound its finite maximal dilatation quantitatively. The ratio \(R=H_L'/G_L'=e^{2 R_L(w)}\) satisfies \(e^{-L/2-C_{12}}\le |R|\le e^{L/2+C_{12}}\) uniformly on the original strip: use (26) with \(|s|\le L/2\), \(\tau\le1\), the elementary tails of \(\ell\), and then the antiperiod identity (24). The imaginary phase bound in §D gives \(|\arg R|\le\tau\pi/2\), so \(\Re R\ge c\epsilon |R|\). The harmonic dilatation \(q_{\rm harm}=(R-1)/(R+1)\) thus satisfies
\[
 1-|q_{\rm harm}|^2=\frac{4\Re R}{|1+R|^2}\ge c_{13}\epsilon e^{-L/2}.
\]
It follows from \(K=(1+|q_{\rm harm}|)^2/(1-|q_{\rm harm}|^2)\) (pointwise, then take supremum) that its maximal distortion \(K_L\le C_{14}L e^{L/2}\le e^L\) for all sufficiently large \(L\).

The exact growth exponent from (25) is
\[
 a+\frac{\log C}{L}=\frac52-\frac{1-\log C}{L}
\]
for the fixed \(C>0\) from \(P_0(\infty)/P_0(0)=i C\). With the explicit small \(c,\mu\) and sufficiently small \(\eta\) we have \(C=\sqrt{\eta^2+\lambda^2}\,\mu/(\alpha g_0(0))<1\). For any sufficiently large \(K\), choose the real period length \(L=\log K\); the proof above holds for all sufficiently large real \(L\) and guarantees \(K_L\le K\). Thus this actual finite-\(K\) harmonic embedding, after the conformal disk change, gives
\[
    a(K)\ge\frac52-\frac{1-\log C}{\log K}.
\]
Combined with the explicit hyperbolic upper of ADDENDUM §A, this proves the sharp logarithmic order. Reciprocation yields
\(p_0(K)-2/5=((5/2)-a(K))/((5/2)a(K))\); since \(2\le a(K)\le5/2\), it has the same exact order. All prior \(K\downarrow1\) results survive unchanged. This now is the full sharp two-endpoint theorem; exact interior \(K\) values and logarithmic leading constant remain open.
