# Large-distortion end of Pavlović's problem: exact limit 2/5

**New integrated successor addendum, not standalone release.** This text adds a full large-distortion theorem to the immutable earlier Mac source f6abd9503864c170b6a284edad2b1f7beabd9afc7486dbb8981912835c45f593 (stationary strong near-conformal theorem, 159,823 controls). Combine both sources only after independent review. No hardware or practical model claim.

For \(\mathcal H_K,p_0(K),k,a(K)\) as in the earlier source, using the theorem and quantitative inequality (3) of Zhong's recent [arXiv:2612.42600v1](https://arxiv.org/pdf/2612.42600) as stated and proved there, we establish
\[
  \boxed{\quad \lim_{K\to\infty}p_0(K)=\frac25,\qquad
  a(K)\le \frac52-\frac1{160(1+\log K)}\quad(K>1).\quad}
\]
The lower construction below of \(a(K)\) arbitrarily close to \(5/2\) for some finite \(K\) does not use Zhong; that recent result is an explicit dependency of the upper. This determines **both endpoint asymptotics** of Pavlović's open function when combined with the earlier source, plus a quantitative strict bound at each finite distortion. The sharp leading approach rate to \(2/5\) and full intermediate \(K\) values are not determined. No quantitative upper bound on the construction's required \(K\) as its growth exponent approaches \(5/2\) is asserted.

Current primary: Pavlović problem and Das [2610.07770v1](https://arxiv.org/pdf/2610.07770) §1.2/Prop.2.2 explicitly unresolved; PPK [2608.28121v1](https://arxiv.org/pdf/2608.28121) Theorem1, Remark1 insufficient coefficient-order bound; Zhong Dec26 Theorem1.1 and eq.(3) sharp *normalized* individual second coefficient, does not construct finite-K maps attaining the largest Jacobian growth. Targeted current searches for sharp large-\(K\) limit/2/5 and same-scope construction found no direct prior. All priority needs independent gate.

## A. Quantitative upper via hyperbolic transport of analytic dilatation

Use a strip embedding \(F=H+\overline G\), with analytic \(H,G\) and \(q=G'/H'\), \(|q|\le k\). Here primes in this section are strip derivatives. At real \(s\), put \(\theta(s)=\arg H'(s)\), continuously chosen, and
\[
 P(s)=(\log J_F)_w(s)=H''/H'-\overline q\,q'/(1-|q|^2).
\]
Normalize at \(s\) by precomposition \(w=s+\log((1+z)/(1-z))\), disk derivative 2 at zero, followed by output affine subtraction of \(\overline{q(s)}\) times the conjugate map and division by \(2H'(s)(1-|q(s)|^2)\). The resulting disk map has \(a_2=P(s)\) and
\[
 2b_2=V(s)=\frac{2 e^{2i\theta(s)}q'(s)}{1-|q(s)|^2}.
\]
Indeed the second analytic coefficient of normalized disk map is half the derivative of its log Jacobian (the transformed dilatation is zero at 0); the analytic coordinate change contributes a factor 2 and zero second derivative at zero. Its normalized dilatation is
\(e^{2i\theta(s)}(q(w)-q(s))/(1-\overline{q(s)}q(w))\), yielding the second expression. Zhong eq.(3) gives \(2\Re P+|1-V|^2/10\le5\); his bound \(|P|\le5/2\) holds as well. If \(e(s)=5/2-\Re P(s)\), then \(|V-1|^2\le20e\) and \(|\Im P|^2\le5e\).

Use the curvature \(-1\) Poincaré disk metric \(2|dq|/(1-|q|^2)\). The curve \(q(s)\) remains in the ball of radius \(R=2\operatorname{artanh}k=\log K\) about 0. Take the unit tangent frame \(v\) in Euclidean direction \(e^{-2i\theta}\); with its positive quarter turn \(Jv\), the actual hyperbolic coordinate velocity equals \(uv+w_1Jv\) with \(u=\Re V,w_1=\Im V\). The Levi-Civita angular connection in the disk gives the covariant rotation coefficient of \(v\)
\[
 \kappa=-2\theta'+\frac{2\Im(\overline q q')}{1-|q|^2}=-2\Im P.
\]
For clarity, this connection formula follows from the conformal metric factor \(2/(1-|q|^2)\): the angular change of an orthonormal frame of Euclidean angle \(\phi\) is \(\phi'+2\Im(\overline q q')/(1-|q|^2)\). Hence
\[
 (u-1)^2+w_1^2+\kappa^2\le40 e.
\]
Write \(r=d_{\mathbb H}(0,q),x=\langle\nabla r,v\rangle,y=\langle\nabla r,Jv\rangle\) for \(r>0\), \(M=r\coth r\). Consider the smooth potential \(\Phi=\langle\nabla(r^2/2),v\rangle=r x\), satisfying \(|\Phi|\le R\). In geodesic polar coordinates the Hessian of \(r^2/2\) is \(dr\otimes dr+M(g-dr\otimes dr)\). Differentiating \(\Phi\) along the curve yields
\[
 \Phi'=u(x^2+My^2)+w_1(1-M)xy+\kappa r y.
\]
This holds by smooth limit at \(r=0\). Since \(1\le M\le1+r\le1+R\) and \(r^2/M\le r\le R\), use the elementary inequalities
\(|u-1|\le1/4+(u-1)^2\),
\(M|y||w_1|\le My^2/4+Mw_1^2\), and
\(r|y||\kappa|\le My^2/4+(r^2/M)\kappa^2\).
They yield
\[
 \Phi'\ge \tfrac14-(1+R)[(u-1)^2+w_1^2+\kappa^2]\ge \tfrac14-40(1+R)e.
\]
Integration over \(0\le s\le T\) gives \(\int e\ge(T/4-2R)/[40(1+R)]\). Therefore \(\partial_s\log J_F=2\Re P=5-2e\) integrates to
\[
 \log J_F(T)\le \log J_F(0)+[5-1/(80(1+R))]T+R/[10(1+R)].
\]
Finite distortion gives \(|H'|^2\le J_F/(1-k^2)\), and \(|F_s|\le (1+k)|H'|\). Integrating this bound along the real axis proves growth exponent at most \(5/2-1/[160(1+R)]\), uniformly for the normalized punctured-plane embeddings of the previous source, because the initial derivative is locally uniformly bounded for fixed \(K\) by that source's distortion/compactness proof. This proves the claimed all-\(K\) upper. The elementary use of Zhong only as a pointwise Jacobian bound gives \(5/2\); the new hyperbolic transport argument gives a logarithmic strict separation.

## B. A transition map exchanging the quadratic and cubic Koebe regimes

The key to the lower construction is an actual univalent harmonic map of the half-plane, not merely a locally sense-preserving one. We write harmonic maps in this section as \(T=\Re H+i\Im G\) for analytic primitives \(H,G\); their Jacobian is \(\Re(H'\overline{G'})\). Primes are now half-plane \(z\) derivatives. The usual analytic and coanalytic derivatives are \((H'+G')/2\) and \((H'-G')/2\).

Let \(\alpha>0,c>0\), \(\mu=c\alpha/4\), and use
\[
 g_0(z)=(1+z)^{-2}+c(1+z)^{-1}+\mu,\qquad
 h_0(z)=g_0(z)/(1+\alpha z)^2.
\]
The functions are analytic and nonzero on the closed right half-plane: for \(z=x+iy\), \(x\ge0,y\ne0\), the imaginary parts of the two reciprocal terms in \(g_0\) have sign \(-y\), while on the real ray \(g_0\) is positive. For \(\lambda>0\) to be chosen, let
\[
 H'(z)=z^2(1+i\lambda z)h_0(z),\qquad
 G'(z)=z(1+i\lambda z)g_0(z),\qquad H(0)=G(0)=0.                  \tag{19}
\]
The ratio \(H'/G'=z/(1+\alpha z)^2\) has strictly positive real part in the open half-plane: \(\arg(1+\alpha z)\) lies between 0 and \(\arg z\), so the ratio's argument is within \((-\pi/2,\pi/2)\). It also has positive real part on either finite imaginary ray \(z=\pm ir\), \(r>0\), directly from the real part \(2\alpha r^2/(1+\alpha^2 r^2)^2\). The derivatives have no common or individual zero in the interior. This proves local orientation-preserving injectivity.

Write \(X_\pm(r)=\Re H(\pm ir)\), \(Y_\pm(r)=\Im G(\pm ir)\), \(r>0\). Direct differentiation gives
\[
 \begin{split}
 X_\pm'&=r^2(1\mp\lambda r)\Im h_0(ir),\\
 Y_+'&=-r(1-\lambda r)\Im g_0(ir),\qquad
 Y_-'=r(1+\lambda r)\Im g_0(ir).
 \end{split}                                                       \tag{20}
\]
With \(x=r^2\), \(\Im h_0(ir)/r\) has the sign of the polynomial
\[
 P(x)=-[2+c(1+x)](1-\alpha^2x)
      -2\alpha[1-x+c(1+x)+\mu(1+x)^2].
\]
Its constant coefficient is negative, leading coefficient \(c\alpha^2-2\alpha\mu=c\alpha^2/2>0\). It has exactly one positive root, simple. Choose \(r_c\) as its positive-root square root, and \(\lambda=1/r_c\). Then \(X_+\) is strictly decreasing (isolated stationary point at \(r_c\)), \(X_-\) decreases then increases, with minimum at \(r_c\); \(Y_-<0\) strictly decreases, and \(Y_+\) increases from 0 to a positive maximum at \(r_c\) then decreases to \(-\infty\), with a single simple positive zero \(r_Y>r_c\). The latter tail follows also from the large-\(z\) expansion below.

We claim the parameters can ensure
\[
 X_+(r_Y)<X_-(r_c).                                                 \tag{21}
\]
First temporarily put \(c=\mu=0\). Then \(r_c=\alpha^{-1/2}\), \(\lambda=\sqrt\alpha\), and
\[
 Y_+(r)=\int_0^r\frac{2t^2}{(1+t^2)^2}(1-\sqrt\alpha t)\,dt .
\]
At \(r=1/\alpha\) this tends to \(\pi/2>0\) as \(\alpha\downarrow0\), since the negative correction is \(O(\sqrt\alpha\log(1/\alpha))\). Moreover
\[
 f(r)=r^2\Im h_0(ir)
 =\frac{2(1+\alpha)r^3(\alpha r^2-1)}
 {(1+r^2)^2(1+\alpha^2r^2)^2}.
\]
On \(1/(2\alpha)\le r\le1/\alpha\), for small enough \(\alpha\), \(f(r)\ge c_*>0\) for some absolute \(c_*\), and \(1-\sqrt\alpha r\le-c_{**}/\sqrt\alpha\); the range has length \(1/(2\alpha)\). By monotonicity of \(X_+\) (20), \(X_+(1/\alpha)\le-c_{***}\alpha^{-3/2}\). On \(0\le r\le r_c\), \(|f(r)|\le C r^3/(1+r^2)^2\) and \(1+\sqrt\alpha r\le2\); hence \(|X_-(r_c)|\le C\log(1/\alpha)+C\). Choose and fix \(\alpha\) small so \(Y_+(1/\alpha)>0\) and \(X_+(1/\alpha)<X_-(r_c)\). Then choose fixed \(c>0\) sufficiently small, \(\mu=c\alpha/4\). By the explicit polynomial and continuity of its simple positive root at \(c=0\), both strict inequalities persist. Thus \(r_Y>1/\alpha\), and monotonic \(X_+\) proves (21).

The upper and lower boundary curves of \(T\) are now simple and disjoint except their two ends at 0 and infinity. Indeed the upper \(X_+\) is strictly decreasing, lower \(Y_-\) strictly decreasing. Upper \(Y_+>0\) before \(r_Y\), and after \(r_Y\) its \(X_+\) lies strictly below the minimum of the entire lower \(X_-\) by (21); lower \(Y_-\) is always negative. This gives global boundary separation without assuming radial monotonicity.

At zero \(H(z)=g_0(0)z^3/3+O(z^4)\), \(G(z)=g_0(0)z^2/2+O(z^3)\); the primitives extend there and \(T\to0\) uniformly on the closed half-plane. At infinity,
\[
 G=i\lambda\mu z^3/3+(\mu+i\lambda c)z^2/2+O(z),\qquad
 H=i\lambda\mu z^2/(2\alpha^2)+[\mu+i\lambda(c-2\mu/\alpha)]z/\alpha^2
       +O(\log |z|).
\]
These expansions, including angular derivative estimates, hold uniformly on the closed half-plane. The positive \(c-2\mu/\alpha=c/2\) is important: \(T\to\infty\) uniformly as \(|z|\to\infty\). Away from imaginary rays the leading real/imaginary profiles \(-\sin(2\arg z),\cos(3\arg z)\) never simultaneously vanish. Near the upper (lower) ray, the leading real quadratic term and the subleading real linear term are both negative (positive) for angles sufficiently close to that ray, so the real component there has magnitude bounded below by a positive constant times \(|z|\) for large \(|z|\). This also proves the claimed boundary ends.

We must still establish interior injectivity, since a local diffeomorphism with simple boundary through infinity need not be injective (e.g. \(z^3\) on the right half-plane). Consider the level set \(Y=\Im G=0\). As \(G'\ne0\) in the interior, its components are smooth nonbranching curves. At zero its leading term is \(g_0(0)|z|^2\sin(2\arg z)/2\); there is one zero arc with angle near 0 and no extra near either imaginary ray. To justify the latter assertion, \(g_0'(0)=-2-c<0\) is the real coefficient controlling the cubic correction of \(G\); on the upper (lower) imaginary ray its contribution to \(Y\) is strictly positive (negative). The sign agrees with the leading term just inside either ray, and the remaining uniform terms are lower order. Along the central zero arc \(X=\Re H>0\) near zero. At infinity the leading term of \(Y\) is \(\lambda\mu |z|^3\cos(3\arg z)/3\): precisely two regular zero arcs approach angles \(\pm\pi/6\). No extra zero survives near \(\pm\pi/2\): the leading cubic cosine has negative sign just inside either endpoint and the subleading common term \(-\lambda c |z|^2/2\) at the endpoints reinforces it. The uniform angular derivative expansions and the implicit function theorem give exactly one root near each simple leading root on every sufficiently large semicircle (and the analogous near-zero root). Along the infinity arcs \(X\to-\infty\) at \(+\pi/6\), \(X\to+\infty\) at \(-\pi/6\), from the leading quadratic real component. On finite imaginary boundary points there is exactly one zero \(ir_Y\), simple, with \(X_+(r_Y)<0\).

A regular harmonic zero curve cannot be closed (maximum principle), intersect another (nonzero derivative), or accumulate additional components in a compact interior region (locally a single regular arc through any zero, finite cover). At the boundary the finite zero is regular, and the two small/large semicircle counts just proved account for all ideal ends. Thus the four ends give two arcs. Along each arc \(X\) is strictly monotone, by \(J_T>0\), since \(\nabla Y\ne0\). The arc starting at 0, with \(X>0\) initially, can end neither at \(ir_Y\) (negative \(X\)) nor at the negative-\(X\) infinity end. It ends at the positive infinity end. The other arc connects \(ir_Y\) to the negative infinity end. Consequently the nonempty real interval \((X_+(r_Y),0)\) is omitted by \(T\).

Compactifying the closed half-plane to a disk and target to the sphere, the boundary image is the Jordan curve established above and \(T\) is continuous including both ideal ends. Finite preimages of any point off this curve form a compact subset of the interior, hence are finitely many by local diffeomorphism. The multiplicity is constant on each of the two complementary components. The two counts differ by 1: take a transversal across a finite regular point of the boundary curve at which \(T\) extends locally as a diffeomorphism through the source boundary (any finite boundary point avoiding the isolated derivative zero and ideal ends). Compactness, uniqueness of its boundary preimage and the stable other local interior preimages imply that exactly one preimage enters or exits along the transversal. The omitted real interval lies off the curve except its endpoints and witnesses one component count zero, so the other component has count one. Nor can an interior point map to the boundary curve, by local openness and the zero-count side. This proves actual global injectivity of (19) and its simple boundary property.

## C. Robust transition profiles with distortion margin

We need ordinary local diffeomorphisms through all finite strip-boundary points to concatenate these maps. We remove the single derivative zero of (19) and lower the powers slightly, preserving the global above proof.

First replace \(1+i\lambda z\) in both derivatives by
\[
 \psi_\eta(z)=[1+(\eta+i\lambda)z]\,
      \exp(i\vartheta_\eta z/(1+z)),\qquad
 \eta>0,\quad\vartheta_\eta=\pi/2-\arg(\eta+i\lambda).
\]
This is nonzero on the closed half-plane and has the same positive real leading constant at zero and purely positive imaginary coefficient of \(z\) at infinity. We claim the strict boundary signs, gap, unique finite \(Y_+\) zero and ideal-end zero arc counts of §B persist for small enough \(\eta>0\). Here are the details where plain compact convergence would not suffice.

The only finite zero of the former \(X_+'\) away from zero/infinity is the quadratic zero at \(r_c\), because the polynomial root in (20) is simple and the linear factor changes sign at the same point. At \(r_c\), \(\psi_0(ir_c)=0\), and the derivative of \(X_+'\) in \(\eta\) at zero is \(r_c^3\Re h_0(ir_c)<0\): the imaginary part there vanishes and its argument, the negative argument of \(g_0\) minus \(2\arg(1+i\alpha r_c)\), is strictly between \(-2\pi,0\), hence \(-\pi\). The phase exponential does not contribute to this first variation at this zero. By continuity the first \(\eta\)-derivative is negative on a fixed neighborhood of \(r_c\), and the original \(X_+'\le0\) there; thus it is now strictly negative. Elsewhere on each compact interval it remains negative. The lower \(Y_-'\) sign was strict everywhere. Near zero, the leading powers have vanishing indicated boundary projections, but the next real Taylor coefficients of \(H',G'\) controlling \(X_+',Y_-'\) were strictly negative by (20) and \(\Im h_0,\Im g_0<0\) near zero; these coefficient signs persist. At infinity, the leading coefficients of both derivatives remain positive imaginary in the corresponding degrees; the subleading projected coefficients have strictly correct signs by the positive \(\lambda c\) and \(\lambda(c-2\mu/\alpha)\) in §B, hence they persist, including the negative derivative of \(X_+\) and \(Y_-\) at large radius and eventual positive \(X_-\). These finite-degree asymptotic expansions with uniform errors in a small compact parameter range control the two tails. The unique simple finite zero of \(Y_+\), its signs near zero and infinity, and the strict gap (21) persist by compact convergence plus these tails. The ideal-end arc counts are unchanged by the same uniform angular expansions, because the reinforcing next coefficients have the same strict signs. Thus the proof of §B applies to the perturbed map.

Now fix such an \(\eta>0\) and write
\[
 P_0(z)=\psi_\eta(z)g_0(z)/(1+\alpha z),\qquad
 a=5/2-\epsilon,\ \tau=1-\epsilon,\ p=a+\tau/2,\ m=a-\tau/2 ,
\]
where \(\epsilon>0\) is sufficiently small, so \(2<p<3,1<m<2\). Replace the derivatives by
\[
 H'(z)=z^{p-1}P_0(z)(1+\alpha z)^{-\tau},\qquad
 G'(z)=z^{m-1}P_0(z)(1+\alpha z)^\tau.                               \tag{22}
\]
Use the usual analytic powers on the half-plane. The ratio is precisely
\((z/(1+\alpha z)^2)^\tau\), so the positive Jacobian now also holds on each finite boundary point other than zero, and locally beyond it. The two real-coordinate exponents at zero are \(p,m\) with common phase 0, and at infinity \(m,p\) with common phase \(\pi/2\). The upper \(X_+\) and lower \(Y_-\) profiles remain strictly decreasing, lower \(X_-\to+\infty\), upper \(Y_+\) is positive near zero and negative at infinity with one simple finite zero, and gap (21) persists. To verify that these signs and the gap are uniform under this power perturbation, use compact convergence for any compact interval away from the zero of \(Y_+\) (near that zero the derivative is nonzero). At each open end, the formerly vanishing leading boundary coefficients acquire a sign **agreeing with** their strict next coefficient: specifically \(\cos(p\pi/2)<0,\ \sin(m\pi/2)>0\) at zero, and the common phase \(i\) at infinity gives \(-\sin(m\pi/2)<0,\ \cos(p\pi/2)<0\). The next coefficients in the boundary derivative expansions retain their strict sign by continuity in the exponents. The tails of these expansions are uniformly one order smaller than the next term for \(\epsilon\) in a sufficiently small compact interval, so they give the required signs even as the leading coefficient vanishes at \(\epsilon=0\). This handles the endpoints of the perturbed derivative signs and the uniform confinement of the minimum of \(X_-\). The signs near each end of \(Y_+\), and compact simplicity of its former finite zero, show precisely one finite positive zero. The compact gap then follows. This argument uses derivatives of asymptotic expansions, so no integrating a nearly resonant exponent or uniform logarithmic remainder issue arises. For values of the primitives at infinity, the leading \(z^m,z^p\) expansions follow by integrating, with remainder of lower order (the exponents now fixed). Their asymptotic real profiles never simultaneously vanish on the closed angular interval: \(\sin(mt)\) has only the zero \(t=0\) there and \(\cos(pt)\) is nonzero at zero. Thus uniform properness at infinity is immediate. At zero, the leading sine and cosine similarly have no simultaneous zero, and the map tends 0.

The level \(Y=0\) has one central arc at zero (since \(\sin(mt)\) has no other zero on the closed angles), two arcs at infinity at \(\pm\pi/(2p)\) (since \(\cos(pt)\) has precisely those two zeros), and the simple upper finite boundary zero. Along the central arc \(X>0\); along the infinity arcs \(X\) has negative/positive sign respectively, tending to signed infinity, because \(0<m\pi/(2p)<\pi/2\). Exactly the omitted-interval argument and degree proof of §B imply actual global and closed-boundary injectivity of (22). The derivatives have no zero at all finite nonzero boundary points, so the transition extends locally diffeomorphically past them. It omits zero including on both finite boundary rays.

### D. Periodizing the robust profiles: arbitrary finite K growth approaching 5/2

Fix the parameters of one robust transition (22), hence \(a,\tau\). All constants in this construction may depend on these fixed parameters; this is why we claim only a sharp limit with no rate in the lower direction. Write \(w=s+it\), \(z=e^w\), and define
\[
 u(w)=\log(P_0(e^w)/P_0(0)),\quad \ell(w)=\log(1+\alpha e^w).
\]
Branches are normalized from the real negative end. Both are analytic on a strip slightly wider than the closed \(S\): \(P_0\) is nonzero on the closed half-plane, its finite zeros and singularities lie strictly outside it, and its limiting constants are nonzero. The elementary asymptotics are
\[
 u(w)=O(e^s)\ (s\to-\infty),\quad u(w)=u_*+O(e^{-s})\ (s\to\infty),
 \quad u_*=\log C+i\pi/2,\ C>0;
\]
\(\ell(w)=O(e^s)\) at the negative end and \(w+\log\alpha+O(e^{-s})\) at the positive end. All error estimates, including local derivatives, are uniform on the slightly wider strip. There is no winding ambiguity in \(u_*\): along positive real \(z\), \(g_0\) and denominator are positive, and the phase of \(\psi_\eta\) continuously increases from 0 to \(\pi/2\).

For period length \(L>0\) construct the explicitly convergent analytic sums
\[
 \begin{split}
 U_L(w)&=\sum_{n\in\mathbb Z}\left[u(w-nL)-u_*{\bf1}_{n<0}\right],\\
 S_L(w)&=\sum_{n\in\mathbb Z}(-1)^n
 \left[\ell(w-nL)-{\bf1}_{n<0}(w-nL+\log\alpha)\right],\\
 R_L(w)&=\tau w/2-\tau S_L(w)+\tau(L/4+\log\alpha/2).
 \end{split}                                                       \tag{23}
\]
The uniform exponential tails prove locally normal convergence, and termwise ordinary analytic differentiation. Reindexing with \(n-1\) gives
\[
 U_L(w+L)=U_L(w)+u_*,\quad S_L(w+L)=-S_L(w)+(w+L+\log\alpha),
 \quad R_L(w+L)=-R_L(w).                                            \tag{24}
\]
Define nonvanishing analytic strip derivatives (now primes are \(w\) derivatives)
\[
 H_L'(w)=e^{aw+U_L(w)+R_L(w)},\qquad
 G_L'(w)=e^{aw+U_L(w)-R_L(w)}.
\]
Choose primitives vanishing as \(s\to-\infty\), integrating horizontally from that end. This is possible by (24) for all sufficiently large \(L\) with \(C e^{aL}>1\), and the uniform derivative-tail estimates below. Let \(F_L=\Re H_L+i\Im G_L\). The exact identities (24) imply
\[
 H_L(w+L)=iC e^{aL}G_L(w),\quad G_L(w+L)=iC e^{aL}H_L(w),\quad
 F_L(w+L)=iC e^{aL}F_L(w).                                         \tag{25}
\]

We show strict local orientation preservation and a finite uniform distortion for each such \(L\). The derivative ratio is \(H_L'/G_L'=e^{2R_L}\). For \(0\le t\le\pi/2\), the sequence \(\phi_n=\Im\ell(s+it-nL)\) is decreasing in \(n\), takes values between 0 and \(t\), and tends to \(t,0\) at the two ends. This follows directly by differentiating \(\arg(1+x e^{it})\) in real \(x>0\). The \(n<0\) alternating sum of \(\phi_n-t\) is between 0 and \(t-\phi_{-1}\), and the \(n\ge0\) alternating sum of \(\phi_n\) is between 0 and \(\phi_0\); use the elementary alternating-series interval bounds from the largest term at the joining end. Their sum lies in \([0,t]\), since \(\phi_{-1}\ge\phi_0\). Therefore
\[
 |2\Im R_L(s+it)|\le\tau |t|\le\tau\pi/2<\pi/2
\]
(the negative \(t\) follows by conjugation). By (24), \(\Re R_L\) is bounded on the whole closed strip for each fixed \(L\), hence the ratio takes values in a compact sector of the open right half-plane. For the harmonic map \(F_L=\Re H_L+i\Im G_L\), \(|F_{L,\bar w}|/|F_{L,w}|=|(H_L'-G_L')/(H_L'+G_L')|<1\) uniformly. Thus it is a local orientation-preserving diffeomorphism on the strip and through finite boundary neighborhoods, with a finite distortion bound if it is injective. The same alternating-series argument applied on real \(s\) to the logistic derivative \(\ell'(s-nL)\) gives \(|R_L'(s)|\le\tau/2\).

We now prove **global** injectivity for every sufficiently large \(L\). It does not merely follow from local orientation preservation.

On \(-L/2\le s\le L/2\) and a fixed strip a little wider than \(S\), the tails in (23) give uniformly, with analytic derivatives,
\[
 U_L(w)=u(w)+O(e^{-L/2}),\qquad
 R_L(w)=\tau w/2-\tau\ell(w)+\tau(L/4+\log\alpha/2)+O(e^{-L/2}).
                                                                    \tag{26}
\]
For large \(L\) the constants are independent of \(s\) in this fundamental interval, by the explicit exponential estimates. Define the positive real coordinate scales
\(A_L(s)=|H_L'(s)|,\ B_L(s)=|G_L'(s)|\).
From the boundedness of \(u\) and (24),(26), one has a uniform bound \(|\Re U_L(s+nL)-n\Re u_*|\le C_0\) for \(-L/2\le s\le L/2\), \(n\in\mathbb Z\). Combining this with \(|R_L'|\le\tau/2\), for \(s_2\ge s_1\) and either \(D_L=A_L\) or \(B_L\),
\[
 \log D_L(s_2)-\log D_L(s_1)
 \ge (a-\tau/2-|\Re u_*|/L)(s_2-s_1)-C_1
 \ \ge c_0(s_2-s_1)-C_1                                              \tag{27}
\]
with fixed \(c_0>0,C_1\) for sufficiently large \(L\). Here the possible difference of fundamental interval indices introduces at most one extra \(|\Re u_*|\). Also the \(s+it\) derivative magnitudes on a slightly wider strip are at most a fixed constant times the corresponding real scales, by (26), (24), and the uniform local derivative bounds of \(u,\ell\) (the real linear parts in \(aw,R_L\) are harmless). These facts imply convergence of the primitive integrals from \(-\infty\) and the uniform bounds
\[
 |H_L(s+it)|\le C_2 A_L(s),\qquad |G_L(s+it)|\le C_2 B_L(s),            \tag{28}
\]
using (27) to integrate exponential tails. They also show that all locally rescaled primitive limits computed from the derivatives below are their correct primitives vanishing at the negative real end: uniform exponential majorants permit dominated convergence on the ray of integration, including complex arguments in a fixed strip slightly wider than \(S\).

For real \(s_L\) in the fundamental interval, normalize the map on translated windows by separate positive scales in its coordinates:
\[
 \widetilde F_{L,s_L}(w)=
    \frac{\Re H_L(s_L+w)}{A_L(s_L)}
      +i\frac{\Im G_L(s_L+w)}{B_L(s_L)} .
                                                                    \tag{29}
\]
Along any sequence \(L\to\infty\) there is a subsequence on which these maps converge in \(C^1\) locally, including across finite strip boundaries, to one of the following actual univalent maps of the closed strip:
- If \(s_L\to s_0\in\mathbb R\), (26) gives the translated robust transition (22), composed with \(z=e^{s_0+w}\), and divided by its two real positive local derivative magnitudes. Indeed the fixed exponential factor in \(R_L\) cancels from each coordinate scale; \(e^{a w+u(w)\pm(\tau w/2-\tau\ell(w))}\) is the exact strip derivative from (22) divided by \(P_0(0)\).
- If \(s_L\to-\infty\), the local derivatives converge, after scale normalization, to \(e^{p w},e^{m w}\) respectively by the negative-end asymptotic of \(u,\ell\). The map is \(\Re(e^{p w}/p)+i\Im(e^{m w}/m)\).
- If \(s_L\to+\infty\), the positive-end asymptotic gives derivatives \(i e^{m w},i e^{p w}\); the limit is the positive quarter-turn of the preceding plateau map with interchanged coordinate scales.

For the last two cases, there is no adjacent-transition contribution: \(s_L\) is in \([-L/2,L/2]\), so all other transition tails in (26) vanish on each fixed window. The locally normalized primitive convergence, not just derivative convergence, follows from (27),(28) as explained above.

The two plateau maps are indeed injective on the closed strip, omit zero, and have nonzero Jacobian across finite boundary points. To see the first assertion for the first one, work on the half-plane \(z=e^w\): \(T=\Re(z^p/p)+i\Im(z^m/m)\). The ratio \(z^{p-m}\) has argument at most \(\tau\pi/2<\pi/2\), giving positive Jacobian up to finite boundary rays. Boundary upper/lower curves are simple, with common negative real sign and opposite imaginary signs, start at0, tend infinity; none contains0 at finite positive radius. The \(Y=0\) locus is the positive real ray (since \(1<m<2\)), whose \(X\) is positive. Hence the negative real interval is omitted, and the same Jordan degree argument as §B proves injectivity and avoidance of the boundary curve in the interior. The rotated variant inherits these properties. In the first local limit case the corresponding properties are exactly §C; all three maps are local diffeomorphisms through finite boundary points.

It follows that there is a constant \(d_0>0\) such that, for all sufficiently large \(L\), the norm of the real-coordinate normalized value at any \(s+it\), \(|t|\le\pi/2\), is at least \(d_0\):
\[
 \left|\frac{\Re H_L(s+it)}{A_L(s)}
  +i\frac{\Im G_L(s+it)}{B_L(s)}\right|\ge d_0.                     \tag{30}
\]
Otherwise reduce \(s\) to the fundamental interval by (25), which only rotates that normalized vector by a quarter-turn and interchanges its coordinate scales (and preserves norm), extract a subsequential limit from (29), and use compactness of the angular variable \(t\). The limit maps omit0 even on both finite boundary lines, contradiction.

Suppose now that global injectivity fails for an unbounded sequence of periods \(L\to\infty\), with distinct source points \(s_1+it_1,s_2+it_2\), \(s_1\le s_2\), having the same image in the closed strip. By (27),(28), if \(s_2-s_1\to\infty\) along a subsequence, the image of the earlier point divided in its real and imaginary components by \(A_L(s_2),B_L(s_2)\) tends to zero, while the later normalized image is bounded below by (30). Thus the horizontal separation is bounded. Use (25) to translate both source points by the same multiple of \(L\) (without changing image equality) so that \(s_2\) is in the fundamental interval. Normalize at \(s_2\) by (29). Extract a subsequence for the bounded difference \(s_1-s_2\) and the two angular coordinates, as well as a local limit from the three cases above. The limit is injective on the closed strip, so source point differences must tend to zero. But the limiting map has nonzero Jacobian at that common finite point, including if it lies on the boundary. Convergence locally in \(C^1\) on an open neighborhood of that point implies uniform local injectivity of the approximating maps there: compose the real derivatives by the inverse of the limiting derivative at the point, shrink to a small convex ball so their operator-norm deviation from identity is below \(1/2\), and integrate derivatives along the straight segment. Contradiction. Hence for all sufficiently large \(L\), \(F_L\) is an actual harmonic homeomorphism of the strip onto its image, with finite uniform quasiconformal distortion as shown above, and \(F_L\) never vanishes.

Finally, (25) and \(F_L(0)\ne0\) give the exact logarithmic radial growth exponent \(a+(\log C)/L\) along \(w=nL\). For all real \(s\to\infty\) the same limit holds by (25), since the continuous nonvanishing \(F_L(s)\) on one real period has modulus bounded above and below. Under the conformal map of the strip to the disk, this is a finite-\(K_L\) harmonic embedding with logarithmic radial exponent \(a+(\log C)/L\). By the individual-map Hardy characterization in the earlier proof, or directly its variational \(p_0(K)=1/a(K)\), the largest growth exponent at \(K_L\) is at least this. Choose \(\epsilon>0\) arbitrarily small in §C and then \(L\) arbitrarily large with injectivity proved. Since \(a=5/2-\epsilon\), the supremum over finite \(K\) of \(a(K)\) is at least \(5/2\). Its monotonicity and the upper in §A imply \(\lim_{K\to\infty} a(K)=5/2\), as claimed. We do not claim a matching rate for this approach or a formula for the intermediate distortion range.

**Verification status:** new large-end continuous proof prepared for hostile independent review. Supplementary deterministic exact scalar fixtures (to be attached) check polynomial signs, boundary derivative coefficients, potential and product shift identities; actual continuous global injectivity is the mathematical argument. No numerical experiment masquerades as a proof.
