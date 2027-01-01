# The sharp near-conformal Pavlović exponent and an extremal stationary-strip principle

**Scope.** Pure complex and harmonic analysis. For a finite distortion \(K\ge1\), let \(\mathcal H_K\) be the class of orientation-preserving harmonic \(K\)-quasiconformal homeomorphisms of the open unit disk onto planar domains. The distortion is at most \(K\). Put
\[
 p_0(K)=\sup\{p>0:\ \mathcal H_K\subset h^p\},
 \qquad k=\frac{K-1}{K+1}.
\]
There are no restrictions on boundary regularity, the image domain or the analytic dilatation beyond those specified.

**Theorem.** For every \(K>1\),
\[
 \frac1{2K}<p_0(K)<\frac12.
\]
At the conformal endpoint the first nonzero correction is exactly quadratic:
\[
 \boxed{\quad p_0(K)=\frac12-\frac12 k^2+o(k^2)\qquad(K\downarrow1).\quad}
\]
Moreover for every fixed \(K\ge1\) there is one map in \(\mathcal H_K\) whose logarithmic radial growth exponent exists and equals \(1/p_0(K)\). The full sharp exponent at a general fixed \(1<K<\infty\), and membership of the extremizer at \(p=p_0(K)\), are not determined here.

The new upper bound on the growth exponent holds uniformly over the entire class, not only spiral or regularly varying maps. The method is a stationary long-strip limit and an exact coercive inequality on its linearization. We also obtain a characterization of the reciprocal Hardy exponent as the largest attainable mean logarithmic growth of a stationary law on the normalized punctured-plane harmonic embeddings.

## 1. Prior theorem and distinction

Pavlović asked for the sharp exponent in his book (2014, Problem 10.2, p.315). The direct current paper S. Das, [arXiv:2610.07770v1](https://arxiv.org/pdf/2610.07770), §1.2 pp.2–3 and Proposition 2.2 pp.5–6, explicitly records the unrestricted problem as open:
\(1/(2K)\le p_0(K)\le1/(2+\delta(k))<1/2\), with his explicitly constructed harmonic logarithmic spiral giving \(\delta(k)=2k^2+O(k^3)\). The latter expansion appears at the end of Proposition 2.2. We use that prior construction as the lower bound on growth; the strict upper-side inequality \(p_0(K)<1/2\) is credited to Das, not claimed new.

J. Parashar, S. Ponnusamy and A. S. Kaliraj [arXiv:2608.28121v1](https://arxiv.org/pdf/2608.28121), §1.4 Problem 1 and Theorem 1/Remark 1, pp.8–10, give the sufficient exponent \(1/\alpha_K\) in terms of an undetermined second-coefficient order, and note improvement over \(1/(2K)\) for sufficiently large distortion. Z.-G. Wang et al. [arXiv:2405.19852](https://arxiv.org/abs/2405.19852) address the bounded-Schwarzian subclass. D. Zhong, [arXiv:2612.42600v1](https://arxiv.org/pdf/2612.42600), Dec26, proves the sharp second coefficient for general harmonic univalent maps, and the sharp cubic growth without a finite-\(K\) improvement; its scope is different.

The exact individual-map equivalence of Hardy membership with radial maximum growth integrability is the theorem of K. Astala and P. Koskela, *\(H^p\)-theory for quasiconformal mappings*, Pure Appl. Math. Q. 7 (2011), 19–50, Theorems 3.2–3.3 pp.24–26, [direct publisher PDF](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806164736783888385-1806164736783885-c3b832b8c736d616d6aae604ff9c7fc6.pdf). Its Theorem 3.3 is used below for every individual member of our harmonic subclass. We do not claim novelty for this equivalence. Targeted current primary searches (including December 2026) found no same-scope sharp near-conformal asymptotic or stationary variational result; this is a new candidate subject to independent review.

## 2. A stationary law at the largest growth exponent

Write \(I=(-\pi/2,\pi/2)\), \(S=\{w=s+it:s\in\mathbb R,t\in I\}\). Let \(\mathcal F_K\) consist of all harmonic orientation-preserving \(K\)-QC embeddings \(F:S\to\mathbb C\setminus\{0\}\) with \(F(0)=1\). Adjoin the constant 1, and give the space the compact-open topology. Every planar disk \(K\)-QC homeomorphism omits a finite value (otherwise its conformal target type would be the whole plane, impossible by quasiconformal invariance of the infinite annular modulus at infinity). After subtracting such a value, dividing by the value at zero, and using the conformal map \(w\mapsto\tanh(w/2)\) to the disk, it gives a member of this class. Disk pre-rotations give all radial directions. Conversely any nonconstant member gives a disk map under the inverse change of coordinates.

We use the classical elementary QC distortion bound
\[
 |\log|F(s)||\le2K|s|+C_K\qquad(s\in\mathbb R),                         \tag{1}
\]
and its uniform bound on compact subsets of \(S\). To recall the normalization: factor the QC disk map as \(f\circ g\), with \(g\) a \(K\)-QC disk self-homeomorphism fixing zero, \(f\) conformal and \(f(0)=1\), omitting zero. The Koebe quarter and growth theorems give \(|f'(0)|\le4\) and \(|f(\zeta)|\le1+4|\zeta|/(1-|\zeta|)^2\); the usual QC (Mori) boundary distortion estimate \(1-|g(z)|\ge c_K(1-|z|)^K\) gives the upper bound. Apply it also to the nonvanishing QC reciprocal \(1/F\) for the lower bound. On \(w=s\), \(1-|\tanh(s/2)|\) is comparable to \(e^{-|s|}\). The constants are uniform for \(K\) in a compact interval. These are standard QC distortion facts and not new estimates. The compact bounds and harmonic interior estimates imply local \(C^\infty\)-compactness. A limit still has value 1 at zero and no zeros. If a sequence of harmonic embeddings has nonconstant limit, write \(F_w=H'\), \(F_{\bar w}=\overline{G'}\) on the simply connected strip. Hurwitz and \(|G'|\le k|H'|\) imply \(H'\) of the limit never vanishes (if identically zero the limit is constant). Thus the limit is a local orientation-preserving diffeomorphism. It is injective: distinct preimages of the same value would give disjoint compact disks on which that value has nonzero winding number around each image boundary, persisting under uniform convergence; each approximating embedding would then have both preimages. The only possible constant limit is 1. This proves compactness of the adjoined class.

Translations and rescalings
\[
 T_xF(w)=F(w+x)/F(x),\qquad x\in\mathbb R
\]
form a continuous action on this compact class. For \(R\ge0\), define \(M_K(R)=\max_F\log|F(R)|\). It is subadditive because \(T_RF\) is in the class, and (1) bounds it locally. Hence
\[
 a=a(K)=\lim_{R\to\infty}\frac{M_K(R)}R=\inf_{R>0}\frac{M_K(R)}R,\qquad
 2\le a\le2K.                                                        \tag{2}
\]
For completeness, split \(R\) into intervals of any fixed length \(\ell>0\) and a bounded remainder to get the upper limit \(\le M_K(\ell)/\ell\). The lower bound 2 follows from the conformal embedding \(F(w)=e^{2w}\) of the strip. For every \(\varepsilon>0\) the same partition argument gives \(M_K(s)\le(a+\varepsilon)s+C_\varepsilon\) for all \(s\ge0\); consequently \(M_K(s)\le as+o(R)\) **uniformly** over \(0\le s\le R\) as \(R\to\infty\).

Take an actual maximizer \(F_R\) at \(R\). It is nonconstant because \(M_K(R)\ge2R\). Let \(W=\log F=U+iV\), choosing a continuous branch on the simply connected strip with \(W(0)=0\). Its smooth derivatives are independent of this choice; \(W\) need not be holomorphic. For \(F_R\), \(U(s,0)\le M_K(s)\) and \(U(s,0)\ge U(R,0)-M_K(R-s)\), so
\[
 U(s,0)=as+o(R)\quad(0\le s\le R)
\]
uniformly. On any fixed \(|t|\le b<\pi/2\), translation and compact distortion bounds imply
\(|U(s,t)-U(s,0)|\le C_{b,K}\). Since \(F_R\) is injective, \(\exp\) is injective on the image of its logarithm; each vertical section of that image has Lebesgue measure at most \(2\pi\) (split the section into translates of an interval of length \(2\pi\)). Thus, by ordinary change of variables, the log-image area satisfies
\[
 \int_0^R\int_{-b}^b J_W(s,t)\,dt\,ds \le 2\pi(aR+o(R)).              \tag{3}
\]
Here \(J_W\) is the nonnegative Jacobian of the log map. Importantly, the coefficient is \(a\), not the crude \(2K\), and no regularity or periodicity of the extremizer was assumed.

Let \(\nu\) be a weak limit of the probability measures \(R^{-1}\int_0^R\delta_{T_sF_R}\,ds\) on the compact class. These are mathematical averaged laws, not an actual random algorithm. The resulting law is \(T_x\)-invariant for every real \(x\), by the vanishing endpoint fraction of the interval average. Denote its expectations by \(\mathbb E\). Derivatives are continuous and uniformly bounded on compact sub-strips, so by integrating \(U_s\) and taking the limit,
\[
 \mathbb E U_s(it)=a\quad(t\in I),\qquad
 \int_I\mathbb E J_W(it)\,dt\le2\pi a.                                \tag{4}
\]
For the last inequality use (3) on each interior strip, then monotone convergence. Stationarity gives the same moments at every \(s\).

The exact Hardy threshold is \(p_0(K)=1/a(K)\). First, the uniform growth envelope (2) transfers to every disk direction under the omitted-point normalization, giving \(M(r,f)=O_{f,K,\varepsilon}((1-r)^{-a-\varepsilon})\) for every \(\varepsilon>0\). The quoted Astala–Koskela Theorem 3.3, \(\int_0^1M(r,f)^p\,dr<\infty\) iff \(f\in H^p\), proves \(p_0(K)\ge1/a\). Conversely, the bounded continuous observable \(G(F)=\log|F(1)|\) has \(\mathbb E G=a\) by (4). The pointwise ergodic theorem for the measure-preserving \(T_1\) gives a limit of \(n^{-1}\sum_{j=0}^{n-1}G(T_jF)=U(n,0)/n\) almost surely with mean \(a\). By the uniform envelope this limit is at most \(a\), hence equals \(a\) almost surely. The maps are then nonconstant. By the local uniform modulus ratio bound under translations, the limit also holds along all real \(s\to+\infty\). Under \(r=\tanh(s/2)\), this one map has logarithmic radial exponent \(a\). Its integral of \(M(r,f)^p\) diverges for \(p>1/a\), again by Theorem 3.3. All normalization changes preserve Hardy membership. This proves both the threshold identity and the asserted existence of a single map realizing its logarithmic growth exponent. For any stationary law on this class its mean \(U_s\) is at most \(a\) by integrating and using the envelope; thus the mean \(a\) law above is a genuine maximizer even without an ergodicity assumption.

## 3. Strict all-distortion inequality

Let \(A=W_w=F_w/F\), \(B=W_{\bar w}=F_{\bar w}/F\), \(D=W_s=A+B\). The elementary pointwise relations are
\[
 |B|\le k|A|,\qquad J_W=|A|^2-|B|^2\ge |D|^2/K.                    \tag{5}
\]
Suppose \(K>1\) and \(a=2K\). Combining (4), (5) and the real-part mean in (4), the integral of each nonnegative deficit in
\[
 2\pi a\ \ge\ \int_I\mathbb E J_W\ \ge\ K^{-1}\int_I\mathbb E|D|^2
       \ \ge\ \pi a^2/K=2\pi a
\]
vanishes. Thus \(W_s=a=2K\) and \(|W_s|^2=KJ_W\) almost surely for almost every \(t\), and by stationarity and continuity almost surely everywhere. The real Jacobian matrix of a QC log map has largest singular value squared at most \(KJ_W\). Equality along the real unit vector forces its two coordinate derivatives to be orthogonal: equivalently, the quadratic form \(|DW(e_s+\lambda e_t)|^2\le KJ_W(1+\lambda^2)\) for each real \(\lambda\), with equality at zero, forces the linear term to vanish. Consequently \(W_t=i a/K=i2\), using positivity of orientation. Then \(F=e^{2K s+2it}\) (normalization at zero) would be harmonic, whereas its Laplacian is \(4(K^2-1)F\ne0\). Contradiction. So \(a(K)<2K\); Das's spiral gives \(a(K)>2\). The identity in §2 proves the strict claims for every \(K>1\).

## 4. Exact nonlinear area reduction near \(k=0\)

In this section and the next, \(\nu=\nu_K\) is one maximizing stationary law constructed in §2; it may vary with \(k\). Write
\[
 X=D-a,\qquad Z=A-a=X-B,\qquad
 \|E\|^2=\int_I \mathbb E |E(it)|^2\,dt .
\]
By (4), \(\mathbb E\Re X=0\) pointwise in \(t\). Harmonicity, not merely quasiconformality, gives
\[
 A_{\bar w}=B_w=-AB.                                                 \tag{6}
\]
From (5), (4) and \(|B|\le k|D|/(1-k)\) we have \(\|D\|\le C\), \(\|B\|\le Ck\) for \(0<k\le1/4\), with absolute constants. Put \(\beta(t)=\mathbb E B(it)\), \(f(t)=\mathbb E[Z(it)B(it)]\). Stationarity gives \(\mathbb E B_s=0\), since interior derivatives are bounded. Equation (6) therefore gives
\[
 \beta'=-2ia\beta-2if,\qquad
 \|f\|_{L^1(I)}\le \|Z\|\|B\|\le Ck\|X\|+Ck^2.                    \tag{7}
\]
Furthermore \(\beta\in W^{1,1}(I)\) by this equation, its \(L^2\)-bound, and integrability of \(f\). From the preliminary bound \(\|X\|\le C\) we get \(\sup_I|\beta|\le Ck\), including its absolutely continuous endpoint values (one-dimensional Sobolev inequality).

Write \(l=-\pi/2\), \(h=\pi/2\). Solving (7) and integrating in \(t\) gives the **exact** identity
\[
 \int_I\beta(t)\,dt
 =\beta(l)\frac{1-e^{-2ia\pi}}{2ia}
  +\frac1a\int_I\bigl(e^{-2ia(h-t)}-1\bigr)f(t)\,dt.                \tag{8}
\]
On the other hand
\(J_W=|D|^2-2\Re(D\overline B)\), so the area inequality (4) reads
\[
 \pi a(a-2)+\|X\|^2\ \le\
  2a\Re\int_I\beta+2\Re\int_I\mathbb E[X\overline B].                \tag{9}
\]
Using (8), \(|1-e^{-2ia\pi}|\le2\pi|a-2|\), \(a\ge2\), bounded \(a\le2K\), and (7), the right side is at most
\(Ck(a-2)+Ck\|X\|+Ck^2\).
For sufficiently small \(k\), absorb the first term into the left and complete the square in \(\|X\|\). This yields the uniform bounds
\[
 a-2=O(k^2),\qquad\|X\|=O(k),\qquad\|Z\|=O(k).                     \tag{10}
\]
In particular \(\|f\|_{1}=O(k^2)\), so the endpoint term of (8) times \(2a\) is \(O(k^3)\) by (10), and replacing \(a\) by \(2\) in the exponent inside its integral introduces \(O(k^4)\). Since \(e^{-4i(h-t)}=e^{4it}\), we have
\[
 2a\Re\int_I\beta=2\Re\int_I(e^{4it}-1)\mathbb E[Z B]+O(k^3).
\]
Using \(2\Re(X\overline B)-|X|^2=|B|^2-|Z|^2\) to rewrite (9) now gives
\[
 \pi a(a-2)\ \le\ \|B\|^2-\|Z\|^2
             +2\Re\int_I(e^{4it}-1)\mathbb E[ZB]\,dt+O(k^3).        \tag{11}
\]

## 5. A stationary linear-strip inequality

Here the probability law is translation-invariant on entire smooth pairs of scalar complex fields \(z,b\) on \(S\), with finite \(\int_I\mathbb E(|z|^2+|b|^2)\). Assume the linear equations
\[
 z_s+i z_t=-4b,\qquad b_s-i b_t=-4b.                                \tag{12}
\]
Then
\[
 2\Re\int_I (e^{4it}-1)\mathbb E[z b]\,dt\le
 \int_I\mathbb E|z|^2\,dt.                                          \tag{13}
\]
The following proof works without periodicity or pointwise growth assumptions. It is a scalar mathematical translation theorem, not a numerical Fourier algorithm.

On the probability of these fields, translations in \(s\) act as a strongly continuous unitary group on the complex \(L^2\) space; strong continuity follows on bounded continuous cylinder functions and then by density. Write the group as \(e^{isP}\) with self-adjoint generator \(P\), by Stone's theorem. Let \(C\) be complex conjugation on this Hilbert space, and use an inner product linear in its first argument. Then \(CPC=-P\). The random variables \(b(it),z(it)\), as functions of \(t\), are \(L^2\)-valued for almost every \(t\) and satisfy (12) distributionally in \(t\) with \(s\) differentiation equal to the generator \(iP\). To justify this interpretation, test against temporally smoothed random variables \(\int \chi(s)e^{isP}g\,ds\) and compactly supported smooth \(t\)-tests, using stationarity, Fubini, and the differential equations of the smooth fields. These smoothed vectors are a generator core; equivalently the complete identities can be checked after smearing both fields in \(s\).

Apply a common symmetric bounded spectral cutoff \(\mathbf 1_{[-M,M]}(P)\) to both fields. It commutes with the equations and conjugation, and its generator is now bounded. The resulting \(t\)-ODE has absolutely continuous (in fact smooth) solutions in \(L^2\), and the cutoff can be removed at the end by strong convergence integrated over \(I\). Put
\[
 S_0(x)=\frac{-2i}{x-2i},\qquad D_0(x)=\int_I e^{2xt}\,dt
            =\frac{\sinh(\pi x)}x
\]
with \(D_0(0)=\pi\); \(D_0\) is positive and even. Solving (12), with \(u,v\) in the cutoff Hilbert space,
\[
 b(t)=e^{t(P-4i)}v,\qquad z(t)=e^{-tP}u-S_0(P)b(t).                 \tag{14}
\]
Indeed \(b_t=(P-4i)b\); \(z_t+Pz=4ib\), and \(-S_0(P)(2P-4i)=4i\). Orthogonality in the integration over \(I\) (the cross term has factor \(e^{4it}\), of zero integral) gives
\[
 \|z\|^2=\|D_0(P)^{1/2}u\|_{L^2(\nu)}^2+
          \|D_0(P)^{1/2}S_0(P)v\|_{L^2(\nu)}^2.                    \tag{15}
\]
The term \(\mathbb E[S_0(P)b(t)\,b(t)]\) is \(e^{-8it}\) times a constant, because conjugation changes \(P\) to \(-P\). Its contribution against \(e^{4it}-1\) integrates to zero. The remaining cross term in (13) is
\[
 \begin{split}
 \int_I(e^{4it}-1)\mathbb E[(e^{-tP}u)b(t)]\,dt
   &=\left\langle\int_I(1-e^{-4it})e^{-2tP}\,dt\ u,Cv\right\rangle\\
   &=\langle D_0(P)\overline{S_0}(P)u,Cv\rangle.                    \tag{16}
 \end{split}
\]
The scalar integral in the last step is literal:
\(\int_I e^{-2xt-4it}\,dt=\sinh(\pi x)/(x+2i)\) for \(x\ne0\), also for \(x=0\) by continuity. Since \(\overline{S_0}(x)=1-x/(x+2i)\), it proves (16). Cauchy–Schwarz bounds (16) in modulus by the product of the two norms in (15): commuting \(D_0^{1/2}\) and \(S_0\), use \(CPC=-P\) and the evenness of both \(D_0\) and \(|S_0|\) to identify
\(\|D_0(P)^{1/2}S_0(P)Cv\|=\|D_0(P)^{1/2}S_0(P)v\|\).
Twice this product is at most the sum of squares. That gives (13) after removing the cutoff by \(L^2(I\times\nu)\) convergence. The explicit two-term squared norm, not a heuristic sign or an assumed diagonal optimal field, is essential.

## 6. Passage to the first-order law and sharp constant

We detail the compactness step to ensure that arbitrary real-axis variation and the strip edges do not invalidate (13). Let \(k_j\downarrow0\) be a sequence attaining the limsup of \((a-2)/k^2\), bounded by (10). Rescale the random derivative fields on the corresponding stationary laws:
\(b_j=B/k\), \(z_j=Z/k\). Their integrated second moments on \(I\) are uniformly bounded. They are stationary under the plain translations of the strip, since division of the original map by \(F(s)\) cancels in its logarithmic derivatives. On every compact sub-strip, \(F,1/F\) and all their derivatives have uniform bounds by §2 and harmonic interior estimates (for \(1/F\), differentiate its reciprocal of a nonzero bounded-below smooth map). As \(F_{\bar w}/k\) is antiholomorphic and bounded locally by \(|F_w|\), all derivatives of \(b_j\) are uniformly bounded on compact subsets. Next,
\[
 (z_j)_s+i(z_j)_t=-2A b_j,\qquad
 (b_j)_s-i(b_j)_t=-2A b_j.                                          \tag{17}
\]
All derivatives of the first forcing on compact subsets are uniformly bounded, including high derivatives, because \(A=F_w/F\) is likewise uniformly bounded with all derivatives there. An elementary interior elliptic estimate for \(\partial_{\bar w}\), or for its Laplacian obtained by applying \(\partial_w\), bounds the \(C^m\) norm of \(z_j\) on a compact rectangle by a constant times \(1+\|z_j\|_{L^2}\) on a slightly larger interior rectangle. The expectation of the square of this latter local \(L^2\)-norm is uniformly bounded, by translation invariance and (10). The usual Markov inequality and diagonal Arzelà–Ascoli hence give tightness of the joint laws of \((z_j,b_j)\) in \(C^1_{\rm loc}\), and indeed in \(C^m_{\rm loc}\) for each fixed \(m\).

Take a subsequential weak limit \((z,b)\). It is translation-invariant, and \(A=a+kz_j\to2\) locally in probability by \(a\to2\) and tightness. Passing (17) to the limit proves (12), and the pointwise inequality \(|b_j|\le |A|\) gives \(|b|\le2\) almost surely on the whole open strip. Integrated second moments of the limit are finite by nonnegativity and lower semicontinuity on nested compacts. Interior second moments of \(b_j\) converge by the locally uniform deterministic bound; bilinear moments of \(z_j b_j\) converge on every compact sub-strip by uniform integrability, since \(b_j\) is bounded there and the elliptic estimate gives a uniform local second moment of the sup norm of \(z_j\). These same local moment estimates justify distributional testing in §5 for this particular limit.

There is no loss through the strip boundaries in the positive or bilinear terms of the limit of (11). Indeed for every measurable \(E\subset I\),
\[
 \int_E\mathbb E |b_j|^2\le (1-k)^{-2}\int_E\mathbb E|D|^2
 \le C |E|+Ck^2,                                                     \tag{18}
\]
because \(\mathbb E\Re X=0\), \(D=a+X\), and \(\|X\|^2=O(k^2)\). Thus the outer tails \(|t|>\pi/2-\eta\) have vanishing \(b_j\) energy when first \(j\to\infty\) and then \(\eta\downarrow0\). Cauchy–Schwarz and the bounded total \(z_j\) energy give the same tightness for the \(z_j b_j\) cross terms. The **negative** \(z_j\) energy in (11) has the correct lower-semicontinuity direction when taking an upper limit. It needs no separate uniform integrability at the edges.

Divide (11) by \(k^2\), take the limsup and use these properties to find
\[
 \begin{split}
 2\pi\limsup_{k\downarrow0}\frac{a(K)-2}{k^2}
 &\le \|b\|^2-\|z\|^2+
       2\Re\int_I(e^{4it}-1)\mathbb E[z b]\,dt\\
 &\le \|b\|^2\le4\pi ,
 \end{split}
\]
by (13) and \(|b|\le2\). This proves the sharp coefficient upper bound 2. Das Proposition 2.2 gives an actual harmonic \(K\)-QC homeomorphism with radial growth exponent \(2+\delta(k)\) where \(\delta(k)=2k^2+O(k^3)\), so \(a(K)\ge2+2k^2+O(k^3)\). Thus \(a(K)=2+2k^2+o(k^2)\), and reciprocating using §2 gives the stated sharp Hardy exponent expansion.

## 7. Exact controls and limitations

The accompanying standard-library Python fixture is deterministic elementary rational-complex algebra only. It checks the scalar coefficient/phase, ODE, conjugation, orthogonality and two-term norm inequality in §§4–5 at many exact rational frequencies and coefficient labels; the hyperbolic integral factor is kept symbolic and positive throughout. A finite fixture is not a proof of the stationary or analytic compactness arguments; those are the complete continuous mathematics in §§2–6. The prior spiral construction and the individual-map Hardy characterization are credited and not numerically resimulated. No actual model training, sampling implementation, numerical projection, performance or hardware claim.

Future flagship: determine the exact full function \(a(K)\). The above method does not show that general maximizing laws reduce to logarithmic spirals at a fixed nonzero distortion.
