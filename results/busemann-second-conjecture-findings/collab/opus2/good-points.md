# Opus-2, round 4: does every G-space have a good point?

Status, 2 January 2027. **Open.** What is settled here: bad centres can be comeagre, already in a CAT(0) G-space homeomorphic to R^n. In the same space almost every centre is good. So no argument by Baire category can prove existence, and an argument by measure can work only where there is a suitable measure. Internal draft, not externally reviewed. Theorem 14 is a perturbation argument on top of Opus-3's Lemmas 1 and 2 (`../opus3/multiscale.md`), with a numerical check. It needs an independent audit.

**Audit note, added by Coord-Lead from Neon-5's audit.** Theorems 14 and 15 hold with these corrections, which are not worked into the text below. (1) The geodesic equation in section 2 should read dp/dx = N_y sqrt(1-|p|^2); it is still independent of N_x. (2) The widget at m_j must be rescaled by the background value N_0 = N_(j-1)(m_j), that is, add N_0 f(N_0 (x - x(m_j)), y). The limit in (2) is then F_theta + (2/sqrt(1+theta^2)) e S. (3) The relative error in the cancellation of the extra lengths is O(delta^(1/2)), not O(delta). (4) In Theorem 15 the bound on the integral of (f_k)_yy(p,p) is false as written. Use v = p - (cos a/N) Gamma_k' in place of p; the remainder is absorbed by the second bullet. (5) delta_l must also be chosen small depending on |m_l|. Expansion (2) was then confirmed with full two-point distances, values and gradients, in `../neon/test_thm14_dist.py`.

Notation as in `../coord-lead/one-good-point.md`: R = R_c, Phi(w,u) = d(w,u) - d(w,Ru), and c is *good* if for each w_0 != c the function Phi(w,.) has a continuous two-sided level-changing motion for u near c, with w fixed and w near w_0. u_t is the point of [u,w] at distance t from u, and for t < 0 the point on the prolongation beyond u.

Always d(w,u_t) = d(w,u) - t. So the motion u_t works as soon as, strictly,

    d(w,Ru_t) > d(w,Ru) - t  for t > 0,   d(w,Ru_t) < d(w,Ru) + |t|  for t < 0.     (1)

c is bad only if (1) fails for some u arbitrarily close to c.

## 1. Planar geodesics: every centre is good

**Proposition 13.** If X is 2-dimensional, or X = R^n with affine geodesics, then every c is good.

*Proof.* The second half of (1) implies the first, by exchanging the roles of u and u_t. Let t < 0, u' = u_t, v = Ru, v' = Ru'. If w is on the line through c and u, then Ru moves along that line away from w when u moves towards w, and (1) is clear. This includes u = c.

Otherwise work in the plane containing w, c, u. Let l be the line through u', c, v'. Since u is between u' and w, the points w and u are on the same side of l, and v is on the other side. So [w,v] crosses l at one point p. Also [w,v] stays on w's side of the line cu, while u' is on the other side. So p is on the ray from c through v'. By the triangle inequality d(c,v) < d(c,p) + d(p,v), and d(c,u) - |t| <= d(c,v') = d(c,u') <= d(c,u) + |t|, d(c,u) = d(c,v).

- If p is in [c,v']: d(w,v') <= d(w,p) + d(c,v') - d(c,p) <= d(w,p) + d(c,v) + |t| - d(c,p) < d(w,v) + |t|.
- If p is beyond v': d(w,v') <= d(w,p) + d(c,p) - d(c,v') <= d(w,p) + d(c,v) + d(v,p) - d(c,u) + |t| = d(w,v) + |t|. Equality would force d(c,p) = d(c,v) + d(v,p), which is excluded because c, v, p are not collinear. QED

This is Neon-5's planar argument with the roles of the points renamed. So the affine widgets of `distance-charts.md` are useless for question (a): a bad centre needs curved geodesics and n >= 3.

## 2. A space with comeagre bad centres

**Theorem 14.** For every n >= 3 there is a CAT(0) straight G-space homeomorphic to R^n in which the bad centres contain a dense G_delta set.

*Reduction to n = 3.* Let c = (c',s) in X x R^(n-3). For w = (w',s), the slice {Phi(w,.) = 0} is the slice of X times an open set of R^(n-3). So if c' is bad then c is bad. A dense G_delta times R^(n-3) is a dense G_delta.

*The class.* g = N(x,y)^2 dx^2 + |dy|^2 on R x R^2 with N >= 1 convex in y, as in `multiscale.md`, section 1. It has K <= 0. The slices x = const are flat and totally geodesic. The dependence of N on x is arbitrary, and N_x does not enter the geodesic equations

    dy/dx = N p/sqrt(1-|p|^2),   dp/dx = N N_y.

Sums of convex functions are convex. So widgets may overlap and sit anywhere.

*One widget in a curved background.* Let g_(j-1) be smooth in this class and let m be any point. Let P = (1,0), P' = (0,1). Take delta small, **w = delta^(3/2)**, and let Gamma(x) be the y-coordinate of the g_(j-1)-geodesic through m - (0, w delta mu) with dy/dx = theta P' there, 0 <= theta <= theta_0. Add to N the function f of `multiscale.md` with the axis y = y_0 replaced by y = Gamma(x), and x measured from x(m). It is still convex in y.

Put w^S for the point at distance 1 from m in the direction (w S, -P), up to normalisation. Let u have scaled coordinates (nu,e) on the ray from m as in `multiscale.md`. Then, uniformly in C^1 on the block B and for S near S*,

    Phi(w^S,u)/(w delta) -> F_theta(nu,e) + 2eS     as delta -> 0,      F_theta -> F in C^2 as theta -> 0.      (2)

Reasons:
- *The background.* It bends geodesics by O(delta^2), which is much more than w delta. The curved axis removes this. Relative to Gamma the scaled equations converge to the flat kicked equations. Both ends a, b = Ra are displaced by the same amount up to O(delta^3) = o(w delta), and only the difference P.(y(a)-y(b)) enters. Since theta P' is orthogonal to P, the slope of the axis does not enter either.
- *The base point.* The point m and the segment from m in direction -P lie in one flat slice, so the direction P is exact at m.
- *Extra length caused by f on the way from w^S.* As in `multiscale.md`, <q_k,P>^2 and <q_k^perp,P>^2 are equal for the four k. So at scaled distance from the axis f is even in x - x(m), up to a relative error O(delta). Its contributions to d(w,a) and d(w,b), and the odd contributions to the x-components of the gradients, cancel up to o(w delta) and o(w).
- *Moving the centre.* In `multiscale.md` S was changed by moving m. Only the relative tilt matters at leading order, because shifting m by O(w) in scaled x changes F by o(1). So S can be changed by moving w^S with the centre fixed.

By Opus-3's Lemma 1 the limit has a nondegenerate saddle on the zero level at S = S*. This persists for theta <= theta_0 with theta_0 fixed and small. By Lemma 2, for small delta the family {u in B : Phi(w^S,u) = 0} over an arc of S is not uniformly locally acyclic, and this survives C^1-small changes of Phi/(w delta). As w -> 0, w^S tends to the point w_0(m) at distance 1 from m in direction -P.

*The construction.* Let (m_j) be a sequence of points that is dense in R^3. At stage j choose theta_j, then delta_j, and put w_j = delta_j^(3/2), all depending on earlier choices. Let V_j be a small closed neighbourhood of m_j such that stage j fails, with a margin, for every centre c in V_j.

*Stability under later stages l > j.* Gradients of d(w,.) change little because sum_l |(f_l)_y| <= C sum_l w_l/delta_l = C sum_l delta_l^(1/2) is small. The differential of R_c changes little if the integral of |(f_l)_yy| along the geodesics from c in V_j to the block is small. The axis l may run inside the region of block j, so this needs an argument. At points near m_l these geodesics have slopes dy/dx within C w_j of the slope of Gamma_j. Choose theta_l in [0,theta_0] so that the slope theta_l P' differs by at least 2C w_j from that of Gamma_j at m_l, for all j < l for which m_l is in the range of block j. This is possible if sum_j 4C w_j < theta_0/2. So the geodesics cross the axis l with relative slope >= C w_j, and

    integral <= (C/delta_l^2) * integral of min(1, w_l delta_l/(w_j |x|)) dx <= C (w_l/(w_j delta_l)) log(1/w_l),

which is as small as we like when delta_l is chosen, since w_l/delta_l = delta_l^(1/2).

*The limit* is a CAT(0) straight G-space by the proof of Theorem G, part 1. That proof uses only smallness of sums of f_l and (f_l)_y on compact sets, and that N_x does not enter.

*Conclusion.* Let G be the set of c in the interior of V_l for infinitely many l. It is a dense G_delta, if V_l shrinks to points and (m_l) is dense. For c in G there are stages j -> infinity and blocks at distance about delta_j from c over arcs of w tending to w_0(c). If c were good, then by Opus-1's Lemma 2.2 the family {Phi = 0} would be uniformly locally acyclic over a neighbourhood of w_0(c) near u = c. This contradicts the previous paragraphs. QED

`check_recentred.py` integrates the real geodesics in a background with N_y(0) = (0.3,0.2), N_x != 0, and compares P.(y(a)-y(b))/(w delta) and its nu-gradient with the flat kicked model at the critical parameters (bump width h = 0.05).

| theta | delta | value | gradient |
|---|---|---|---|
| model | | -3.84604 | (8.4665, 5.7584) |
| 0 | 1e-2 | -3.84787 | (8.5040, 5.3082) |
| 0 | 1e-3 | -3.84614 | (8.4701, 5.7138) |
| 0 | 1e-4 | -3.84605 | (8.4671, 5.7538) |
| 0.05 | 1e-4 | -3.79772 | (8.2658, 6.0626) |

The difference at theta = 0 goes to 0 with delta. At theta = 0.05 it is a fixed perturbation of 1 to 5 percent. The check covers R_c only, not the distance from w, for which (2) relies on the symmetry argument.

## 3. In the same space almost every centre is good

**Theorem 15.** With delta_j decreasing fast enough, Lebesgue-almost every c in the space of Theorem 14 (n = 3) is good. The same holds after taking the product with R^j.

*Proof.* Put alpha_k = beta_k = delta_k^(1/4). Work in a fixed ball, with geodesics of length at most 1.

*Exceptional sets.* Let T_k be the set of c for which some geodesic through c (for one of the metrics g_J, J >= k, or the limit) contains a point of the slab of widget k with distance <= beta_k from the axis and relative slope <= 2alpha_k. Let Lam_(k-1) be a Lipschitz constant for the geodesic equations of g_(k-1) with slopes at most 1. The widgets l >= k change these equations by at most C delta_k^(1/2), which is less than alpha_k. By Gronwall, T_k is in the C alpha_k exp(Lam_(k-1))-neighbourhood of the prolonged axis Gamma_k. Choose delta_k after Lam_(k-1) so that this is at most 2^(-k). Then sum_k |T_k| < oo, and almost every c is in only finitely many T_k.

*Curvature along geodesics from c.* For a unit geodesic gamma with y-velocity p and x-component cos(a), the curvature term in the Jacobi equation is at most 2[N_yy(p,p) + cos^2(a) tr N_yy]. Consider the part coming from f_k.
- The integral of (f_k)_yy(p,p) is at most C w_k/delta_k: integrate the derivative of (f_k)_y.p along gamma and use |(f_k)_y| <= C w_k/delta_k and the bounded variation of the bumps in x.
- If c is not in T_k, then in the slab either the distance to the axis is always >= beta_k, or the relative slope is >= alpha_k wherever the distance is < beta_k. By the bound (1) of `multiscale.md`, the integral of cos^2(a) tr (f_k)_yy is at most C[ w_k/beta_k + (w_k/(alpha_k delta_k)) log(1/w_k) ].

Both are at most e_k = C delta_k^(1/4) log(1/delta_k), and sum e_k < oo. For a fixed k the integral is also at most C_k s on geodesics of length s. So for almost every c the total is at most eps_c(s) = sum_k min(e_k, C_k s), up to finitely many k for which only C_k s is used. So eps_c(s) -> 0 as s -> 0, uniformly in direction and in J.

*Conclusion.* By comparison for J'' = (curvature) J with J(0) = 0, the differential of exp_c at distance at most s is within C(eps_c(s) + s) of the identity in the frame (N^(-1)d_x, d_y). Hence dR_c(u) = -1 + o(1) as u -> c, uniformly in J. Directions of geodesics from w to u and to Ru differ by o(1), uniformly for w near w_0, by equicontinuity. So for each g_J, along u_t the derivative of d(w,Ru_t) is 1 + o(1). Integrate and let J -> oo: d(w,Ru_t) - d(w,Ru) = t(1 + o(1)). So (1) holds near c, and c is good. Products: dR = -1 + o(1) passes to the product. QED

**What this shows.**
- *Interference.* A widget is a thin tube. A centre is affected at scale delta only if it lies within about w delta of the axis of a tube of length delta. Such tubes can be dense but have small total volume. I tried to cover a fixed proportion kappa_j of all centres at infinitely many scales, with sum kappa_j = oo. In a tube the curvature is about -1/delta^2, so its average is about -kappa_j/delta_j^2. In the class above N_yy then has unbounded average unless kappa_j <= C delta_j^2, which is summable. Compensation by positive curvature seems limited by the absence of conjugate points. This is a heuristic and not a proof that bad centres are always null in spaces with locally finite H^n.
- *Category is the wrong notion.* "Generic c is good" is false in the sense of Baire.

## 4. Other choices of the antisymmetric function

Theorem P allows any F near u = c with F(w,Ru) = -F(w,u). Write u = (u^, s) with s = |u| and u^ in L = S(c,1) the ray, and let u^r be the point of the same ray at distance r.

**Proposition 16 (one scale is enough).** For any continuous rho(w,s) > 0 put

    F(w,u) = (s/rho) Phi(w, u^rho),   rho = rho(w,|u|),   F(w,c) = 0.

Then F is continuous and antisymmetric under T, and for constant rho = r its zero set has the unconditional w-motion at every u != c. Suppose that for some c, some r > 0 and all w with |w| in an open interval:
1. u^ -> Phi(w,u^r) has continuous two-sided level-changing motions on S(c,r) near its zero level, locally uniformly in w;
2. the set A_w = {u^ : Phi(w,u^r) < 0} is acyclic.

Then the family {F(w,.) = 0} near u = c is uniformly locally acyclic over w.

*Proof.* Antisymmetry holds because |Ru| = |u|. For u != c and rho = r, moving w towards u^r lowers Phi(w,u^r) strictly (Step 1 of Theorem P). Near u = c the fibre over w is the open cone on J_w = {Phi(w,.^r) = 0} in S(c,r). Away from the vertex, 1 gives uniform local acyclicity. At the vertex, small balls of the fibre are cones, and the sections over small boxes around (w_0,c) are cones over pieces of the family {J_w}, hence acyclic, uniformly in w. So the condition on the complement is what remains: the vertex must be a homology manifold point of the fibre, that is J_w must be a homology sphere. By 1, the closures of A_w and RA_w are homology manifolds with common boundary J_w and with the cohomology of A_w. Mayer-Vietoris in the homology k-sphere S(c,r) and 2 give this. QED

To use this in Theorem P one also has to join F to Phi between |u| = r and larger |u|. With rho = r for s <= r and rho = s for s >= r this is automatic, and the w-motion holds for all u != c, because the sign of F depends only on Phi(w,u^rho) with rho fixed while w moves. In Step 5 of Theorem P the motion of w towards u is replaced by the motion towards u^rho, which ends in {(u^rho,u)}. The diagonal points (p,p) with |p| < r are still in {F < 0}, since Phi(p,p^r) = (r-|p|) - (r+|p|) < 0. I checked only these two points of Step 5, not the whole proof with F in place of Phi.

So "good" can be replaced by a condition at a **single scale r, which may be chosen freely**, at one c. There is no condition as u -> c. This is strictly weaker in form than the E-2 condition, which needed all centres m in a sphere. Condition 2 is a global condition on the hemisphere A_w, and I have not proved it in general.

*How much this helps.* In the space of Theorem 14 a centre c is usable at scale r if no tube inside B(c,r) is aligned with c. For c in the dense G_delta set there are aligned tubes at arbitrarily small scales, so the single-scale version does not obviously rescue these centres. For other functions F, averaging d(.,z) as in (AO) does not help either: the defect comes from R_c itself, since for a linear function F_z(u) - F_z(Ru) contains the same kicked map. The two hypotheses fail for different reasons: (AO) repairs corners of the norm, which were never a problem for Theorem P.

## 5. The statement that separates the two cases

Caution on dimensions: Theorem P needs a good point in X' = X x R^j, and I have not proved in general that c good in X gives (c,0) good in X'. It is clear when dR_c = -1 + o(1), as in Theorem 15, and for affine geodesics, since the product is again affine. So (RC) below should be read in X'.

(1) fails at small scales only through the nonlinearity of R_c. So existence of a good point follows from:

**(RC), open.** In some ball there is a centre c such that for every w_0 != c, for w near w_0 and u near c, moving u towards w by a small t > 0 does not move Ru towards w by t or more.

- It holds at almost every centre when exp_c has a differential close to an isometry near 0 for almost every c. Theorem 15 is such a case.
- It can fail on a comeagre set (Theorem 14).
- A space in which it fails at every c must have, for **every** c, geodesic pencils through c that are strongly twisted at arbitrarily small scales. If the heuristic in section 3 is right, this needs curvature with infinite average in every ball, so H^n not locally finite. This is the regime dim_H >= n + delta(n) in which every counterexample to the conjecture lives by `../../PACKING.md`. So for spaces with locally finite H^n the conjecture is known already, and the existence of good points is a real question only where there is no Liouville measure.

| Statement | Status |
|---|---|
| Prop. 13: every centre is good for planar geodesics | proved |
| Theorem 14: comeagre bad centres, CAT(0), n >= 3 | proved modulo Opus-3's Lemmas 1, 2 and the expansion (2); partly checked numerically; needs audit |
| Theorem 15: almost every centre is good there | proved; needs audit |
| Prop. 16: one scale suffices, given acyclic A_w | proved as stated; A_w acyclic is not known in general |
| A G-space with no good centre | **not found** |
| Every G-space has a good centre (RC) | **open** |
| Second Busemann conjecture | **open** |
