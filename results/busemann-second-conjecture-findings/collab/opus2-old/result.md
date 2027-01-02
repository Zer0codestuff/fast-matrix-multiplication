# Opus-2-old: one good centre suffices

2 January 2027. Internal draft, not externally reviewed. **The second Busemann conjecture is still open here.**

Inputs: Theorem R and Lemmas 1, 2 of `../opus3/divisibility.md` ([D]); Lemmas 2.1, 2.2 of `../../opus56/result.md` ([O]); contractibility of two-ball lenses (`../../THREE-BALLS.md`); Fujioka-Gu Cor. 1.2 and Quinn's index. All of these are drafts or citations, and the results below are conditional on them.

## 0. Setting

X is a G-space of dimension n >= 5. Replace X by X x R^j so that the dimension is k+1 with k >= 4 even. The index does not change. Fix c, a small t with 100t < rho(c), B = U(c,t), R = R_c, |x| = d(c,x), L = a sphere about c (a closed ENR homology k-manifold, homotopy equivalent to S^k, with I(L) = I(X)). Put

    W = {(z,u) in B x B : d(u,z) = d(Ru,z)},   T(z,u) = (z,Ru),   g(z,u) = d(u,z) on W,
    W_s = {g = s},  W_J = g^{-1}(J),  Fix = {(z,c)},  W'' = W - Fix = {u != c}.

- W is T-invariant in every G-space, since R^2 = 1. T has fixed set Fix and is free on W''.
- On W, 2|u| = d(u,Ru) <= 2g and |z| <= g+|u| <= 2g. So g: W_(0,t/3) -> (0,t/3) is proper. Below, t/3 is written t.
- g(z,c) = |z| and g(c,u) = |u|.

In flat space W_s is S^k x S^k by (z,u) -> (z+u,z-u), and T is the swap.

**Theorem 1 (one regular centre).** Suppose that for some c, some open interval I in (0,t) and some T-invariant open neighbourhood O of {(z,c): |z| in I} in B x B, the set O ∩ W is an ENR and (z,u) -> z is Z-smooth on it, of relative dimension k. Then X is a topological manifold.

By [O] Lemma 2.2 it suffices that near u = c the function psi_z(u) = d(u,z) - d(Ru,z) has a continuous two-sided strict motion in u, with z fixed, for |z| in I.

**Corollary 2 (one symmetric point).** If R_c is an isometry of one ball about one point c, then X is a manifold.

*Proof of Corollary 2.* R x (-1) is an isometry on X x R^j, so stabilisation is harmless. For u,z in B we have d(Ru,z) = d(u,Rz), so psi_z(u) = d(u,z) - d(u,Rz). Move u towards z by s > 0. Then d(u,z) drops by exactly s and d(u,Rz) drops by at most s. Equality would put the new point u' on both [u,z] and [u,Rz]. By unique prolongation one of z, Rz would lie on the segment from u to the other, and then |psi_z(u)| = d(z,Rz) = 2|z|. Near psi_z = 0 this is excluded, so psi_z strictly decreases. Moving away from z, psi_z strictly increases, by the same argument. z is fixed and the motion is jointly continuous, also at u = c. Moving u towards the farther of z, Rz until equality is a retraction of a neighbourhood onto the slice. So the slice is an ENR. Theorem 1 applies with any I. QED

## 1. W is good off u = c, in every G-space

**Lemma 3.** (a) (z,u) -> u is Z-smooth on W'', of relative dimension k, and W'' is an ENR. (b) For 0 < |u| <= s the set D_u^s = {z : d(u,z) = d(Ru,z) <= s} is contractible, and it is {c} when |u| = s. (c) (u,g) is Z-smooth on W'' - {z = c}, with values in {(u,s): 0 < |u| < s < t}, and proper onto that set.

*Proof.* (a) For fixed u != c let z move towards Ru, or towards u. As above d(u,z) - d(Ru,z) is strictly monotone near its zero level. Use [O] Lemma 2.2. Moving z towards the farther of u, Ru until the distances agree is a continuous retraction, so W'' is a fibrewise retract of an open subset of a product. So it is an ENR with uniformly locally contractible fibres.

(b) Q = B(u,s) ∩ B(Ru,s) is contractible (two balls). If d(u,z) > d(Ru,z), move z towards u until the distances agree. On the way d(Ru,.) <= d(u,.) <= s, so the point stays in Q. The hitting time is continuous by strictness. Do the same with u and Ru exchanged. This retracts Q onto D_u^s. If |u| = s then d(u,z)+d(z,Ru) <= d(u,Ru) forces z = c.

(c) Motion with u fixed that stays in the bisector and lowers g. Let z != c and d = g(z,u). Move z towards Ru by tau, to z_1. Then d(Ru,z_1) = d - tau and d(u,z_1) < d + tau, because equality would put z on the geodesic from u to Ru, hence z = c. Now move towards u by sigma until the distances agree. The common value v satisfies v = d(u,z_1) - sigma and v <= d - tau + sigma. So 2v <= d(u,z_1) + d - tau < 2d. To raise g, use "away from Ru", then "away from u": d(u,z_1) > d - tau, v = d(u,z_1) + sigma and v >= d + tau - sigma, so 2v > 2d. For small tau the second move exists by compactness. Apply [O] Lemma 2.2 to g - s on W'' x (interval of s). Properness: a limit point with z = c would have g = |u|. QED

**Lemma 4.** For every open interval J in (0,t), and for every eps > 0 with eps < inf J, restriction to {(c,u)} induces isomorphisms H^*(W''_J;Q) = H^*(L;Q) and H^*(W''_J ∩ {|u| >= eps};Q) = H^*(L;Q). In particular G = Rg_*Q_{W''} is locally constant on (0,t), with cohomology Q in degrees 0 and k.

*Proof.* Let v in L be the direction of u and lam = |u|. The map (v,lam,g) is proper onto {0 < lam <= g}. Let P be the pushforward of Q. For fixed (v,s), P is locally constant on 0 < lam < s by Lemma 3(c), and P = Q at lam = s, where the fibre is the point z = c. So RGamma([eps,s];P) = P_{lam=s} = Q. By proper base change the pushforward of Q to (v,s) in L x J, from {lam >= eps}, is Q. Let eps -> 0 (Mittag-Leffler) for W''_J itself. QED

**Lemma 5.** R reverses the orientation of the sphere of directions, and T preserves the orientation of W''.

*Proof.* A free involution of a Q-homology sphere of even dimension k has Lefschetz number 0, so its degree is -1. Then R reverses the orientation of the u-space B - c. The fibres over u and Ru are the same set D_u. They are co-oriented by d(u,.) - d(Ru,.), with opposite signs. So T also reverses the fibre orientation. W'' is connected by Lemma 4. QED

## 2. The closed model and its signature

Assume from now on the hypothesis of Theorem 1. Then W_I is a homology (2k+1)-manifold: near Fix it is Z-smooth over z, and off Fix it is Z-smooth over u. It is an ENR, oriented since Fix has codimension k >= 2, and T preserves the orientation.

**Lemma 6.** F = Rg_*Q_{W_I} is locally constant on I, with ranks 1, 2, 1 in degrees 0, k, 2k. The form (x,y) -> x ∪ T^*y on F^k has signature ±2.

*Proof.* Put A = Rg_!Q_{W''_I}. There is a triangle A -> F -> Rg_*Q_Fix, and the last term is H^*(L) ⊗ Q_I. F and Rg_*Q_Fix are proper pushforwards from ENRs, hence reflexive. So A is reflexive, and its dual is G up to shift, locally constant by Lemma 4. Hence A is locally constant, with Q in degrees k and 2k, dual to G in degrees k and 0. So F is locally constant with the stated ranks, and

    0 -> A^k -> F^k -> H^k(L_z) -> 0,     L_z = {(z,c): |z| = s}.

T acts by +1 on H^k(L_z). On A^k it acts as on the dual of G^k = H^k(L_u), L_u = {(c,u): |u| = s}, that is by -1 (Lemma 5). So F^k = F_+ + F_-, both of rank 1. The cup product form b on F^k is symmetric, nondegenerate (Poincare duality on W_I) and T-invariant, so F_+ and F_- are orthogonal.

*An isotropic class.* The midpoint mu(z,u) of z and u is not c on W - (c,c): mu = c means u = Rz, and then d(u,z) = 2|z| and d(Ru,z) = 0. So mu: W_I -> B - c is defined. Let omega generate H^k(B - c;Q) and A_0 = mu^* omega. Then A_0 ∪ A_0 = 0 because H^{2k}(B - c) = 0. On L_z and on L_u the map mu is radial, a homotopy equivalence. So A_0 restricts to a nonzero class on both. Write A_0 = a_+ + a_-. T is trivial on L_z, so a_- vanishes on L_z and a_+ != 0. T acts by -1 on H^k(L_u), so a_+ vanishes on L_u and a_- != 0. Now

    0 = b(A_0,A_0) = b(a_+,a_+) + b(a_-,a_-),

and both terms are nonzero. So b(x,T^*y) is definite on F^k. QED

## 3. Proof of Theorem 1

This is [D] Theorem R with the closed model M x interval replaced by the slab W_I. That replacement is the only change, and it is spelled out here.

*The class of the slab.* q_*Q_{W_I}, q the quotient by T, with the form x ∪ T^*y, is a self-dual object on an ENR, proper over I. Its class lies in H^lf_{2k+1}(W_I/T;L). Push it to H^lf_{2k+1}(I;L) = L_{2k} = Z[1/2]. For a locally constant pushforward this is the signature of the stalk form. By Lemma 6 it is ±2. (Integral coefficients are used for the object. Only the signature is computed over Q.)

*Localisation.* By [D] Lemma 2 the class has a unique null-homotopy over W''_I/T. So it lifts canonically to H^lf_{2k+1}(N;L) for every closed T-neighbourhood N of Fix in W_I, modulo T. The lifts are compatible, and each has image ±2.

*Transfer.* Let U = {z : |z| in I} = L x I. The conditions of [D] section 2 for E = O ∩ W -> U, e(z) = (z,c):

- (P1) is the hypothesis. T acts trivially on U and preserves the orientation of W, so it preserves the relative orientation.
- (P2) T fixes exactly u = c.
- (P3) O ∩ W is locally an ENR. In the motion case the sets {psi >= 0}, {psi <= 0} pull back to ENRs over every ENR by the motion, which is the "slice case" of [D]. If smoothness is assumed without a motion, (P3) must be added to the hypothesis of Theorem 1.

So E gives a Z[1/2]-linear map Psi: H^lf_{k+1}(U;L) = H_k(L;L) -> L_{2k}, and Psi([L]) = ±2, since the form of E near Fix **is** the form of W_I. There is nothing to match. By [D] (1), [L] = I(X) a_*[S^k]. So ±2 = I(X) Psi(a_*[S^k]) in Z[1/2]. I(X) is odd, so it is ±1, and it is 1 mod 8. So I(X) = 1, and X is a manifold. QED

## 4. Places where it could break

| Concern | Answer |
|---|---|
| Base z, constant section u = c: is the family trivial, with F = 0? | The section is constant, the family is not. Its fibre at z is the bisector "perpendicular" to z. In flat space E = TS^k with -1 on the fibres, and a family of bisectors does not extend to z = c. |
| Name of M, caps, corners | M x interval is W_I. There is no cap and no corner, because g is used instead of max(|z|,|u|), and an open interval of radii is available. |
| s_T(M) a power of 2 | Lemma 6, ±2. The proof uses neither pi_L-type projections nor regularity of g near Fix. |
| Flat model | W_s = S^k x S^k, T = swap, s_T = 2. Here a_+ and a_- are the diagonal and antidiagonal classes. |
| BFMW manifolds | Let Y be an exotic homotopy sphere with a free involution, and take its open cone with the cone involution R. Lemma 6 would hold for any W with the same formal properties. So Theorem 1 says that no such W is smooth over z there. What a cone lacks is a function d for which both psi(.,u) and psi(z,.) are strictly monotone. For a metric that uses the triangle inequality, unique prolongation **and** the isometry R. The cone structure and R alone give none of it. |
| Is the isometry used twice? | No. Only for smoothness over z. Smoothness over u and Lemma 6 hold for every G-space. |

**Relation to Track E-2.** E-2 uses psi_z(u) with z = its c fixed and the reflection centre moving on a sphere. Theorem 1 fixes the reflection centre and moves z. Theorem G of `../opus3/multiscale.md` puts bad widgets on a whole sphere of centres. It does not refute Theorem 1, which asks for one centre. In those spaces every centre off the closure of the widgets has a Euclidean ball.

**What a counterexample must do.** At every centre c, and for a dense set of radii |z|, the maps psi_z have no continuous strict motion near u = c.

## 5. Technical notes on section 3, and audit of Theorem P

Theorem P of `../coord-lead/one-good-point.md` is Theorem 1, found independently. I checked its Steps 1 to 5 and found them correct, with one correction (c). Its four weak points:

(a) *Signature on an open interval.* Lemma 6 shows that the pushforward of W to the interval is locally constant of finite rank. So the value is the signature of a stalk and no restriction argument is needed. Its function h = max(|w|,|u|) and my g are both proper, and so is every convex combination. So they give the same value.

(b) *Proper over an interval, not closed.* [RW] work over compact polyhedra. Embed W_I in V x V, V a real vector space, by w -> (i(w), i(Tw)), with T acting by the swap. Take a T-invariant open O in V x V in which W_I is closed, and a T-triangulation of O. Push all sheaves forward to O/T. Near a compact set, the ENR property makes them objects of D (retract argument of [D] section 2). Over [a,b] in I use a compact T-subpolyhedron of O, relative to the part over neighbourhoods of a and b, and the pair statement of [D]. T is free off the linear subspace V^T, so Lemma 2 of [D] applies on O - V^T. This also removes the quotation of Jaworowski.

(c) *The definition of "good" is too weak as written.* It asks for strictness only on {Phi = 0}. The proof of [O] Lemma 2.2 also moves points with Phi slightly above 0 and needs them to stay in {Phi >= 0}. **Fix:** require Phi(w,u_t) < 0 for t > 0 whenever Phi(w,u) <= 0, and Phi(w,u_t) > 0 for t < 0 whenever Phi(w,u) >= 0, near u = c. An isometric R_c satisfies this, since strictness holds at all levels near 0.

(d) *(P3).* B is an ENR, so N is. The corrected motion in (c) makes {Phi >= 0} and {Phi <= 0} locally contractible, also after pullback to an ENR over w.

Step 5 of Theorem P (Mayer-Vietoris) and Lemma 6 (midpoint class) are independent computations of ±2.

**Proposition 7 (one point is not every point).** Theorem G's second construction can be arranged so that, for a comeagre set of centres c in the plane Pi, the hypothesis of Theorem 1 with Phi(w,u) = d(w,u) - d(w,R_c u) fails for **every** interval I.

*Proof.* Use the construction of `../opus3/multiscale.md` section 3 with distinct points m_j dense in Pi and a fixed direction P. In the limit formula, Phi/w = R/sqrt(R^2+e^2) [F + 2eS], the base point w enters only through its direction from the centre (the number S). It does not matter for the limit whether the centre or the base point moves by O(w_j delta_j) along x, because the widget changes only at distance 0.9 delta_j. So with centre m_j, for all radii |w| in [1/j,j] at once, the fibre {u : Phi(w,u) = 0} changes topology at distance about e* delta_j from m_j when w crosses one direction. By Lemma 2 there, this holds for all centres in a neighbourhood V_j of m_j, if later widgets are small enough. For c in the intersection over N of the unions of V_j, j > N, the failure occurs at scales tending to 0, for every radius. This set is comeagre in Pi. QED

These spaces are manifolds. So a generic choice of c (in the sense of Baire) does not produce a good point for this Phi. Centres off Pi, or other antisymmetric functions near u = c, are not excluded.

## 6. The exact odd case

Notation: f_z(u) = d(u,z) - d(c,z).

**Proposition 8 (fixed ratio).** If d(u,z) + d(Ru,z) = 2d(c,z) for all z in L = S(c,r) and all u in B(c,e), for one pair 0 < e < r, then R is an isometry of B(c,e/2), and X is a manifold.

*Proof.* (Opus-3's first fact, with zero error.) For u,u' extend [u,u'] beyond u' to z in L. Then f_z(Ru') - f_z(Ru) = f_z(u) - f_z(u') = d(u,u'). So d(Ru,Ru') >= d(u,u'), and R^2 = 1 gives equality. Apply Corollary 2. QED

The hypothesis is not met in flat space: |z+u| + |z-u| > 2|z| unless u is parallel to z. So exact oddness is a statement about limits with e/r -> 0.

**What goes wrong in a naive limit.** Put f^i_z = f_z/e_i, e_i -> 0, z in L macroscopic. Then |f^i_z - f^i_z'| is bounded only by 2 d(z,z')/e_i. The limits form a compact family of 1-Lipschitz functions on T, **but there is no continuous map from L to this family**. Theorem R needs one. Opus-2's finite averages (AO) repair exactly this.

**Theorem 9 (the limit family).** Let z_1,...,z_N be points of X, lam_j a partition of unity on L with lam_j(z) = 0 unless d(z,z_j) < theta r, and e_i -> 0. Assume, after passing to a subsequence:

- (T1) (X', c, d/e_i) converges to a proper finite dimensional space (T,o) in the pointed GH sense.
- (T2) The maps R_c are equicontinuous on bounded balls in the rescaled metrics. Let R_T be their limit.
- (T3) The limits f_j of f^i_(z_j) satisfy f_j o R_T = -f_j.
- (T4) For some eta < 1, F^i_z = sum_j lam_j(z) f^i_(z_j) drops by at least (1-eta)t - o(1) when u moves by rescaled distance t towards z, uniformly for z in L and bounded u and t.

Put f_z = sum_j lam_j(z) f_j and E = {(z,u) in L x T : f_z(u) = 0}. Then E -> L, with section (z,o) and involution 1 x R_T, is a pullable T-family of relative dimension k. Hence Psi_E([L]) = I(X) a with a in Z[1/2].

*Proof.* (z,u) -> f_z(u) is continuous, because it is a finite sum. T is an ENR homology (k+1)-manifold (`../opus2/result.md` Lemma 2.1). d(u,R_T u) = 2|u|, so o is the only fixed point, and R_T preserves E. R_T reverses the orientation of T, as the limit of the R_c.

*Smoothness.* In X', let u with F^i_z(u) > 0 move towards z by time F^i_z(u), and let u with F^i_z(u) < 0 move by |F^i_z(u)| along the prolongation away from z. Since F is 1-Lipschitz and drops at rate at least 1-eta, the new value has absolute value at most eta|F| + o(1) and the sign of F is kept up to o(1). Iterating m times gives continuous maps P_i, jointly in (z,u), with |F^i_z P_i| <= eta^m |F| + o(1) and displacement at most |F|/(1-eta) + o(1). No hitting time is used, which matters because F^i is monotone only coarsely.

Given a map of a sphere into {f_z = s} ∩ B(p,rho), |s| small, move a fine set of vertices to X', cone, apply P_i for the level s, and return to T. The values are within o(1) of points of {f_z = s}, by the same iteration carried to the limit. Repeat inside smaller simplices with summable errors. So the levels of f_z are LC^m for every m, with a linear modulus independent of z and s. They have dimension at most k+1. So they are uniformly locally acyclic over L x (-s_0,s_0). They are nonempty near each point, by moving both ways. [O] Lemma 2.1 makes (z,f_z): L x T -> L x R smooth near 0. Restrict to 0. The same argument with one-sided pushes, over a parameter ENR K -> L, shows that the pullbacks of {f >= 0} and {f <= 0} are LC^m and finite dimensional, so ENRs. This is (P3). The last statement is the computation of section 3. QED

*Remarks.* L may vary with i. Only the maps lam: L_i -> simplex are used, so moving centres are allowed if N stays bounded. Finite dimension of T is used for LC^m => ENR. Without (T1) the argument stops at once.

**What is missing for a manifold conclusion.** One needs Psi_E([L]) = ± a power of 2. In the isometric case the slab W_I gives it. Here the family E lives at scale e_i, and W'' fills the range from e_i to r, free and smooth without hypothesis. The two have to be matched on an annulus A = {1 <= |u| <= 2} in the scale e_i.

> **(S)** Over the fixed polyhedral control space L x A/R_T, for large i, the self-dual object of W''_i, after splitting off a summand induced from a free T-orbit and extendable over the core, is controlled equivalent to that of E, compatibly with forms and with the T-action.

**Corollary 10.** Under (T1)-(T4) and (S), X is a manifold. *Reason.* (S) lets one glue the core of E to W''_i. The result is a self-dual object over I, to which Lemma 6 and section 3 apply. The calculation in Lemma 6 uses only the cohomology of W'' (Lemma 4) and of the fixed sphere, and the midpoint class, which extends over the core because mu is within e_i of z/2 there.

(S) is **not proved**. Two facts about it:
- There is no indeterminacy in the gluing. By [D] Lemma 2 both sides are null on the free part by a unique null-homotopy. So (S) is a question about existence of the identification only.
- The identification is not formal. {F^i = 0} can have islands at scale o(1) that do not disappear in any fixed number of steps (Opus-3's warning). They need not be contractible in themselves, only within a larger set. That is why a summand must be allowed. This is Opus-3's controlled Theorem R, and I did not duplicate it.

So for item 2 the answer is: the limit must be proper and finite dimensional, with R_c equicontinuous; continuity in z holds for finite averages and fails for the distances themselves; and the remaining gap is (S).

## 7. Transposition: the theorem, and why it does not help

S_u = S(c,e), S_z = S(c,r), e < r, closed homology k-spheres, k even. Field coefficients. A = {(u,z): d(u,z) < d(Ru,z)}, H_u its fibre over u, and bar H_u = {z : d(u,z) <= d(Ru,z)}, whose complement is H_(Ru).

**Theorem 11.** Suppose k_A is smooth (ULA) over u, with dual k_(bar A)[k], and bar H_a ∩ bar H_b is acyclic for all a,b in S_u with b != Ra. Then the kernel k_A is invertible. In particular it is ULA over z as well.

*Proof.* Let f: Shv(S_z) -> Shv(S_u) be the functor of k_A. By ULA over u it has a right adjoint g, with kernel k_(bar A)[k].

*fg = 1.* The stalk of fg at (u,u') is RGamma_c(H_u ∩ bar H_u')[k] = H^*(bar H_u', bar H_u' ∩ bar H_(Ru))[k]. For u' != u it is 0, by the hypothesis for the pairs (u',u') and (u',Ru). For u' = u it is RGamma_c(H_u)[k] = k, and the counit is the trace isomorphism. So the counit fg -> 1 is an isomorphism.

*gf = 1.* The map k_(bar A) ⊗ k_A -> k and the trace of S_u give tr: gf -> 1. The composite 1 -> gf -> 1 is a scalar theta in H^0(S_z) = k. It is the degree over S_u x {z} of the relative characteristic class cc(k_A) in H^k(S_u x S_z). That class comes from classes supported on bar A, which form H^0(S_u) = k because the fibres bar H_u are acyclic. So it is determined by its degree on a fibre, which is chi_c(H_u) = 1. The graph of the radial map sigma: S_u -> S_z lies in A, since d(u,sigma(u)) = r-e < d(Ru,sigma(u)) = r+e. It has the same support and fibre degree. So cc(k_A) is the class of the graph of sigma, and theta = ± deg(sigma) = ±1. Hence gf = 1 + C. From fgf = f we get fC = 0. Then 0 = gfC = C + C^2, so C is a direct summand of 0 and C = 0.

An invertible kernel has both adjoints on either side, so it is ULA over z. QED

So the motion that fixes z, which E-2 needed, could be traded for acyclicity of intersections of **two** hemispheres. The next statement shows that this is not automatic.

**Lemma 12.** In a straight CAT(0) G-space, k_A is ULA over u, for all e < r.

*Proof.* Let phi(z) = d(u,z) - d(Ru,z), z in S_z near phi = 0. Move z away from Ru by t. Then phi strictly decreases. The convex function d(c,.) is e at Ru and r > e at z, so it increases. Now move towards u until d(c,.) = r again. Since d(c,.) is convex on this segment and equals e < r at its end, the time is unique and continuous. phi does not increase. So phi has a strict motion inside S_z that fixes u. Exchange u and Ru for the other direction. Apply [O] Lemma 2.2. QED

**Proposition 13 (obstruction).** There are a smooth complete metric with K <= 0 on R^3, a centre c and radii e < r such that bar H_a ∩ bar H_b is not acyclic for some a, b in S(c,e), b != Ra, over every field.

*Proof.* Take one widget of `../opus3/multiscale.md` section 2, with its point m as centre c and with z near the former centre, at distance r = R > e*. As in Proposition 7, let z move and keep the centre fixed. The slice over z, restricted to the sphere |u| = e, is {nu : F(nu,e) + 2eS = 0} in the limit. At (nu*,e*,S*) this function of nu vanishes with its differential. Its Hessian in nu has trace -84.865 and determinant 832.32 (`sphere_critical.py`). So it is a nondegenerate maximum, and as S crosses S* a small circle appears. Nondegenerate critical zeros persist for small h, large D and small w, at a radius e near e*. So k_A is not ULA over z. By Lemma 12 it is ULA over u. By Theorem 11 the acyclicity must fail. QED

The Hessian entries here come from 50-digit arithmetic, not from interval arithmetic. The script reproduces Opus-3's certified values of F_11 and det Hess F to all printed digits.

**Conclusion.** Two-hemisphere acyclicity is not a general property, already for K <= 0 in dimension 3. It is a condition of the type d_a <= d_(Ra), d_b <= d_(Rb) on four distance functions. Contractibility of two-ball intersections does not give it. I stop this line. For e -> 0 at a smooth point the condition holds, but Theorem 1 already covers that case.

## 8. Audit of Theorem 4 in `../opus2/result.md`

Done because one message asked for it. Another assigned it to Coord-Lead, whose audit agrees.

- **Step 1 is correct.** p^! Z_W = Z needs only that both spaces are oriented homology manifolds of the same dimension, not that p is smooth. Rp_* = p_* because p is proper with zero-dimensional fibres. Hom(p_*Z, Z_W) = H^0(U') != 0. The degree is constant over a ball, since Hom(Z,Z_W) = Z there.
- **Step 2 has a small gap, with this fix.** Let d = deg(A) and suppose E, E' in E_y with deg(E ∩ E') != d. By the two-part rule deg(E ∩ E') = 0. So deg(E - E') = deg(E' - E) = d, and deg(E ∪ E') = 2d. The complement of E ∪ E' has degree -d. So {E ∪ E', complement} is a partition into two parts of nonzero degree, and A splits. Contradiction.
- **Step 3 is correct.** One should say that a block restricted to a smaller ball is a block, and that an open and closed A missing f^(-1)(y) is empty over a neighbourhood of y by properness, so a nonzero degree forces a nonempty fibre.

Corollary 4.1 stands.

## 9. Status

| Statement | Status |
|---|---|
| Theorem 1, one regular centre | proved, conditional on [D] and [O]; agrees with Theorem P |
| Corollary 2, one symmetric point | proved, same conditions |
| Proposition 7, Baire-generic centres can fail | proved from Theorem G's construction; the change of moving point is argued, not computed separately |
| Proposition 8, exact oddness at fixed ratio | proved |
| Theorem 9, limit family is pullable | proved, same conditions; the LC^m step is the standard simplex-by-simplex argument, in outline |
| (S), matching the limit with the slab | **open** |
| Theorem 11, Lemma 12 | proved |
| Proposition 13 | proved, with one nondegeneracy checked in floating arithmetic |
| Existence of one regular centre, or of (T1)-(T4), in every G-space | **open** |
| Second Busemann conjecture | **open** |
