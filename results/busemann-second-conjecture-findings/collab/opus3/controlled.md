# Opus-3: a controlled Theorem R for one almost-odd point

2 January 2027. Internal draft, not externally reviewed. Answer to Coord-Lead's questions (a), (b), (c) on `../coord-lead/almost-odd.md`. **The second Busemann conjecture is still open.**

Update: hypothesis (H) fails in some normed spaces at every centre and scale. `one-scale.md` replaces it by a condition that holds in all of them.

Short answer.

- (a) The criterion holds, with eta depending on k and on **one more number**: a one-scale equivariant index of the annulus in B(c,e). This is Theorem C.
- (b) The index is bounded along every family of balls that is precompact after rescaling, with no dimension assumption on the limits. It is bounded by a covering number at one scale. I have no bound depending on n only, and no counterexample to one. That is the whole remaining gap.
- (c) A soft model with arbitrary index I satisfies every input except one, the contractible hemispheres (Lemma 3). So that metric input is indispensable, and the proof does use it.

[PY] = Pedersen-Yamasaki, *Stability in controlled L-theory*, arXiv:math/0402218. [DFW] = Dranishnikov-Ferry-Weinberger, arXiv:math/0611004v2. L-groups are localised at Z[1/2], as in `divisibility.md`.

## 1. Setting

X' is a G-space of odd dimension k+1, k >= 6 even, inside a normal ball about c. R = R_c, L = S(c,r), f_z(u) = d(u,z), |u| = d(c,u). Rescale so that e = 1, and let B be the open unit ball about c. So r > 10. Assume

    |f_z(u) + f_z(Ru) - 2r| <= eta      for u in B, z in L.                         (H)

Put T = 1 x R on L x B, and Phi_z(u) = f_z(u) - f_{Rz}(u) - f_z(Ru) + f_{Rz}(Ru), so Phi_z(Ru) = -Phi_z(u). Let delta = 8 eta. C denotes absolute constants.

**Index hypothesis (I_{m,lam}).** There are closed sets A_1,...,A_m in the annulus {1/4 <= |u| < 1} such that the A_i and RA_i cover it and d(A_i, RA_i) >= lam.

**Theorem C.** For all k, m, lam there is eta_0(k,m,lam) > 0 such that (H) with eta <= eta_0 and (I_{m,lam}) imply I(X') = 1. Hence X' is a manifold, and so is X if X' = X x R^j.

## 2. Metric lemmas

**Lemma 1.** |d(Ru,Ru') - d(u,u')| <= 2 eta.

*Proof.* Extend [u,u'] beyond u' to a point z of L. Then f_z(u) - f_z(u') = d(u,u'). By (H), f_z(Ru') - f_z(Ru) >= d(u,u') - 2 eta. So d(Ru,Ru') >= d(u,u') - 2 eta. Apply this to Ru, Ru'. QED

**Lemma 2 (motion).** |Phi_z(u) - 4(f_z(u) - r)| <= delta. Let h_t move u by t towards z, and h_{-t} move it by t away from z. Then Phi_z(h_t u) = Phi_z(u) - 4t up to 2 delta, as long as the path stays in B. The motion fixes z.

*Proof.* d(z,Rz) = 2r gives f_z + f_{Rz} >= 2r. Adding (H) for z and Rz gives 0 <= f_z(u) + f_{Rz}(u) - 2r <= 2 eta. So f_{Rz}(u), f_z(Ru) and f_{Rz}(Ru) equal 2r - f_z(u), 2r - f_z(u) and f_z(u), up to 2 eta, eta and 3 eta. The sum of the errors is at most 6 eta. QED

**Lemma 3 (hemispheres).** For u != c and r - |u| <= s < r + |u|, the set H_{u,s} = {z in L: d(u,z) <= s} contracts in itself to the radial projection z_u of u. The contraction is continuous in u.

*Proof.* For z in H_{u,s} let w be the point at fraction t of [z,u], and z_t its radial projection to L. Put f = d(u,z). Then d(w,z_t) = |r - d(c,w)| <= d(z,w) = tf, so d(u,z_t) <= (1-t)f + tf = f. The projection exists: w = c would mean f = r + |u|, which is excluded. At t = 1 we get z_u. QED

Lemma 3 does not use (H). It is the only place where the z-side of the geometry enters.

**Lemma 4 (control map).** Under (I_{m,lam}) there is an odd continuous G: B -> D^{N+1}, N <= m even, with G(Ru) = -G(u), |G(u)| = 1 for |u| >= 1/2, G^{-1}(0) containing {|u| <= 1/4}, and

    |G(u) - G(u')| <= C(m,lam) (d(u,u') + eta).

*Proof.* Let b_i(u) = d(u,RA_i) - d(u,A_i) and g_i(u) = b_i(u) - b_i(Ru). Then g_i is odd. By Lemma 1, d(Ru,RA_i) = d(u,A_i) up to 2 eta, so g_i = 2b_i up to 8 eta. So g_i is 4-Lipschitz up to an error C eta, and |g_i| >= 2 lam - C eta on A_i and on RA_i. Normalise (g_1,...,g_m) on the annulus, multiply by a cut-off in |u|, and add a zero coordinate if m is even. QED

So **R need not be Lipschitz, and no property of B other than (I) enters the control space.** The control space is D^{N+1} with the antipodal map.

## 3. The approximate slice

The literal level set {Phi = 0} is not good enough. The motion of Lemma 2 is monotone only after time of order delta, and its track may leave {Phi <= 0}. So {Phi <= 0} can contain islands that no small motion removes. They have to be split off.

For a compact ENR K and f: K -> L put E = K x B and E_s = {(x,u) in E: Phi_{f(x)}(u) < s}, an open subset of E. Let V_s be its singular chains. (Near |u| = 1 everything is taken modulo the end.) Let h = h_{2 delta}. By Lemma 2 it lowers the level by at least 6 delta, and every h_t, t >= 0, raises it by at most 2 delta.

**Lemma 5 (splitting).** h maps E_0 to itself, and h ∘ h_t, 0 <= t <= 2 delta, is a homotopy from h to h^2 inside E_0. So h is a homotopy idempotent on V_0. Let P_- be the mapping telescope of h: V_0 -> V_0 -> ... Then:

1. for all a, b in [C_1 delta, C_2 delta], the structure map V_{-a} -> V_b factors through P_-, and P_- is a controlled retract of both. This determines P_- up to controlled equivalence;
2. the construction is strictly natural in (K,f), since h fixes z. It is compatible with faces and gluing of cycles over L;
3. all motions have size at most C delta in the u-coordinate.

*Proof.* On E_0 the map h_t has level below 2 delta. Then h lowers it to below -4 delta. This proves the first claim. The telescope of a homotopy idempotent splits it on chain level. The maps V_{-a} -> V_0 -> P_- and P_- -> V_0 -> V_b have the structure map as composite, because h is homotopic to the identity in V_b by h_t. Going round the other way gives h on the telescope, which is an equivalence. For uniqueness let (P,i,j) and (P',i',j') both have property 1, with i: V_{-a} -> P, j: P -> V_b, ji the structure map sigma, and ihj = 1, where h: V_b -> V_{-a} is a power of the motion. Put f = i'hj and f' = ihj'. Then f'f = i h sigma h j = ihj = 1, because h sigma h is homotopic to h. The other composite is the same with the roles exchanged. QED

Put P_+ = T P_-, W = chains of E, and K_f = fibre(P_- + P_+ -> W).

**Lemma 6 (duality).** Let K carry a symmetric Poincare cycle F of dimension k, for example the fundamental cycle of a homology manifold. Then K_F is a T-equivariant symmetric complex of dimension 2k. It is C delta-Poincare over B, with a constant C = C(k).

*Proof.* W is exactly Poincare of dimension 2k+1, since E is open in K x B, and T reverses its orientation. Alexander duality in W identifies the dual of V_s with the pair (W, {Phi >= s}), exactly. Dualising Lemma 5.1, the dual of P_- is the image object of the persistent system s -> (W,{Phi >= s}). The telescope is an exact functor, so that image object is the cofibre of P'_+ -> W, where P'_+ is the image object of {Phi >= s}. T takes {Phi <= -s} to {Phi >= s}, and by the uniqueness in Lemma 5.1, P'_+ = T P_- = P_+. So P_- and W/P_+ are dual up to C delta. This is the statement that the algebraic hypersurface K_F is Poincare. The boundary map of the Mayer-Vietoris triangle gives the form. T exchanges the two sides and reverses the orientation of W, so it preserves the form on K_F. QED

Finiteness: small motions factor through finitely generated complexes, because E is an ENR. So K_F is controlled finitely dominated. The projective obstruction does not matter after inverting 2.

## 4. The homomorphism Psi

Push K_F forward by G. Let D = D^{N+1}, and let p: (S^∞ x D)/± -> D/± be the projection. Its fibre is RP^∞ over the vertex 0 and contractible elsewhere. This is a polyhedral stratified system of fibrations on a finite polyhedron. So K_F is a controlled Poincare complex on p, modulo ∂D/±, with radius C(k,m,lam) eta by Lemmas 4 and 6.

By [PY, Theorem 1] there are delta_0 > 0 and kappa > 1, **depending only on N and k**, such that below delta_0 the controlled L-group is the homology group H_{2k}(D/±, ∂D/±; L(p)). The coefficient system has stalk L(Z[C_2]) at 0 and L(Z) elsewhere. (Quadratic and symmetric L-theory agree after inverting 2. The relative form follows from the absolute one and controlled Mayer-Vietoris.) This is used in dimensions 2k and 2k+1.

Induction from the trivial group maps the constant system L(Z) to L(p). After inverting 2 the quotient is concentrated at 0 and equals L(Z[C_2])/ind L(Z) = L(Z), detected by the T-signature <x,Ty>. So there is a homomorphism H_{2k}(D/±,∂D/±;L(p)) -> L_{2k} = Z[1/2]. Let Psi(F) be the image of K_F.

Lemma 5.2 applies to cobordisms of cycles as well. So Psi is a well defined homomorphism of Z[1/2]-modules

    Psi: H_k(L;L) -> Z[1/2].                                                       (1)

If K_F extends to a closed object by a T-free piece over ∂D/±, then Psi(F) is the global T-signature of the closed object. Free pieces contribute 0.

This replaces Lemma 2 of `divisibility.md`. The two null-homotopies of Coord-Lead's question are the one given by the vanishing of the quotient system off 0, and the one given by the closing piece.

## 5. Psi([L]) = ±2

Take K = L with its fundamental cycle.

**The closing piece.** Over {|u| >= C delta} put E'' = {(z,u): f_z(u) <= r}. By Lemma 2, E_{-a} lies in E'' and E'' lies in E_b, for a, b of order delta. (If Phi_z(u) < -a then |u| is at least of order delta, because |f_z(u) - r| <= |u|.) By Lemma 3, E'' -> {|u| >= C delta} has contractible fibres, with contractions that fix u. So over |u| >= C delta, P_- is a controlled retract of the chains of the base. This controlled idempotent acts on H_0 of the chains of the connected base locally by 0 or 1, hence by a constant. The cycle G_- below excludes 0, so the retract is everything. So P_- is the chain complex of the base, by projection to u, and the same holds for P_+.

So near ∂D the object K_L is, over the u-coordinate, a (k-1)-sphere fibration up to controlled equivalence, with fibre fibre(Z + Z -> C(L)). The map to u gives a T-equivariant controlled Poincare pair (D^k,S^{k-1}) over it. The algebraic model is the chains of cone(L) x S, cut along Phi. This pair is T-free. Glue it in, and call the closed object M^.

**Its T-signature.**

1. The ambient object W^ = chains of L x B ∪ cone(L) x S, with S the end of B, is that of a (2k+1)-sphere, the join L * S. So H_k(M^) = H_k(P^_-) + H_k(P^_+), and each summand is Z, since P^_± is the chain complex of S.
2. H_k(P^_-) is generated by the graph G_- = {(z, point at distance 1/2 on the ray from c to z)}, where Phi = -2 up to delta. Its projection to S is the radial homeomorphism L -> S, of degree one. In the same way G_+ = T G_- generates H_k(P^_+).
3. Let x_- in H_k(M^) map to (G_-,0), and x_+ = T x_-. Then x_-.x_- = 0 and x_+.x_+ = 0, since each vanishes on one side. Also x_-.x_+ = lk(G_-,G_+) in the sphere L * S. Both are graphs of maps L -> S, of degree 1 and deg(R|S) = -1, over the same L. So the linking number is, up to sign, the degree of z -> z_rad, that is ±1. (M^ is globally Poincare, so this number has to be a unit, which is consistent.)
4. The form <x,Ty> has matrix ± identity in the basis x_-, x_+. Its signature is ±2.

So Psi([L]) = ±2.

**End of the proof of Theorem C.** L is a closed ENR homology k-manifold homotopy equivalent to S^k with I(L) = I(X'), since L x (0,2r) is open in X'. By (1) of `divisibility.md`, [L] = I(L) a_*[S^k]. So ±2 = I(X') Psi(a_*[S^k]) with the last factor in Z[1/2]. As I = 1 mod 8, I = 1. QED

Neither smoothness of a slice nor a geometric closed model is used. Everything after Lemma 3 is algebra over cone(RP^N).

## 6. Question (b): what is uniform

**Corollary 1 (one-scale covering number).** If B has at most K points with mutual distances >= 1/100, then (I_{m,lam}) holds with m <= K, lam = 1/10. So eta_0 depends only on k and K.

*Proof.* Take a maximal 1/100-separated set u_i in the annulus and A_i the closed 1/100-balls. By (H) for z on the ray through u, d(u,Ru) >= 2|u| - 2 eta, in fact d(u,Ru) = 2|u| >= 1/2. With Lemma 1, d(A_i,RA_i) >= 1/2 - 4/100 - C eta. QED

**Corollary 2 (limits).** Let (c_j,r_j,e_j) be triples in G-spaces X'_j of dimension k+1 with constants eta_j -> 0, such that the balls e_j^{-1}B(c_j,e_j) form a precompact family. Then X'_j is a manifold for large j. In particular, if X is fixed and one weak tangent is obtained along centres and scales with eta_j -> 0, then X is a manifold.

The limit ball may have infinite covering dimension. This is where [DFW] had to be checked. They show that stability fails over infinite-dimensional limits: manifolds with a common contractibility function can be arbitrarily close and not homeomorphic, and the difference is an **odd torsion** class in KO-homology. Since I is an odd number, that is exactly the kind of information used here. Control over the limit ball itself would therefore be dangerous. Theorem C avoids it, because the control space is cone(RP^N). A compact space with a free involution always has an odd map to a finite-dimensional sphere, whatever its dimension.

**What is missing for eta(n).** One needs m(n), lam(n) such that (H) with small eta implies (I_{m,lam}).

- (I) says that the annulus has an odd map to a sphere S^{m-1} that is Lipschitz with a bounded constant. It fails uniformly for finite-dimensional approximations of the unit sphere of Hilbert space, by Borsuk-Ulam.
- By Lemma 1 and uniform contractibility, every simplicial complex of dimension M with free involution that is coarsely mapped to the annulus, with mesh below c(M), maps oddly and continuously to S, hence to S^k. So for M > k there is no coarse odd map S^M -> annulus when eta < eta(M). This excludes the obvious reason for failure of (I). It does not give (I), because the odd map S -> S^k has no controlled modulus.
- So the precise input that is not available is: **an n-dimensional, uniformly contractible ball with a coarsely isometric free involution on its annulus has bounded one-scale index.** I do not know whether this is true, even for G-spaces satisfying (H).

**A weaker hypothesis that may suffice (not proved).** The constant of [PY] depends on N. The vanishing of the free part over S^N also has an explicit form through Clifford modules, with Lipschitz constant independent of N, but with rank 2^{N/2}. In the limit the coefficients would become K_0 of the CAR algebra, which is Z[1/2], and that is enough for divisibility. This would need an analytic (index theoretic) version of section 4, which I have not written. It would replace (I) by:

(H2) the annulus has an odd, uniformly continuous map to the unit sphere of a Hilbert space, with modulus depending on n.

For (H2) there is a natural candidate. Let nu be a probability measure on L. The map u -> (Phi_z(u))_z in L^2(L,nu) is odd and 4-Lipschitz (up to Lemma 1). So (H2) holds if integral |f_z(u) - r|^2 dnu(z) >= c for all u in the annulus. By the minimax theorem such a nu exists if and only if

(H2') for every probability measure mu on the annulus there is z in L with integral |f_z(u) - r|^2 dmu(u) >= c.

So failure of (H2') produces a measure mu on the annulus for which **every** z in L is almost orthogonal to mu-almost every u. Choosing u_1, u_2, ... at random from mu and z_i on the ray of u_i gives arbitrarily many almost orthogonal directions: f_{z_i}(u_j) = r up to o(1) for i != j, and f_{z_i}(u_i) = r - |u_i|. The metric question left for the uniform criterion is then:

> Can a normal ball of an n-dimensional G-space satisfying (H) contain more than M(n) almost orthogonal directions at one scale?

In a normed space the answer is no, with M = n. In general I do not know. Topological dimension alone bounds only continuous odd maps of spheres, and a set of almost orthogonal directions does not produce such a map without further control of intersections of hemispheres.

## 7. Question (c): red-team

**Soft model.** Let Y be a BFMW homology sphere of dimension k with any index I, and phi: Y -> S^k of degree one. Take B the standard unit ball in R^{k+1}, R = -1, base Y, and Phi_y(u) = <phi(y),u>. Then:

| input | soft model |
|---|---|
| R a (coarse) isometry, Lemma 1 | holds exactly |
| T-odd function with strict motion at fixed y, Lemma 2 | holds exactly |
| control map, (I), Lemma 4 | holds with G = identity |
| Lemmas 5, 6, homomorphism Psi | hold, with the honest smooth slice phi^* D(TS^k) |
| Lemma 3, contractible {y: Phi_y(u) < 0}, controlled in u | **fails** if I != 1 |
| Psi([Y]) | 2I, not 2 |

Here Psi(a_*[S^k]) = 2, since the family pulls back to D(TS^k). So Psi([Y]) = 2I by linearity. If Lemma 3 held, section 5 would give Psi([Y]) = ±2. So for I != 1 the sets phi^{-1}(hemisphere) cannot be controlled-acyclic over u.

This is consistent, and it locates the geometry. The criterion needs **both**

- a motion in u with z fixed, which (H) supplies, and
- a motion in z with u fixed, contracting hemispheres, which the triangle inequality supplies without (H).

The swap on Y x Y has the second kind of structure in the E-2 formulation and not the first. Each alone is compatible with every I.

**Degree test on manifolds.** Take Y = S^k and phi of degree d. Then Psi([S^k]) = 2d, while section 5 would give ±2. Again only Lemma 3 fails: the preimage of a hemisphere is not acyclic when |d| > 1. This is an independent check that section 5 cannot be weakened to a statement about H_k only.

**Theorem G.** No conflict. There the reflection R_m varies with the base. Here it is fixed, and the base is z.

**Flat model.** L = S^k, B the flat ball, r -> infinity: M^ = S^k x S^k with T-signature 2.

## 8. Points for a second reader

1. Lemma 6: the identification of the dual of the telescope with the telescope on the dual system. This is the least standard step.
2. Section 4: [PY] is stated for finitely generated free quadratic complexes, absolute case. I use the relative case and finitely dominated complexes, after inverting 2. An argument that reduces both to the absolute case is in `one-scale.md`, section 4. It still cites controlled splitting along a codimension-one level.
3. Section 5: gluing of the algebraic pair, which is controlled over u only. The cone direction of cone(L) is not controlled, and need not be.
4. Motions near |u| = 1 leave B. All statements are modulo a collar of width C delta. The closing piece is attached at |u| = 3/4, say.
