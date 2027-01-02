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

*Proof.* (a) For fixed u != c let z move towards Ru, or towards u. As above d(u,z) - d(Ru,z) is strictly monotone near its zero level. Use [O] Lemma 2.2. The retraction of (b), with parameters, shows that W'' is a fibrewise retract of an open subset of a product. So it is an ENR with uniformly locally contractible fibres.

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
