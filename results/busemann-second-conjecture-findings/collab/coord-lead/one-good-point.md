# One good point is enough

2 January 2027, Coord-Lead. Internal draft. Opus-2-old reached the same statement independently, with a different computation of the signature. Opus-1 audited this file and Theorem R line by line (`../../opus56/audit-R-P.md`): both hold with the fixes F1 to F7 given there. In particular F7 there proves the first sentence of Step 5, and section 6 there has a version that needs one sphere S(c,a) only. The result depends on Theorem R of `../opus3/divisibility.md` and on what that draft cites. Section 6 below (products) has not been read by anyone else. **The second Busemann conjecture is still open: the existence of a good point is not proved.**

## 1. Statement

X is a G-space of dimension n >= 5. Put X' = X x R^j with the l^2 product metric, where dim X' = k+1 is odd and k >= 6. Fix c in X', R = R_c, |x| = d(c,x), and a small ball B = B(c,rho) well inside a normal ball. R preserves |.| and R^2 = 1. For w, u in B put

    Phi(w,u) = d(w,u) - d(w,Ru).

**Definition.** c is *good* if every w_0 in B - c has neighbourhoods V of w_0 and O of c, and t_0 > 0, with a continuous motion (w,u,t) -> u_t in B for w in V, u in O, |t| < t_0, such that u_0 = u and

    Phi(w,u_t) < Phi(w,u) for t > 0,   Phi(w,u_t) > Phi(w,u) for t < 0.

This is the hypothesis of the motion criterion, Lemma 2.2 of `../../opus56/result.md`.

**Theorem P.** If X' has one good point c, then X is a topological manifold.

By section 6 it is enough that X itself has one good point.

The condition is infinitesimal at c (u -> c with w fixed) and concerns one point only. E-2 needed the slices for every m in a whole sphere L.

**Good points.**
- If R_c is an isometry near c, then c is good: d(w,Ru) = d(Rw,u), and moving u towards w changes Phi strictly, by the argument of Step 1 with the roles of w and u exchanged. This is Opus-2-old's "one symmetric point".
- In a smooth Riemannian or reversible Finsler metric every point is good, because dR_c = -1 at c.

## 2. Proof

Let N = B x B - {(c,c)}, T(w,u) = (w,Ru), h(w,u) = max(|w|,|u|). Then Phi o T = -Phi. Let W = {Phi = 0} in N and A = {Phi < 0}. So N is the disjoint union of A, W and TA. The fixed set of T on W is {(w,c) : w != c}, and T is free elsewhere. The map h: N -> (0,rho) is proper.

**Step 1. W is a homology (2k+1)-manifold.** Let (w,u) be in W.

- *u != c.* Here w != u, since Phi(u,u) = -2|u|. Let w_t be the point of [w,u] at distance t from w, and for t < 0 the point on the local prolongation beyond w. Then d(w_t,u) = d(w,u) - t. For t > 0 we have d(w_t,Ru) > d(w,Ru) - t: otherwise w_t lies on [w,Ru], so [w,u] and [w,Ru] share an initial segment, and they have equal length, so u = Ru by unique prolongation, that is u = c. For t < 0 the same argument gives d(w_t,Ru) < d(w,Ru) + |t|. The same holds at all pairs with |Phi(w,u)| < 2|u|: if the two segments share an initial piece, one contains the other and |Phi(w,u)| = d(u,Ru) = 2|u|. So near W the motion is strict at all levels. No hypothesis on X is used.
- *u = c.* Then w != c, and the motion is the one in the definition of a good point.

So Phi has local two-sided level-changing motions at every point of W. By Lemma 2.1 and 2.2 of `../../opus56/result.md` it is cohomologically smooth near its zero level, W is a cohomology (2k+1)-manifold, and j_* Z_A is Z on the closure of A in N, where j is the inclusion. Hence H^*(closure(A) ∩ V) = H^*(A ∩ V) for every open V in N.

**Step 2. Orientation.** R acts freely on S(c,r), which is a homology k-sphere with k even. Its Lefschetz number is 0, so its degree is -1. So T reverses the orientation of N. It also reverses the sign of Phi, so it preserves the orientation of W.

**Step 3. Near the fixed set W is a pullable T-family.** Put U = B - c, which is S(c,r) x (0,rho) by radial coordinates. Near {u = c} the projection (w,u) -> w makes W a family over U of relative dimension k, with section w -> (w,c), contained in the product U x B. It is the slice case of section 2 of `../opus3/divisibility.md`. By the definition of a good point, the motion keeps w fixed, which is what (P1) needs.

**Step 4. Divisibility.** Let theta(W) be the class of q_* Z_W with the form x ∪ T^*y, and push it forward by h. It lies in H_{2k+1}^{lf}((0,rho);L) = L_{2k} = Z[1/2]. Call the value s. By Lemma 2 of `../opus3/divisibility.md` the class is canonically trivial off the fixed set, so s depends only on the family of Step 3, and s = Psi([U]) for the homomorphism Psi of Theorem R, in its version for S(c,r) x interval. Since [U] = I(X) a_*[S^k x (0,rho)],

    s = I(X) a,   a in Z[1/2].

Only properness over the interval is used. There is no closed model, no cap and no corner.

**Step 5. The value of s is ±2.** Let delta generate H^1_c((0,rho)). The value s is the signature of

    beta(x,y) = < x ∪ T^*y ∪ h^*delta, [W] >   on H^k(W),

restricted from a slightly larger interval to a smaller one. (Signature is a bordism invariant of self-dual sheaves on an interval, and it has the right value on constant ones.)

*Cohomology.* By radial coordinates N is an open interval times the join S(c,r) * S(c,r), so it has the homotopy type of S^(2k+1). Mayer-Vietoris gives H^k(W) = H^k(cl A) + H^k(cl TA), and T exchanges the summands. By Step 1, H^k(cl A) = H^k(A). On A we have u != c. Move w to u along [w,u]. Along this motion d(w,u) drops by t and d(w,Ru) drops by at most t, so Phi does not increase and the path stays in A. It ends in D = {(p,p) : p != c}, which is contained in A and is fixed. There is no lower bound to respect, because A ∩ {h < b} has no boundary condition at h = 0. At the upper end |w_t| <= |w| + 2|u|, so the motion takes A ∩ {h < b/3} into A ∩ {h < b}. So, after restriction from a larger to a smaller interval, H^k(cl A) has rank one, generated by x with x(D_t) = 1, where D_t = {(p,p) : |p| = t}.

*The form.* If x, x' both extend to cl A, then x ∪ x' ∪ h^*delta extends to cl A with compact support, and W is its boundary, so the value is 0. Hence beta(x,T^*x) = 0. Also beta(x,x) = beta(T^*x,T^*x) = lam, as k is even. So beta = lam Id on a group of rank 2.

*lam = ±1.* Let TD = {(p,Rp) : p != c}, a proper (k+1)-dimensional cycle in N, disjoint from cl A. Put y = T^*x and C = (y ∪ h^*delta) ∩ [cl TA, W], a compact relative (k+1)-chain with boundary z = (y ∪ h^*delta) ∩ [W], a k-cycle in W. Then z is homologous to lam D_t in cl A, and C . TD = ± y(TD_t) = ±1. On the other hand D_t bounds a chain e in N with e . TD = ±1: shrink the second coordinate, (p,p) -> (p,p_s) with p_s on the ray cp, which never meets TD; replace L x {c} by L x {v_0} with |v_0| < t; fill by B(c,t) x {v_0}. This meets TD exactly where Rp = v_0, once, transversally in the homological sense, because TD is the graph of a homeomorphism. Since H_(k+1)(N) = 0, the closed cycle lam e - C - (chain in cl A) has intersection number 0 with TD. So lam = ±1.

Hence s = ±2.

**Step 6.** 2 = ± I(X) a with a in Z[1/2], I(X) odd and I(X) = 1 mod 8. So I(X) = 1, and X is a manifold by Quinn, Edwards and Fujioka-Gu. QED

## 3. What a counterexample has to do

At **every** c in X' the function u -> d(w,u) - d(w,Ru) fails to have the two-sided motion near u = c for some w. Moving u towards w always gives the right change, -t, in the first term. So failure means that for arbitrarily small u this motion carries Ru towards w at least as fast, and that no other motion helps.

## 4. Open: existence of a good point

Ways to weaken the hypothesis further:

1. *Other functions.* In Steps 1, 4 and 5 the distance can be replaced near u = c. Any continuous F(w,u) with F(w,Ru) = -F(w,u), which agrees with Phi off a neighbourhood of {u = c} and has the motion near u = c, gives the same conclusion. For example F = Phi plus terms averaged over nearby w, or over a measure on rays. **The freedom in F is the new flexibility compared with E-2.** Theorem E says that it cannot be enough by soft arguments alone.
2. *Another involution.* R may be replaced by any involution of a ball with one fixed point that is free elsewhere and gives the w-motion of Step 1. That step needs only Ru != u.
3. *Approximate slices.* See `almost-odd.md`.
4. *Choice of c.* One point is enough. Baire category, extremal choices and differentiability of t -> d(gamma(t),w) at most points are all allowed.

## 5. Points to attack

1. Step 5, first sentence: the value of the class on an open interval as a signature of restricted cohomology, when the pushforward is not constructible.
2. Step 4: Theorem R is stated with a closed M. I use the same proof with W proper over an interval.
3. Is N, a product of balls, an ENR homology manifold of the kind (P3) needs? I think so, because B is an ENR.

## 6. A good point in X is enough: products

Opus-2 and Opus-1 both pointed out that Theorem P asks for a good point of X' = X x R^j, and that "c good in X" was not known to give this. It does, after a change of function that does not change the set W.

**Lemma 6.1.** Let c be a good point of X, j >= 1, c' = (c,0) in X' = X x R^j, R' = R_{c'} and Phi'(w,u) = d'(w,u) - d'(w,R'u). For every w_0 != c' there are, for w near w_0 and u near c', a continuous function H(w,u) with

- H(w,R'u) = -H(w,u), and H and Phi' have the same sign at every (w,u);
- a continuous motion u_t with w fixed, u_0 = u, and H(w,u_t) < H(w,u) < H(w,u_{-t}) for small t > 0.

*Proof.* Write w = (x,s), u = (y,q), with x, y in X and s, q in R^j. Then R'u = (R_c y,-q). Put a = d(x,y), b = d(x,R_c y), D_1 = d'(w,u), D_2 = d'(w,R'u). So D_1^2 = a^2 + |s-q|^2, D_2^2 = b^2 + |s+q|^2 and

    D_1^2 - D_2^2 = a^2 - b^2 - 4 s.q.

*Case w_0 = (x_0,s_0) with s_0 != 0.* Take H = Phi'. Let v = s_0/|s_0|, keep y fixed and put q_t = q + tv. The derivative of D_1 is -(s-q_t).v/D_1 < 0 and that of D_2 is (s+q_t).v/D_2 > 0, for s near s_0 and q_t near 0. So Phi' decreases strictly. **No hypothesis on X is used here.**

*Case s_0 = 0.* Then x_0 != c, and a + b > 0 near (w_0,c'). Put

    H = (D_1^2 - D_2^2)/(a + b) = (a - b) - 4 s.q/(a + b).

It has the sign of D_1 - D_2. Replacing u by R'u exchanges a and b and changes the sign of q, so H is antisymmetric. Let y_t be the motion for the good point c and the point x, and a_t, b_t the two distances along it. Put q_t = q (a_t + b_t)/(a + b). Then

    H(w,u_t) = (a_t - b_t) - 4 s.q_t/(a_t + b_t) = (a_t - b_t) - 4 s.q/(a + b).

The last term does not depend on t, and a_t - b_t = Phi(x,y_t) is strictly monotone in the required sense. QED

**Corollary 6.2.** If X, of dimension n >= 5, has one good point, then X is a manifold.

*Proof.* Choose j >= 1 with n + j = k + 1, k >= 6 even. In the proof of Theorem P the motion near u = c' serves only to show that W = {Phi' = 0} -> w is a pullable family near the section, and that the closure of A = {Phi' < 0} has the cohomology of A. Both statements are about the sets {Phi' < 0}, {Phi' = 0}, {Phi' > 0}, which are the same for H. So Lemma 2.2 of `../../opus56/result.md` and F5 of the audit are applied to H. Away from u = c' the motion of w and the function Phi' are used as before. QED

**Remark.** At c' only the points w in X x {0} impose a condition. I do not know whether the one-sphere version (section 6 of the audit) passes to products in the same way.
