# Opus-1: audit of Theorem R and Theorem P, and a one-sphere version

2 January 2027. Internal, not externally reviewed. **The second Busemann conjecture is still open here.** Audited: `collab/opus3/divisibility.md` sections 1 to 3 against the text of Ranicki-Weiss ([RW], `collab/opus3/dl/rw/rw.txt`), and `collab/coord-lead/one-good-point.md`. I did not audit `collab/opus2-old/result.md` and I do not use its agreement as evidence. Nothing was run; this is a reading and proof audit.

## 0. Verdict

Both survive. No step is wrong beyond repair. The fixes are F1 to F7 below. Theorem P also has a shorter Step 5, and there is a version that needs one sphere S(c,a) instead of a germ at u = c (section 5).

| Step | Verdict |
|---|---|
| Lemma 1, item 1 (generators) | correct after F1 |
| Lemma 1, item 2 (holim and duals) | correct after F2 |
| Lemma 1, item 3 (L-homology) | correct |
| Pair statement | wrong as worded, correct after F3 |
| [Y] and the local index | correct, with one cited identification (F4) |
| Formula (1) | correct |
| (P1), (P2), Theta | correct; coherence of the symmetry written out in 2.1 |
| (P3) | correct after F5 |
| Lemma 2 | correct |
| Theorem R | correct after F3 and F5 |
| Theorem P, definition of good | must be strengthened, F6 |
| Theorem P, Steps 1, 2, 3 | correct after F6 |
| Theorem P, Step 4 (W proper over an interval) | correct |
| Theorem P, Step 5, value as a signature | statement correct, proof missing, supplied in F7 |
| Theorem P, Step 5, lam = ±1 | correct; lam != 0 is enough |

## 1. Lemma 1 and the pair statement

**F1. Generators.** [RW] Definition 4.10 generates D by the cosheaves of f: Delta^k -> X, that is by f_* omega of a simplex, and not by f_* Z. These generate the same thick subcategory: omega_Delta[-k] is the fibre of Z_Delta -> Z_{bd Delta}, and bd Delta is triangulated by smaller simplices. For a compact ENR K with retraction r: P -> K of a polyhedron and inclusion j, Z_K -> r_* Z_P -> r_* j_* Z_K = Z_K is the identity, so f_* Z_K is a retract. Also, [RW] work in the homotopy category HC' = C/C''. Their free objects are representable functors on O(X), so HC' is a full subcategory of functors O(X) -> D(Z), and Definition 3.5 is the cosheaf condition. Verdier duality between sheaves and cosheaves then applies. With this, item 1 is correct.

**F2. The exchange of holim and duals.** Let E, E' be in D_A. By [RW] Lemma 5.5 the product E^c ⊠ E'^c is the limit over pairs K in V, K compact, V open, of RGamma(K;E) ⊗ RGamma_c(V;E'). Fix K and let V shrink to K. By finiteness condition (i) the system P_V = RGamma_c(V;E') has the property that P_V -> P_V' factors through a perfect complex Q whenever the closure of V is in V'. There is a natural map

    P_V ⊗ M -> Hom(P_V^dual, M),   P_V^dual = RGamma(V;DE').

It is a pro-isomorphism. An inverse up to one step is Hom(P_V^dual,M) -> Hom(Q^dual,M) = Q ⊗ M -> P_V' ⊗ M. Here V runs through a countable cofinal system, because A is metrisable. So the limits agree, including lim^1. This needs V to shrink with K fixed. It would fail for a limit in which V is fixed. The index category of pairs allows it, since every K in V has V_1 with K in V_1 and the closure of V_1 in V.

Next, the limit over K in V of Hom(RGamma(V;DE'),RGamma(K;E)) is Hom(DE',E): write RGamma(V';E) = lim_{K in V'} RGamma(K;E) and use that for fixed K in V the poset of V' with K in V' in V is directed. So item 2 is correct as a statement about groups.

*What is missing in the draft:* L-theory needs the C_2-equivariance of this identification. Lemma 5.5 is not symmetric. Use the symmetric model of [RW] Definition 5.2 instead. Restriction to K_1 x K_2 with K_1 ∩ K_2 in V gives a map

    RGamma_Delta(A x A; E ⊠ E') -> RGamma_c(V;E)/RGamma_c(V - K_1;E) ⊗ RGamma_c(V;E')/RGamma_c(V - K_2;E'),

since the support condition confines sections to V x V. It is natural and commutes with the exchange of factors. It is the equivalence above by the computation on generators. So both quadratic functors agree, and the form on the sheaf E^dual corresponds to the cycle on the cosheaf of E.

The nondegeneracy criterion matches [RW] Lemma 7.1 and Corollary 7.2: colim_K of the duals of C(U,U-K) is the cosheaf of the Verdier dual.

**Item 3.** Lemma 8.1, Theorems 8.2, 8.3 and the sentence after Remark 8.4 say what is quoted, for X an ENR. Correct.

**F3. Pairs.** The sentence "the quotient D_A/D_{A'} consists of restrictions to A - A'" is not correct. Restriction to A - A' is well defined on the Verdier quotient but need not be fully faithful: f^{-1}(A') can be any closed subset of a simplex, for instance a Cantor set, and then sections over the complement do not extend to germs. Two facts are needed and both are true.

1. *The objects of D_A supported on A' are those of D_{A'}.* Let F be such an object, rho: O -> A' a retraction of a neighbourhood. By [RW] Lemma 4.14 there is C in D_O mapping to F, an equivalence over a neighbourhood V of A'. Since F vanishes off A', C splits as F plus an object supported in O - V. So F is a retract of C, and F = rho_* F is a retract of rho_* C, which is in D_{A'}.
2. *A form that is nondegenerate over A - A' has a class in the cofibre.* Its cone is in D_A with support in A', so by 1 it vanishes in D_A/D_{A'}. The localisation theorem gives the cofibre, up to control in K_0, which disappears after inverting 2.

For null-homotopies over an open set O, such as in Lemma 2, define H^lf(O;L) as the limit over relatively compact open V in O of L(D_A/D_{A-V}). For V inside V' the map between the two terms factors through sheaves on a neighbourhood of V. So the limit does not see the failure of full faithfulness, and every use in Theorem R is of this form.

**F4. The fundamental class and the index.** On a small open V the Spivak fibration is trivial, and transversality to a point in a proper map gives a degree one normal map f: N -> V from a manifold. This is local and is not affected by Hebestreit-Land-Weiss-Winges. In D^lf_V, f_*[N] = [V] + K with K the kernel form. N has local value one by [RW] 9.1 to 9.3. K is quadratic, and the symmetrisation L_0 -> L^0 is multiplication by 8. So the local value J of [Y] is in 1 + 8Z, and J = 1 if and only if the local quadratic obstruction vanishes, if and only if Y is resolvable.

- *The sign convention does not matter.* Whether Quinn writes J or 2 - J, the proof of Theorem R uses only J = 1 mod 8 and "J = 1 implies resolvable".
- *Cited, not in [RW]:* that the local obstruction in the sheaf model is Quinn's obstruction in controlled quadratic L-theory. [RW] Remark 8.8 only says "we expect" the quadratic refinement. I regard the identification as standard, but it is an input and should be listed as one.

**Formula (1).** H_k(Y;L) = L_0 + L_k through local value and augmentation, since Y has the homotopy type of S^k. Correct. It does not require [Y] to be computed any further.

## 2. T-families

**2.1 Symmetry of x ∪ T^*y.** Let b be the form on p^*F. It is invariant under the exchange s and under T ⊗ T, coherently: F is pulled back from U, where T is trivial, and p^! Z = Z[k] is an invertible sheaf in one degree, so an equivariant structure is a homomorphism C_2 -> ±1. So b is a fixed point for the group generated by s and T ⊗ T. The form b_T = (1 ⊗ T)^* b is then fixed by (1 ⊗ T)^{-1} s' (1 ⊗ T) for s' in this group, and s itself is of this form, with s' = s(T ⊗ T). So b_T is coherently symmetric. Nondegeneracy is clear.

**F5, (P3).**
- *Open case:* correct. The pullback of an open subset of U x W to K is open in K x W, which is an ENR.
- *Slice case:* the Mayer-Vietoris triangle is right, and what is needed is that {Phi >= 0} and {Phi <= 0} pull back to ENRs over every ENR K. This is a local property. It follows from a motion that is strict **at all nearby levels**: a point with Phi < 0 small moves until Phi = 0, and by strictness the hitting time is unique and continuous. So {Phi >= 0} is locally a neighbourhood retract of an ENR. With information at the zero level only, the hitting time need not be continuous.
- *The slice need not be an ENR,* but [RW]'s L-homology is a homology theory only for ENRs. So push everything forward to the ambient space E^+/T, which is an ENR. Lemma 2 applies there, because T is free on E^+ minus the section.

**Lemma 2: correct.** On the free part q_* p^*F = F' ⊗ R, and R with the form <g,h> = 1 for h = Tg is a self-dual local system on RP^N. It acts through r in H^0(RP^N;L), which is the signature of [[0,1],[1,0]], that is 0, for N even and after inverting 2. Null-homotopies of r form a torsor under L_1 = 0. The null-homotopy is a null-homotopy of r, not of the class, and the same r is used for the family and for M. So no choice enters the comparison.

## 3. Theorem R

**Correct with F3, F5.** The steps are: theta(M) is trivialised over the complement of Fix by r = 0; so it lifts to H_{2k}(Fix;L), canonically; the lift depends on the germ only; Theta gives a homomorphism Psi from H_k(Y;L) by the same construction; the germ of p^* of the form of Y is the form of E, since p^* omega_Y = omega_E[-k]. Then s_T(M) = Psi([Y]) = J Psi(a_*[S^k]).

Remarks.
- Psi is additive because p^* is exact and the null-homotopy is multiplication by a fixed null-homotopy of r. Nothing quadratic in F occurs.
- The quotation of Jaworowski is used only for M/T to be an ENR. It is not needed in Theorem P: there the ambient space is B x (B/R), and B/R is an open cone on S(c,r)/R, the quotient of an ENR by a free involution.
- The result rests on Lemma 2.1 of `opus56/result.md` for smoothness. I rechecked it: the acyclicity hypothesis is on fibres, so it is stable under base change, and omega_E = f^* omega_S ⊗ f^! Z shows that f^! Z is invertible when E and S are homology manifolds.

## 4. Theorem P

**F6. The definition of a good point.** It asks for Phi(w,u_t) < 0 < Phi(w,u_{-t}) only when Phi(w,u) = 0. Lemma 2.2 and F5 need Phi(w,u_t) < Phi(w,u) < Phi(w,u_{-t}) for all (w,u) near (w_0,c). With the weaker version a point with Phi slightly positive can cross zero and return, and I have no proof that the slice is smooth. Use the strong form. Both examples of good points satisfy it.

**Step 1: correct.** The monotonicity in w holds at all levels |Phi| < 2|u|. Equality in the triangle inequality puts w_t on both segments, so u and Ru lie on one ray from w and |Phi(w,u)| = d(u,Ru) = 2|u|. So the strong form is automatic for u != c. At u = c the required statement is that (w,Phi) is smooth, which gives that W is a homology manifold and that j_* Z_A is constant on the closure.

**Steps 2, 3: correct.** R acts freely on a homology k-sphere with k even, so its degree is -1.

**Step 4: correct.** Put U = B - c. The class theta(W) is in H^lf_{2k+1}(W/T;L). Off the fixed set it is trivialised by r = 0, so it lifts to H^lf_{2k+1}(Fix;L), and h is proper on Fix. Pushing the lift forward by h is the same as pushing theta(W) forward. This gives a homomorphism Psi: H^lf_{k+1}(U;L) -> H^lf_{2k+1}((0,rho);L) = L_{2k}, natural in the same way as before. Compactness of M is used nowhere else in Theorem R. Here U = S(c,r) x (0,rho), so [U] = I a_*[S^k x (0,rho)] by (1) and suspension.

**F7. The value as a signature, with no constructibility.** Let P = h_* q_* Z_W on the interval, s its class in L_{2k}, J any open subinterval, delta a generator of H^1_c(J).

*Claim.* beta(x,y) = <x ∪ T^*y ∪ h^*delta,[W]> on H^k(W_J;Q) has finite rank and signature s. The same is true on the image of H^k(W_{J'}) -> H^k(W_J) for every open J' containing J.

*Proof.* Replacing P by 2P plus a hyperbolic object H(Q) with [Q] = -[P] in K_0(rD)/K_0(D), we may assume P in D, by Thomason's theorem. This multiplies both sides by 2. By [RW] Corollary 4.15, P can be cut near an interior point of J: there is P_- -> P which is P to the left of the cut and 0 to the right. Its algebraic boundary Sigma is a self-dual perfect complex of dimension 2k, and its signature is s, by the definition of the boundary map H^lf_1(J;L) -> H_0(pt;L). Let V = H^k(Sigma;Q), with its nondegenerate form. Let A_± in V be the images of the cohomology of the two halves J_± of J, and K_± in V the images of the cohomology with supports away from the outer end. Duality over Q identifies H^{k+1}(J_±,Sigma) with the full dual of the group with compact supports. So A_± = K_±^perp, and K_± in A_± is isotropic. By Mayer-Vietoris the image of H^k(W_J) in V is A_+ ∩ A_- = (K_+ + K_-)^perp, and beta is pulled back from V. For a subspace S of a nondegenerate space V, sign(S^perp) = sign(V) - sign(S). For S = K_+ + K_-, a sum of two isotropic subspaces, sign(S) = 0. So the signature is s. For the second statement, beta on H^k(W_{J'}), with delta supported in J, is pulled back from H^k(W_J) and has signature s by the first. QED

**Step 5, cohomology: correct.** N is an interval times a join of two homology k-spheres, so H^k(N_J) = H^{k+1}(N_J) = 0 for J = (0,b). On A the motion of w to u lowers Phi weakly and ends on the graph D. The class x is simply the pullback of a generator of H^k(S(c,r)) under the direction of u, which is defined on all of A.

**Step 5, the form: correct.** beta(x,T^*x) = 0, because x ∪ x extends to the closure of A. So beta = lam Id on the span of x and T^*x, k being even, and its signature is 2 sign(lam). **Only lam != 0 is needed.**

**Step 5, lam = ±1: correct.** I rechecked the three chains. C = (y ∪ h^*delta) ∩ [cl TA, W] has dimension k+1 and boundary z, and C.TD = ±y(TD_t) = ±1. In cl A, z is rationally homologous, after enlarging J, to x(z) D_t = lam D_t. The chain e has boundary D_t: the track (p,p_s) misses TD, since p_s = Rp is impossible on the ray of p; the part L_t x [c,v_0] misses TD, since |v| < t; and B(c,t) x {v_0} avoids (c,c) and meets TD once, with local number ±1, because TD is a graph over the first factor. The cycle lam e - C + (chain in cl A) lies in N, where H_{k+1} = 0, and TD is a proper cycle. So lam = ±1.

**Conclusion.** Theorem P holds with F3 to F7, given the cited results.

## 5. Soft objects

I looked for a homology manifold of arbitrary index that satisfies all inputs used.

| Object | What holds | What fails |
|---|---|---|
| Y exotic, M = Y x Y, T = swap, base Y, T-invariant retraction p of a neighbourhood of the diagonal | everything in Theorem R except (P1); s_T = 2 | p is not Z-smooth |
| Same with p = pr_1 | (P1), closed M, s_T = 2; p T is homotopic to p | T does not preserve the fibres |
| Opus-3's Phi_y(u) = <phi(y),u>, phi: Y -> S^k of degree one | (P1) to (P3), exact T, motion in u with y fixed | contraction of {y: Phi_y(u) < 0}, that is the motion in w and the retraction A -> D. Value 2I, as Theorem R predicts |

No object satisfies everything, and by Theorem R none can. I checked the third one against the closed manifold M = Y x S^k with T(y,v) = the rotation of v by pi about the axis phi(y). There T^* = 1 on H^k(M), so s_T = 0. The fixed set is the two graphs of ±phi, with opposite local contributions ±2I. This is consistent with linearity and with the smooth case.

The inputs are therefore tight: exactness of T on the fibres, smoothness in u over w, and the contraction in w over u are each necessary.

**Consequence for my (AS) idea. Correction.** In `result.md` section 7 I wrote that "a coherent C_2-structure on the family that is free off the core" would be enough. That is false. On an exotic homotopy sphere Y the smooth family pr_1 near the diagonal has as its punctured germ a spherical fibration that is stably trivial with Euler number 2. The kernel of pi_{k-1}(G_k) -> pi_{k-1}(G) is cyclic, generated by TS^k, whose Euler number is 2. (Quoted from memory, from Haefliger's comparison of (G,O) and (G_k,O_k).) So the punctured germ is fibre homotopy equivalent to S(TS^k), and it carries a coherent, free, fibrewise antipodal C_2-action. It is the second object in the table. So "tau is an involution up to homotopy" cannot be closed by homotopy coherence. Extra metric input on tau would be needed at every step, and I know of none.

**So the easier gap is the other one: exact T = 1 x R_c with an approximate slice.** Opus-3 holds the controlled version (`controlled.md`, Theorem C), where the remaining parameter is a one-scale index. I did not repeat that. The next section removes something else, the condition at u -> c, and keeps everything exact.

## 6. Theorem P' : one sphere is enough

Setting of Theorem P: dim X' = k+1, k >= 6 even, R = R_c, Phi(w,u) = d(w,u) - d(w,Ru). Fix 0 < a <= alpha with alpha + 4a well inside a normal ball. Put S = S(c,a) and V = {w: alpha < |w| < alpha + 3a}. For w in V let H_w = {v in S: Phi(w,v) <= 0}.

**Theorem P'.** Suppose that for some such c, a, alpha:

1. near each (w_0,v_0) in V x S with Phi(w_0,v_0) = 0 there is a continuous motion (w,v,t) -> v_t **in S**, with w fixed, such that Phi(w,v_t) < Phi(w,v) < Phi(w,v_{-t}) for small t > 0;
2. H_w is acyclic for every w in V.

Then X is a manifold.

No condition is imposed on u at distance different from a. In particular nothing is asked as u -> c.

*Proof.* **The function.** For u != c let u^ be the point of S on the ray from c through u. R preserves rays, so (Ru)^ = R(u^). Put F(w,u) = |u| Phi(w,u^) and F(w,c) = 0. F is continuous and F(w,Ru) = -F(w,u). Let b be in (0,a), and let K_0 = {(w,c): |w| <= alpha}. Put N = {(w,u): |w| < alpha + 3a, |u| < 3a} - K_0, h(w,u) = max(|u|, |w| - alpha), W = {F = 0} and A = {F < 0} in N. Then h: N -> (0,3a) is proper and T-invariant. K_0 is a compact contractible ball, so N_(0,b) and N_(0,b+2a) have the homology of S^{2k+1}.

**W off u = c.** Keep u fixed and move w towards u^ or away from it. By Step 1 of Theorem P with u^ in place of u, F changes strictly. So (u,F) is smooth near W there.

**W at u = c.** Such points have w in V. By 1, {Phi = 0} in V x S is Z-smooth over V, and H_w is a homology k-manifold with boundary Z_w = {v in S: Phi(w,v) = 0}. H_w is acyclic, so Z_w is a homology (k-1)-sphere. Near u = c the fibre of W over w is the open cone on Z_w. The cones are uniformly contractible, so W -> V is uniformly locally acyclic at the cone points (Lemma 2.1). The stalk of the relative dualising sheaf at a cone point is that of a cone on a homology (k-1)-sphere, that is Z[k]. So W -> V is Z-smooth of relative dimension k near the section, and W is a homology (2k+1)-manifold. In the same way, A near (w,c) is a cone on the interior of H_w, which is acyclic, so j_* Z_A is constant on {F <= 0}.

**(P3).** Over an ENR K -> V, the pullbacks of {F >= 0} and {F <= 0} are ENRs: away from u = c by the motion 1, and at u = c because they contract conically.

**Steps 2 to 4** of Theorem P apply, with fixed set {(w,c): w in V} = S(c,alpha) x (0,3a) and h = |w| - alpha on it. So s = I(X) a' with a' in Z[1/2].

**The value of s.** Let J = (0,b), J' = (0,b+2a). If (w,u) is in A_J, move w to u^ along [w,u^]. The distance to u^ drops by t and the distance to Ru^ by at most t, so the path stays in A. Also |w_t| <= |w| + 2a, so it stays in h < b + 2a. It ends in D = {(u^,u): u != c}, and D is contained in A because Phi(u^,u^) = -2a. So the image of H^k(A_{J'}) -> H^k(A_J) has rank one, generated by the pullback x of a generator of H^k(S) under u -> u^. As in Theorem P, beta = lam Id on the span of x and T^*x, and by F7 it has signature s. It remains to see that lam != 0.

On D, h = |u|, because |u^| = a <= alpha. So D_t = {(u^,u): |u| = t} is a k-cycle with x(D_t) = 1, and TD = {(u^,Ru)} is a proper (k+1)-cycle in N: when u -> c it runs into K_0. The chain C of Theorem P has C.TD = ±1. I need a chain e in N with boundary D_t and e.TD = ±1. Fix rho with alpha < rho < alpha + b.

- Push w along its ray from u^ to distance rho from c. The points (w,u) have w and u on one ray, and TD has them on opposite rays, so TD is not met.
- Now |w| = rho > alpha, so u may be moved to c along its ray, and then to a fixed v_0 != c with |v_0| < b. TD lies in {|w| = a} and a < rho, so TD is not met.
- Fill S(c,rho) x {v_0} by B(c,rho) x {v_0}. This lies in N, since v_0 != c. It meets TD at the single point with Ru = v_0, w = u^. TD is the graph of a map over the second factor, so the local number is ±1.

Since H_{k+1}(N) = 0 in the range used, lam e - C + (chain in the closure of A) has intersection number 0 with TD, and lam = ±1. So s = ±2, and I(X) = 1. QED

**Remarks.**
- *Comparison with Theorem P.* P asks for a motion at all scales |u| -> 0. P' asks for a condition at one scale a. Neither hypothesis formally contains the other, since P' also asks for 2. In a smooth Finsler metric both hold for small a.
- *Priority.* Opus-2 found the same coning independently (`collab/opus2/good-points.md`, Proposition 16), with the smoothness at the cone point and without the rest of the argument in Theorem P. What is added here is that rest: the compact set K_0, the unconditional contraction of A to {(u^,u)}, the chain e avoiding K_0, and hence s = ±2.
- *Use against widgets.* P' lets one choose a freely, but a widget inside B(c,a) that is aligned with c still acts on S(c,a) through R_c. Opus-2 points out that in the space of their Theorem 14 such widgets occur at arbitrarily small scales at the bad centres, so P' does not obviously rescue those centres.
- *Stabilisation.* The hypothesis is about X' = X x R^j, not X. No stabilisation is needed if dim X is odd and at least 7. Otherwise I have not shown that the hypothesis for c in X implies it for (c,0) in X'. Opus-2 raised the same caution for Theorem P.
- *Acyclicity in 2 is not automatic.* Alexander duality on S and the symmetry R give only H~^i(H_w) = H~_{k-1-i}(H_w).
- *Other functions.* Only the following is used: a continuous G on V' x S, V' a ball about c, with G(w,Rv) = -G(w,v), a strict motion in w with v fixed near G = 0, a retraction of {w: G(w,v) < 0} to a point depending continuously on v, and 1, 2 over V.
- *Soft test.* For G = <phi(w^),v> on an exotic link, 1 and 2 hold, and the retraction in w fails. So P' is not soft either.

**What a counterexample must do.** For every c and all 0 < a <= alpha small, there is w with alpha < |w| < alpha + 3a such that either the function v -> d(w,v) - d(w,Rv) on the single sphere S(c,a) has no two-sided motion at some zero, or its nonpositive set is not acyclic.

## 7. What is open

1. Existence: one c and one pair (a,alpha) satisfying 1 and 2 in an arbitrary G-space.
2. The approximate version with a constant depending on n only. After `controlled.md` it is the bound on the one-scale index. In the form P' the annulus is replaced by the single sphere S(c,a).
3. The cited identification in F4, and the relative, finitely dominated case of Pedersen-Yamasaki in `controlled.md`, which I did not audit.
4. A second reader for section 6 and for F7.
