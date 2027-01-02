# Opus-1: controlled topology audit and the exact slice hypothesis

2 January 2027. Internal research draft, not externally reviewed. Sections 5 to 7 and 9 are from the second and third runs. **The second Busemann conjecture is still open here.**

Notation follows `collab/opus3/result.md` and `collab/astra/result.md`. The Quinn index is I(M) in 1+8Z. All homology manifolds are finite dimensional ENR integral homology manifolds unless stated otherwise.

## 1. Opus-3's Theorem A, step 4: repaired and made independent of BFMW

### 1.1 What the 2024 erratum affects

The [BFMW erratum](https://www.mathnet.ru/PresentFiles/38195/shmuel_erratum.pdf) (Ann. of Math. 200 (2024)) says that the existence of a degree one normal map M -> X was wrongly deduced from the nonconnective total surgery obstruction. It lists as out of reach the bordism calculation of homology manifolds, and it adds a Steenrod representability hypothesis to the main theorem. It states that the simply connected case, and homology manifolds homotopy equivalent to a manifold, are unchanged. [Hebestreit-Land-Weiss-Winges](https://arxiv.org/abs/2406.14677), section 3, remark (ii), extends the objection to the discussion of Quinn's obstruction in BFMW section 3.

In Theorem A a homotopy equivalence from a closed manifold to D is given, so the reduction exists and this objection does not apply. The text of BFMW Theorem 3.1(iv) still does not state the needed claim for an arbitrary sequence, and Remark 3.2 is a sketch. I therefore replace the citation.

### 1.2 Proposition (limits of manifolds)

Let n >= 5. Let D be a closed connected orientable ENR homology n-manifold. Suppose that there are closed topological n-manifolds M_k and delta_k-equivalences phi_k: M_k -> D over D, with delta_k -> 0. Then there is a cell-like map from a closed topological n-manifold onto D. In particular I(D) = 1.

*Input.* [Pedersen-Quinn-Ranicki, Theorem 1](https://arxiv.org/abs/math/0111269): for a finite dimensional compact metric ANR B and n >= 4 there is eps_0 > 0, and for 0 < eps < eps_0 there is delta > 0, such that for every compact n-manifold N and every (delta,1)-connected f: N -> B the sequence

    H_{n+1}(B;L) -> S_{eps,delta}(N,f) -> [N,bd N; G/TOP,*] -> H_n(B;L)

is exact. Here B is an arbitrary finite dimensional compact ANR, so D itself may be used. The base object N is a manifold, so no Spivak reduction is involved. The number delta depends on B, n and eps, but not on N. The stability part also has separate treatments by Pedersen-Yamasaki and Ranicki-Yamasaki.

*Step 1, uniqueness.* Given eps, take delta from the theorem for B = D. Let M, N be closed n-manifolds with delta'-equivalences phi_M, phi_N to D, where delta' is a small fixed fraction of delta. A homotopy inverse psi_N, corrected by homotopy extension on the subcomplex, shows that phi_N is (delta,1)-connected. The map g = psi_N phi_M: M -> N is a delta-equivalence over D. So (M,g) is an element of S_{eps,delta}(N,phi_N).

Write L<1> -> L -> K(L_0(Z),0) for the cofibration of spectra, with L connective as in the cited theorem. By duality on N the last map in the sequence is H_n(N;L<1>) -> H_n(N;L), followed by the isomorphism induced by phi_N. Its kernel is a quotient of H_{n+1}(N;Z) = 0, so it is injective. Hence the normal invariant of g is trivial, and (M,g) lies in the orbit of (N,id) under H_{n+1}(D;L). In the same way [N x I, boundary; G/TOP] = H_{n+1}(N;L<1>) -> H_{n+1}(D;L) is onto, because the next term H_{n+1}(N;Z) vanishes. An obstruction realised by a normal map to N x I that is a homeomorphism on the boundary acts trivially on (N,id). So there is a homeomorphism h: M -> N with phi_N h eps-homotopic to phi_N g, hence within eps + 2 delta' of phi_M.

*Step 2, limit.* Pass to a subsequence with errors eps_k satisfying sum eps_k < infinity, and get homeomorphisms h_k: M_k -> M_{k+1} with d(phi_{k+1} h_k, phi_k) < eps_k. Put f_j = phi_j h_{j-1} ... h_1: M_1 -> D. These converge uniformly to a map f. Each f_j is a delta_j-equivalence with inverse psi'_j.

*Step 3, f is cell-like.* It is onto, since the image of f_j is delta_j-dense and M_1 is compact. Let y be in D and U a neighbourhood. Choose neighbourhoods V of y and U_0 with closure in U, such that V contracts in U_0. For large j and a smaller V' we have f^{-1}(V') in f_j^{-1}(V), and a neighbourhood of f_j^{-1}(closure U_0) of f_j-size delta_j lies in f^{-1}(U). On f_j^{-1}(V) the inclusion is homotopic to psi'_j f_j by tracks of f_j-size < delta_j. The contraction of V in U_0, composed with psi'_j, then has f_j-image within delta_j of U_0. So f^{-1}(V') is null-homotopic in f^{-1}(U). Hence every f^{-1}(y) is cell-like. A resolvable homology manifold has index one. QED

**Conclusion for Theorem A.** Step 4 of `collab/opus3/result.md` is correct with this proposition in place of the BFMW citation. D = Sigma L is simply connected, hence orientable. Opus-3's steps 1 to 3 provide exactly the required delta_k-equivalences. The remaining external inputs are PQR Theorem 1 (with stability), Quinn's theorem that a resolvable homology manifold has index one, and Fujioka-Gu Corollary 1.2. Neither the erratum nor arXiv:2406.14677 touches them.

**Remark.** The manifolds D_k are homotopy spheres, hence homeomorphic to S^n for n >= 5. So Theorem A reduces to: an exotic D receives no delta-equivalence from S^n once delta < delta(D).

## 2. What the slice Z -> L must satisfy

Let X' = X x R^{k+1-n} with k >= 6 even, L = S(c,r), I(L) = I(X). For m in L let E_m = B(m,e), with reflection R_m. Neon-5's slice is Z = {(m,a): d(m,a) <= e, Phi_m(a) = 0}, where Phi_m(a) = d(c,a) - d(c,R_m a), and T(m,a) = (m,R_m a). The involution is free off the centre section.

### 2.1 Smooth maps, and why ENR is not needed

A map f: E -> S of locally compact finite dimensional spaces is *Z-smooth* if it is cohomologically smooth for sheaves of complexes of abelian groups, as in [Land-Volpe](https://arxiv.org/abs/2607.00236), Definition 2.19 and Theorem B. Such maps are stable under every base change and under composition. If S is a homology manifold, then E is a cohomology manifold of the expected dimension. No ENR assumption on E is used.

**Lemma 2.1.** Let E and S be ENR homology manifolds and f: E -> S continuous. Suppose that for every x in E and every neighbourhood U of x there are neighbourhoods V in U of x and S' of f(x) such that, for all s in S', the set V ∩ f^{-1}(s) is nonempty and the restriction of reduced Cech cohomology from U ∩ f^{-1}(s) to V ∩ f^{-1}(s) is zero. Then f is Z-smooth.

*Proof.* Use compact U, and f_U: U -> S. By proper base change the hypothesis says that the cones of Z -> R(f_U)_* Z, restricted to S', form a pro-system whose maps are zero on cohomology sheaves. These cones have uniformly bounded amplitude. A composition of sufficiently many such maps is zero, by truncation. So {R(f_U)_* Z} is pro-isomorphic to the constant sheaf Z near f(x). By the projection formula the same holds for {R(f_U)_* f^*M} and M, with a number of steps independent of M. Taking stalks at x, it follows that f^* commutes with products and with internal Hom. So f^* has a left adjoint satisfying the projection formula, and by Land-Volpe Theorem B the unit is f-suave, universally. Finally f^! Z is invertible, since E and S are homology manifolds: it is the orientation sheaf of E twisted by the inverse of that of S, in degree the difference of dimensions. QED

**Lemma 2.2 (motion criterion).** Let q: E -> L be Z-smooth, where E is an ENR and the fibres of q are locally contractible uniformly over L. Let Phi: E -> R be continuous. Suppose that near {Phi = 0} there is a continuous fibrewise motion H_t, |t| <= t_0, with H_0 = id, q H_t = q, Phi(H_t z) > Phi(z) for t > 0, and Phi(H_t z) < Phi(z) for t < 0. Then (q,Phi): E -> L x R is Z-smooth near {Phi = 0}. Hence {Phi = 0} -> L is Z-smooth, of relative dimension one less.

*Proof.* Near a point take a fibrewise contraction K_lambda of a small V in U_0. On a compact neighbourhood g(t) = min(Phi(H_t z) - Phi(z)) is positive for t > 0. Fix a small t and then V so small that Phi oscillates by less than g(t) along K_lambda. In a fibre, first move z along H_s for 0 <= s <= t, and then along H_t K_lambda z. This contracts V ∩ {Phi >= s_0} inside U ∩ {Phi >= s_0}, for all s_0 and uniformly over L. Use negative t for {Phi <= s_0}. Two steps of the Mayer-Vietoris sequence of the closed cover {Phi >= s_0}, {Phi <= s_0} kill the reduced cohomology of small level sets. These level sets are nonempty, because H_{t} and H_{-t} take the centre to both sides. Apply Lemma 2.1, then base change along L x {0} -> L x R. QED

For the free boundary of Z the same criterion is needed for Phi_m restricted to the spheres S(m,e), with a motion inside those spheres.

The motion need not be T-equivariant, nor monotone between two positive times. It **must keep m fixed**. Motions that move the midpoint only control the total space.

### 2.2 The divisibility statement

**Proposition 2.3.** Let Z -> L be a compact oriented T-family of relative dimension k, with Z-smooth interior and Z-smooth free bicollared boundary. Then F(Z) = I(L) b with b in Z[1/2]. If F(Z) is a signed power of two, then I(L) = 1.

*Argument.* Embed L in a compact polyhedral neighbourhood K with a retraction K -> L, and pull the family back to K. In H_k(L;L^s(Z)) one has [L] = I(L) a_*[S^k] + b_0, where a has degree one and b_0 comes from a point. Augmentation gives b_0 = 0, because L and S^k have signature zero. Represent the homology by symmetric Poincare cycles over K. Smoothness makes the pullback of a cycle, and of a cobordism of cycles, again self-dual, with free boundary where required. The family is proper and smooth, so its fibre cohomology is perfect and locally constant, and the signatures are finite. Hence F(Z) = I(L) F(Z_a). The quotient of the boundary of Z_a defines a class in H_{2k-1}(BC_2;L^s(Z)). Its reduced part is 2-primary torsion, so F(Z_a) is in Z[1/2].

*Status.* The dictionary between self-dual sheaves and symmetric Poincare cycles is used here as known. Opus-3 is writing that step in detail. This argument uses neither a TOP reduction, nor Johnston-Ranicki Corollary 1.6, nor ENR fibres. Update: `collab/opus3/divisibility.md`, Theorem R, now supplies this step. I have since audited it (`audit-R-P.md`): it is correct with the fixes stated there. Theorem G of `collab/opus3/multiscale.md` shows that the midpoint slice of Track E-2 is not smooth in general, so this section is no longer a route to the general conjecture.

## 3. What cannot replace smoothness

**Proposition 3.1.** The equivariant homotopy type of the free boundary determines F at best modulo 8: every multiple of 8 occurs as a difference.

*Proof.* Let (N,T) be a compact 2k-manifold with free boundary involution and P = (boundary N)/T, with pi_1(P) = C_2, k >= 4 even, and T orientation preserving. For every j the group L_{2k}(Z[C_2]) contains an element of multisignature (8j,0), which is how the Browder-Livesay invariants of fake projective spaces are realised. Wall realisation gives a free normal bordism W from P to P' whose other end is a homotopy equivalence P' -> P, with s_T of the double cover of W equal to 8j. The rho invariants of the two boundaries therefore differ by 8j up to sign. The free T-spaces are equivariantly homotopy equivalent, and their maps to the base agree up to homotopy. QED

Consequences.

1. **Homotopy pullbacks and approximate fibrations do not suffice.** From them one knows g^*Z only up to fibre homotopy equivalence. Then F(a) is known at best modulo 8, and the relation F(id) = I F(a) is empty modulo 8 because I = 1 mod 8.
2. **The total space of Z_id does not suffice.** For every closed even homology sphere Y, including the exotic ones of BFMW, the swap on Y x Y has s_T = 2, and a neighbourhood of the diagonal has a T-invariant retraction to the diagonal. Every ingredient except smoothness over Y is present. So F(id) = 2 and a homology-manifold total space carry no information about I. In particular the level-changing motion on W in Track F-1, which moves the midpoint, gives V_full and total spaces but not pullbacks.
3. **Stabilisation does not suffice.** The full ball family E over L is smooth unconditionally, but it is pulled back from a contractible ball of X', and its relative dimension k+1 is odd. The corresponding groups L_*(Z[C_2],-) are 2-torsion. Only the T-antisymmetric codimension one slice carries the Euler number 2. I tried to replace it by pairs of polar caps in S(m,e), which are smooth unconditionally. That fails: the resulting slice class is ambiguous by a Browder-Livesay index in 8Z, and the required correction 2(I-1) lies in 8Z.
4. **Higher cyclic groups do not help.** The centre mid(mid(a,a'),mid(b,b')) is C_4-invariant and smooth on X'^4, and (a,b) -> (b,R_m a) is a smooth C_4-family on E x_{X'} E, free off the section, with no slice. Both are pulled back from contractible X', so over L they contribute zero. The tangent family of L is stably trivial, and only its Euler class is nonzero.

**Corollary 3.2 (conditional on 2.3).** Suppose X is a counterexample. Then for every c, every admissible r, and every T-antisymmetric continuous Phi whose slice closes up with F = 2, the map Z -> L fails to be Z-smooth. By Lemma 2.2 no fibrewise two-sided level-changing motion exists near the zero level. So a counterexample has genuinely critical points of Phi_m on {Phi_m = 0} for **all** small e, and not just at one scale.

Track E-2 was thereby reduced to one geometric statement (later refuted as a general statement by Opus-3, Theorem G): find one sphere L, one e > 0 and one T-antisymmetric Phi with F = 2 that has a fibrewise two-sided motion near its zero level.

## 4. Homogeneous or unique tangents force a manifold

Here X is a finite dimensional classical G-space, n = dim X >= 5. A *weak tangent* of X is a proper pointed Gromov-Hausdorff limit T of (X, lambda_k d, x_k), with lambda_k -> infinity and lambda_k rho(x_k) -> infinity, where x_k stays in a compact set.

**Lemma 4.1.** Every weak tangent T has covering dimension at least n.

*Proof.* Suppose dim T <= n-1. Let eps > 0 be small. Cover the closed ball of radius 2 in T by finitely many open sets of diameter < eps and order at most n. Shrink the cover to closed sets C_j. By compactness there is eta > 0 such that the eta-neighbourhoods of the C_j have the same nerve N, so dim N <= n-1. For large k, a Gromov-Hausdorff approximation pulls these neighbourhoods back to an open cover of B = B(x_k,1) in X_k = (X, lambda_k d), with nerve in N and mesh < 2 eps. A partition of unity gives u: B -> N. Send each vertex to a point of its set, and extend over simplices by geodesic coning in the normal ball. This gives v: N -> X_k. The map vu is within C_n eps of the identity, and short geodesics give a homotopy. For small eps the homotopy keeps S = S(x_k,1) away from x_k, and v maps the subcomplex N' of all simplices that carry points of u(S) into X_k minus x_k. So the map H_n(B,S) -> H_n(X_k, X_k - x_k), which is an isomorphism of copies of Z by the radial structure, factors through H_n(N,N') = 0. Contradiction. QED

**Theorem 4.2.** If some weak tangent T of X is finite dimensional and isometrically homogeneous, then X is a topological n-manifold.

*Proof.* T is a proper length space, so it is locally compact, connected and locally connected. Its isometry group is locally compact and acts transitively and effectively. By the theorem of Montgomery and Zippin on transitive actions on finite dimensional, connected, locally connected spaces, T is a topological manifold of some dimension m (this is the step used in Le Donne, section 3.4; I did not consult the book itself). By Lemma 4.1, m >= n, so T contains an embedded closed n-disk. By `astra/result.md`, section 8 (pointed limits of blow-ups), X is not a counterexample. QED

**Theorem 4.3.** Suppose that some closed ball B in X is a doubling metric space. Let mu be a doubling measure on B. If the set of interior points x of B at which Tan(X,x) has exactly one element up to isometry is not mu-null, then X is a topological n-manifold.

*Proof.* A complete doubling metric space carries a doubling measure (Vol'berg-Konyagin, Luukkainen-Saksman). By [Le Donne, Theorem 1.4](https://arxiv.org/abs/1012.2210), at mu-almost every point of that set the unique tangent is isometric to a manifold G/H with an invariant distance, where G is a Lie group and H is compact. In particular it is finite dimensional and isometrically homogeneous. At interior points the tangents of B and X agree. Apply Theorem 4.2. QED

Remarks.

- This is not covered by `PACKING.md`. Doubling allows any finite Hausdorff dimension. A tangent of topological dimension n and Hausdorff dimension larger than n, such as a Carnot group, is permitted and still gives a manifold.
- **What a counterexample must do.** For every closed ball B of X, either B is not doubling, or for every doubling measure on B the blow-ups at almost every point of B fail to converge. In the second case the geometry oscillates at arbitrarily small scales almost everywhere.
- Le Donne's Theorem 1.1 holds without uniqueness: at almost every point, Tan(X,x) is closed under change of base point. That does not give a homogeneous member, and I have no argument that produces one.
- The theorem does not prove uniqueness of tangents. Doubling is not automatic either: `collab/opus2/result.md`, Theorem 1, gives a straight affine G-space on R^n with no doubling open set.

**Lemma 4.4 (resolvable tangents).** If a finite dimensional weak tangent T has a nonempty open subset of Quinn index one, then X is a manifold.

*Proof.* T is a homology n-manifold (`collab/opus2/result.md`, Lemma 2.1, audited in section 9). An open U in T of index one is resolvable (Quinn), and U x R^2 has the disjoint disks property (Daverman), so it is a manifold (Edwards). The l^2 product X x R^2 is a G-space and T x R^2 is a weak tangent of it, containing an (n+2)-disk. By `astra/result.md`, section 8, X x R^2 is a manifold. So I(X) = 1, and X is a manifold. QED

So in a counterexample every finite dimensional weak tangent is nowhere resolvable. An n-disk in T is not needed.

**Addendum to 4.2 (bi-Lipschitz groups).** In Theorem 4.2 it is enough that a group of uniformly K-bi-Lipschitz homeomorphisms acts transitively on T. Its closure is locally compact by Arzela-Ascoli, and the Montgomery-Zippin step applies.

**Proposition 4.5 (self-similar tangents).** Let T be proper, and suppose there is one ratio q in (0,1) such that every y in T is the fixed point of a surjective homothety D_y: T -> T of ratio q. Then T is isometrically homogeneous.

*Proof.* The map g_k = (D_y)^k (D_o)^(-k) is an isometry with g_k(o) = (D_y)^k(o) -> y. Since T is proper, a subsequence converges to an isometry taking o to y. QED

*Corollary.* Let B be a doubling ball with doubling measure mu. Suppose that for a non-null set of x every element of Tan(X,x) has a homothety of ratio q about its base point, with q depending only on x. Then X is a manifold. Indeed, by Le Donne, Theorem 1.1, for mu-almost every such x and every T in Tan(X,x) all re-pointings (T,y) are in Tan(X,x). Apply 4.5 and 4.2. QED

## 5. Energy, entropy and the affine gap

Notation: J_{y,s}(q) is the point of [y,q] at distance s d(y,q) from y. All sets lie in a small normal region where geodesics are unique and extend uniquely.

### 5.1 The affine gap

**Theorem 5.1.** For every n >= 5 there is eps(n) in (0,1) with the following property. Let X be a G-space of dimension n that is not a manifold, x in X, and s <= eps(n) rho(x). Then there are a segment [y,z] in B(x,s), with midpoint m, and a point a in S(x, s/eps(n)) such that

    |d(a,m) - (d(a,y) + d(a,z))/2| >= eps(n) s.

*Proof.* Otherwise there are non-manifolds X_k of dimension n, points x_k and scales s_k <= rho(x_k)/k, such that the defect is < s_k/k for all segments in B(x_k,s_k) and all a in S(x_k, k s_k). Let T be the ultralimit of (X_k, sqrt(k)/s_k d, x_k), based at o. Let F be the set of ultralimits b of the functions (sqrt(k)/s_k)(d(a_k,.) - d(a_k,x_k)) with a_k in S(x_k, k s_k). The rescaled defect is at most k^(-1/2). So every b in F takes the mean value at the limit m of the midpoints of [y_k,z_k].

Put Theta(y) = (b(y))_{b in F}, in l^oo(F). It is 1-Lipschitz. Given y, z, let a_k be the point where the extension of [y_k,z_k] beyond z_k meets S(x_k, k s_k). Its b satisfies b(y) - b(z) = d(y,z). So Theta is an isometric embedding. Its image is closed, because T is complete. It contains the midpoint of any two of its points. It contains 2 Theta(z) - Theta(y), by extending [y_k,z_k] to twice its length. So the image is a closed affine subspace, and T is a Banach space.

If dim T < n, then T is proper, and Lemma 4.1 applies: its proof uses only the normal ball structure of the approximating spaces, which may vary. This is a contradiction. So T contains an n-disk. By `astra/result.md`, section 8 (ultralimit version, which also allows the spaces to vary), infinitely many X_k are manifolds. Contradiction. QED

### 5.2 A measure criterion

Let mu be a Radon measure on a normal region, doubling on small balls, and fix a radius R_0. Condition **(AC)**: for every eps > 0 there is delta > 0 such that, for all y, all s in (0,1] and all Borel A in B(y,R_0),

    mu(A) <= delta mu(B(y,R_0))   implies   mu(J_{y,s}(A)) <= eps mu(B(y,s R_0)).

**Lemma 5.2.** Suppose there are N, c, C > 0 with mu(B(y,t)) >= c t^N and mu(J_{y,s}(A)) <= C s^N mu(A). Then mu is doubling and (AC) holds. There is no relation assumed between N and n.

*Proof.* mu(B(y,s R_0)) = mu(J_{y,s} B(y,R_0)) <= C s^N mu(B(y,R_0)), so mu is Ahlfors N-regular. (AC) is immediate. QED

**Theorem 5.3.** If some normal region of X carries a doubling measure of full support satisfying (AC), then X is a manifold (n >= 5).

*Proof.* Scale so that R_0 = 1. Let D be a compact ball with room around it.

*Energy.* For a 1-Lipschitz f on [0,1],

    sum_{j>=1} 4^j int_0^{1/2} |f(t) - 2 f(t + 2^{-j-1}) + f(t + 2^{-j})|^2 dt <= C.

Extend f to a compactly supported Lipschitz function and use Plancherel: 4^j |1 - exp(i x 2^{-j-1})|^4 is at most C min(x^4 4^{-j}, 4^j), and the sum over j is at most C x^2. Apply this to f(t) = d(a, w(t)), w(t) = J_{p,t}(q), d(p,q) <= 1, and integrate over a, p, q. The j-th term tends to 0 as j -> oo. So there are t_j in [0,1/2] for which the integral over (a,p,q) alone tends to 0. Put y = w(t_j) = J_{q,1-t_j}(p) and s_j = 2^{-j}/(1-t_j). Then w(t_j + 2^{-j}) = J_{y,s_j}(q). Define

    g_j(a,y,q) = s_j^{-1} |d(a,y) - 2 d(a,J_{y,s_j/2}(q)) + d(a,J_{y,s_j}(q))|.

*Change of variable.* For fixed (a,q), the set of y in B(q,1/2) with g_j > eps is contained in the image under J_{q,1-t_j} of a set of p. By (AC) with centre q, small sets of p give small sets of y. So g_j -> 0 in measure on {(a,y,q): d(y,q) <= 1/2}. Hence there are eps_j -> 0 such that the set Bad_j = {g_j > eps_j} has measure at most eps_j.

*Choice of scale and base point.* Let M_j -> oo and R_j -> oo so slowly that all finitely many doubling and (AC) losses below are absorbed, and put r_j = s_j/M_j. By doubling, int mu-average over y' in B(y,R_j r_j) of h(y') dmu(y) <= C int h. So there is y_j such that, integrating over a and q and averaging over y' in B(y_j,R_j r_j), the measure of Bad_j is at most C eps_j. Let G_j be the set of a for which the remaining average over (y',q) is at most sqrt(eps_j). Its complement has measure at most C sqrt(eps_j).

*Limit.* Fix a nonprincipal ultrafilter. Let T be the limit of (X, r_j^{-1} d, y_j). It is proper by doubling. Let F be the set of limits b of r_j^{-1}(d(a_j,.) - d(a_j,y_j)) with a_j in G_j, and F_0 a countable dense subset of F for locally uniform convergence.

Let y, z be in T and take finitely many elements of F_0, given by a^1_j, ..., a^i_j in G_j. For most y' near y_j-representatives of y, the set of q that is bad for one of the a^l, or not in G_j, has measure tending to 0. By (AC) with centre y', its images under J_{y',s_j} and J_{y',s_j/2} have measure tending to 0 relative to B(y',s_j). Since M_j grows slowly, they are also negligible relative to balls of radius eta r_j about representatives of z, for every eta > 0. So there are y' near y and good q in G_j with z' = J_{y',s_j}(q) near z, and likewise good q with J_{y',s_j/2}(q) near z. For the first choice, the midpoint m' of [y',z'] satisfies

    |d(a^l,y') - 2 d(a^l,m') + d(a^l,z')| <= eps_j s_j = eps_j M_j r_j = o(r_j).

Let eta -> 0 and i -> oo diagonally. We get m in T with b(m) = (b(y)+b(z))/2 for all b in F_0, hence for all b in F. The second choice gives w in T with b(z) = (b(y)+b(w))/2 for all b in F. Taking a = q in the first choice gives b in F with b(y) - b(z) = d(y,z), since z' lies on [y',q]. Here the rescaled distance from y' to q tends to infinity for z different from y.

So Theta = (b)_{b in F} embeds T isometrically onto a closed affine subspace of l^oo(F), as in 5.1. T is proper, so it is a finite dimensional normed space. Apply Theorem 4.2. QED

What is used is that geodesic homotheties do not concentrate measure. The opposite inequality mu(J(A)) >= c s^N mu(A), of measure contraction type, is not what is needed here.

### 5.3 Zoom entropy

Let B be a doubling ball in X with doubling measure mu, mu(bd B) = 0. Let 𝒯 be the compact metrisable space of isometry classes of pointed proper length spaces (Y,y) with the corresponding uniform doubling constant. Let Z_s(Y,d,y) = (Y, e^s d, y). Let Q_t be the law of (X, e^t d, x) for x distributed by mu on B. A **zoom measure** is a limit P of (1/K) int_0^K Q_t dt along some K -> oo. It is Z-invariant, and P-almost every Y is a weak tangent of X.

**Lemma 5.4 (quasi-Palm).** P lifts to a law of measured spaces (Y,m,y), with m doubling of full support. If P(A) = 1, then for almost every (Y,m,y) and for m-almost every y', (Y,y') is in A.

*Proof.* Normalise m(B(y,1)) = 1 and take limits in the compact space of pointed measured spaces. For G >= 0 bounded and continuous on doubly pointed spaces, supported on d(y,y') <= R, Fubini gives

    E_{Q_t} int G(Y,y,y') dm(y') <= C_R E_{Q_t} int G(Y,y',y) dm(y') + o(1).

The constant compares mu(B(x,e^{-t})) with mu(B(x',e^{-t})) by doubling. The error comes from points within R e^{-t} of bd B. The inequality passes to the averages and to the limit. It is an inequality between finite measures on the space of doubly pointed spaces, so it holds for Borel G. Take for G the indicator of {d(y,y') <= R, (Y,y') not in A}. The right side is zero. QED

**Theorem 5.5.** Let X have dimension n >= 5. If for some doubling ball some zoom measure P has entropy zero for Z_1, then X is a manifold. More precisely, if X is a counterexample, then almost every ergodic component of every zoom measure has positive entropy.

*Proof.* *Asymptotic pairs.* Put S = Z_{-1}. For y, y' in the same Y the spaces S^i(Y,y) and S^i(Y,y') differ only in the base point, and the two base points are at distance e^{-i} d(y,y'). So their distance in 𝒯 is at most C e^{-i} d(y,y').

*Partitions.* For each point of a countable dense set in 𝒯, almost every radius u satisfies sum_i P(the e^{-i/2}-neighbourhood of the sphere of radius u) < oo. Indeed the function u -> P(ball of radius u) is monotone, so the integral over u in a bounded interval of the i-th term is at most 2 e^{-i/2}. Choose countably many such balls that separate points, and let xi_1 < xi_2 < ... be the finite partitions they generate. By Borel-Cantelli, for almost every (Y,y) and each l, S^i(Y,y) is at distance more than e^{-i/2} from the boundary of xi_l for all large i. So for every y' in Y, generic or not, S^i(Y,y) and S^i(Y,y') have the same xi_l-name for i >= i_0(y,y',l).

*Zero entropy.* Then xi_l is, modulo null sets, measurable with respect to the names of S^i, i >= k, for each k. So there are Borel functions f_{l,k} and a set A with P(A) = 1 on which xi_l(Y,y) = f_{l,k}((xi_l(S^i(Y,y)))_{i>=k}) for all l and k. By Lemma 5.4, for almost every (Y,y) and m-almost every y', both (Y,y) and (Y,y') lie in A. Take k >= i_0. The two arguments of f_{l,k} agree, so xi_l(Y,y) = xi_l(Y,y') for all l. Hence (Y,y) and (Y,y') are isometric as pointed spaces.

The set of y' with this property is the orbit of y under Iso(Y). It is closed, since Y is proper, and it has full m-measure, so it is Y. Y is doubling, hence finite dimensional. Theorem 4.2 applies.

*Ergodic components.* Let E be the invariant set of points whose ergodic component has entropy zero, and suppose P(E) > 0. The component of a generic point is determined by the averages of continuous functions along S^i. These agree for asymptotic points. So for almost every (Y,y) in E and m-almost every y', (Y,y') is in E. Hence Lemma 5.4 holds for P conditioned on E, and the argument applies to it. QED

**Exceptional partners.** The identity xi = f(past) holds only off a null set, so an asymptotic partner (Y,y') that is not generic gives no information. The proof never uses one. Generic partners have full m-measure in Y by Lemma 5.4, and the remaining y' are reached because isometry orbits are closed. Without Lemma 5.4 the argument would fail. It cannot be run for an arbitrary zoom-invariant measure on 𝒯, for example one carried by limits at a single point of X.

**What it gives.** Unique, periodic, almost periodic or distal zooming has entropy zero. I have no argument that excludes positive entropy, and I do not expect one from recurrence alone.

## 6. Local convexity

**Setting.** X is any G-space. No dimension assumption is made. K is a compact convex subset of a normal region, with interior. A function f: K -> R is *quasiconvex* if f(w) <= max(f(y),f(z)) for w in [y,z]. It has *no flat spot* if it is not constant on any nonempty open subset of int K.

**Theorem 6.1.** Let x_0 be in U, U convex, U in int K, x_0 in int U, and let r > 0 be small, with B(x_0,2r) in int K. Suppose that for every z in S(x_0,r) there is a continuous quasiconvex function f on K without flat spots such that f(z) < f(x_0). Then X is a topological manifold, and in particular finite dimensional.

**Lemma 6.2 (semistrictness).** Let f be continuous and quasiconvex on K without flat spots, y in K, z in int K, f(z) < f(y) = t. Then f(w) < t for every w in the open segment (y,z).

*Proof.* Let N in int K be a neighbourhood of z with f < t on N. For w' near w, extend [y,w'] beyond w' in the ratio given by w. The endpoint is near z, so it is in N. Hence f <= t on a neighbourhood of w. Suppose f(w) = t. Extend [z,w] slightly beyond w to a point w^+ of that neighbourhood. There is no flat spot, so there are w_i -> w^+ with f(w_i) < t. Extend [w_i,w] beyond w by the length d(w,z). The endpoints z_i converge to z by unique extension, so f(z_i) < t for large i. Then f(w) <= max(f(w_i),f(z_i)) < t, a contradiction. QED

*Proof of Theorem 6.1.* By compactness of S(x_0,r) there are finitely many such functions f_1, ..., f_N and an open O in int U containing x_0 such that for every x in O and every z with d(x,z) = r some i has f_i(z) < f_i(x). Put A_i(x) = {y in U: f_i(y) < f_i(x)}, a convex set.

**(0) Separation.** Let x be in O and y in U, y different from x. Then f_i(y) > f_i(x) for some i. Indeed, extend [y,x] beyond x by r to z, and take i with f_i(z) < f_i(x). If f_i(y) < f_i(x), quasiconvexity fails at x. If f_i(y) = f_i(x), Lemma 6.2 gives f_i(x) < f_i(y), a contradiction.

**Construction.** I build disjoint nonempty index sets I_1, ..., I_s and nonempty open sets O = W_0, W_1, ..., W_s, each contained in the previous one. Put C_0(x) = U and

    C_q(x) = {y in U: f_i(y) = f_i(x) for all i in I_1, ..., I_q}.

The properties for x in W_q are:

- (a) C_{q-1}(x) ∩ (intersection of A_i(x), i in I_q) is empty;
- (b) for every proper subset J of I_q, C_{q-1}(x) ∩ (intersection of A_i(x), i in J) is nonempty.

**(1) Claim.** If x is in W_q, y in C_{q-1}(x), and f_i(y) <= f_i(x) for all i in I_q, then equality holds for all i in I_q. So C_q(x) = {y in C_{q-1}(x): f_i(y) <= f_i(x), i in I_q}, and by induction C_q(x) is convex.

Suppose J = {i in I_q: f_i(y) < f_i(x)} is nonempty. Put J' = I_q - J. If J' is empty, y itself contradicts (a). Otherwise, by (b), there is z in C_{q-1}(x) with f_i(z) < f_i(x) for i in J'. Take w in (y,z) close to y. For i in J, f_i(w) < f_i(x) by continuity. For i in J' this holds by Lemma 6.2. Also w is in C_{q-1}(x) by convexity. This contradicts (a).

**(2) Coordinates.** Let E_q = R^{I_q}/R(1,...,1) and Psi_q(x) = class of (f_i(x))_{i in I_q}. If x, y are in W_q, y is in C_{q-1}(x) and Psi_q(x) = Psi_q(y), then (f_i(y)) - (f_i(x)) = c(1,...,1). Exchange x and y if necessary, so that c <= 0. By (1), c = 0. Hence the fibres of Psi^(q) = (Psi_1,...,Psi_q) on W_q are the sets C_q(x) ∩ W_q.

**(3) Psi^(q) is open on W_q.** Let x be in W_q and V a neighbourhood of x. For p <= q and i in I_p, use (b) to pick z_i in C_{p-1}(x) with f_l(z_i) < f_l(x) for all l in I_p other than i. By Lemma 6.2 and convexity z_i may be moved along [x,z_i] as close to x as desired. Let Delta_p be the simplex with vertex set I_p. Iterated geodesic joins of the z_i give a continuous map sigma_p: Delta_p -> C_{p-1}(x). On the face opposite i, f_i < f_i(x), by quasiconvexity. If |I_p| = 1, let sigma_p = x. Define

    G: Delta_1 x ... x Delta_q -> V,   G = mid(sigma_1, mid(sigma_2, ... mid(sigma_{q-1}, sigma_q))).

Choose sigma_q first, then sigma_{q-1} much closer to x, and so on. I claim that if the coordinate in Delta_p is on the face opposite i, then f_i(G) < f_i(x), and f_l(G) > f_l(x) for some l in I_p.

To see this, first replace sigma_1, ..., sigma_{p-1} by x. The inner point mid(sigma_{p+1}, ...) is in C_p(x), where f_i = f_i(x), and f_i(sigma_p) < f_i(x). So Lemma 6.2 gives the first inequality for mid(sigma_p, inner), and it survives the midpoints with x. The resulting point is in C_{p-1}(x), so (1) gives the second inequality. Both are strict on a compact set of parameters, so they persist when sigma_1, ..., sigma_{p-1} are close enough to x.

Let H = Psi^(q) G - Psi^(q)(x), with components H_p in E_p. Let T_p: Delta_p -> E_p be the standard affine isomorphism onto a simplex, taking the barycentric coordinates to their class. It is zero only at the barycentre. On the face opposite i the i-th coordinate of T_p is the smallest one. In (1-v) T_p + v H_p, the i-th coordinate is v(f_i(G) - f_i(x)) <= 0, and for v > 0 the l-th coordinate is positive. So this class is nonzero for all v in [0,1]. Hence H and (T_1,...,T_q) are homotopic as maps from the boundary of the product of simplices to (E_1 x ... x E_q) - 0, and the degree is ±1. So H covers a neighbourhood of 0, and Psi^(q)(V) contains a neighbourhood of Psi^(q)(x).

**(4) Inductive step.** Suppose stage q-1 is done, and let R be the set of unused indices. By (0), if x is in W_{q-1}, y is in C_{q-1}(x) and y is different from x, some i in R has f_i(y) > f_i(x). If R is empty, C_{q-1}(x) = {x} and the construction stops. Otherwise, for J in R nonempty, let

    P_J = {x in W_{q-1}: C_{q-1}(x) ∩ (intersection of A_i(x), i in J) is empty}.

By (0), P_R = W_{q-1}. Note that x itself is in no A_i(x).

P_J is closed in W_{q-1}. Let x_k -> x with x_k in P_J, and suppose y is in C_{q-1}(x) with f_i(y) < f_i(x), i in J. By Lemma 6.2, y may be moved along [y,x] into W_{q-1}. By (3) for q-1, there are y_k -> y in W_{q-1} with Psi^(q-1)(y_k) = Psi^(q-1)(x_k). By (2), y_k is in C_{q-1}(x_k), and f_i(y_k) < f_i(x_k) for large k. Contradiction. For q = 1, take y_k = y.

Let I_q be a set J of smallest cardinality for which P_J has nonempty interior. Let W_q be the interior of P_{I_q} minus the finitely many P_J with |J| < |I_q|, which are closed with empty interior. Then (a) and (b) hold. For J empty, (b) holds because x is in C_{q-1}(x).

**(5) End.** The construction stops after at most N stages, with C_s(x) = {x} on W_s. By (2) and (3), Psi^(s) is a continuous, injective, open map from W_s to a finite dimensional vector space. So W_s is a topological manifold. G-spaces are topologically homogeneous, so X is a manifold. QED

**Corollary 6.3 (Fujioka-Gu, Theorem 1.1).** If small balls of X are convex, X is a manifold.

*Proof.* By their Lemma 2.2 the radius may be taken uniform on an open set. Let K and U be small concentric balls. The function f = d(z,.) is quasiconvex on K. It has no flat spot, since it decreases strictly along [x,z]. And f(z) = 0 < f(x_0). QED

**Remark.** The proof of 6.1 uses the segments [y,z] only through continuity, convexity of K and U, and unique continuous prolongation. So the quasiconvex functions may be taken with respect to the segments of any other G-metric on a neighbourhood in X.

This proof uses neither Ivanov's Helly theorem nor invariance of domain for homology manifolds, and it gives finite dimensionality at the same time.

**Theorem 6.4 (locally convex G-spaces).** Suppose X has a nonempty open set V in which every compact convex set C has arbitrarily small compact convex neighbourhoods. Then X is a topological manifold.

*Proof.* Take x_0 in V, a small compact convex neighbourhood K of x_0 in V, and a compact convex neighbourhood U of x_0 in int K. Interiors below are relative to K. Intersecting with K gives:

- (N) if C is compact convex in K and O is a relatively open set containing C, there is a compact convex D with C in int D and D in O.

*Urysohn functions.* By (N), between C and D with C in int D one can insert E with C in int E and E in int D. So a family of compact convex sets indexed by a subset of R, each in the interior of the later ones, extends to a dense set of indices, and g(y) = inf{q: y in C_q} is continuous and quasiconvex. In particular, if z and x are different, there is a continuous quasiconvex g on K with g(z) < g(x).

*Genericity.* Let 𝓕 be the set of continuous quasiconvex functions on K. It is closed in C(K), so it is a Baire space. For an open ball B' in int K, let 𝓕(B') be the closed set of f in 𝓕 that are constant on B'. I show that it has empty interior. Then a generic f in 𝓕 has no flat spot. Since f(z) < f(x_0) is a nonempty open condition, Theorem 6.1 applies.

Let f = t on B' and eta > 0. Put A = {f <= t - eta} and D = {f <= t + eta}. If A is empty, take for A a point of B' and replace B' by a smaller ball not containing it. Then A and B' are disjoint and B' is in D. Let 𝓒 be a maximal chain of compact convex sets between A and D. By maximality 𝓒 is closed under closures of unions and under intersections.

*Claim: some E in 𝓒 meets B' and does not contain it.* Otherwise let C^- be the closure of the union of the members disjoint from B', and C^+ the intersection of the members containing B'. Then C^- is disjoint from B', C^+ contains B', and no compact convex set lies strictly between them. Take q in C^+ - C^-. By (N) there is a compact convex neighbourhood D' of C^- not containing q. C^+ is connected, so D' ∩ C^+ is strictly larger than C^-. It is strictly between, a contradiction.

Let b be in B' - E. We have {f <= t - 2 eta} in int A (or this set is empty) and A in E in D in {f < t + 2 eta}. By (N) there is a compact convex E' with E in int E', E' in {f < t + 2 eta}, b not in E'. Use the sets {f <= q} for q < t - 2 eta and for q > t + 2 eta, together with {f <= t - 2 eta} at level t - 2 eta, E at level t, and E' at level t + eta. Fill in the remaining levels. The resulting g is in 𝓕 and |g - f| <= 4 eta. Also g <= t at a point of B' ∩ E, and g(b) >= t + eta. So g is not constant on B'. QED

**The exact obstruction.** The stated question was whether "small sets have small convex hulls" suffices. That condition gives (N) for points only. The proof needs (N) for the sets that occur in a chain from {z} to a set excluding x_0, that is, a continuous quasiconvex function separating z from x_0. From (N) for points one gets the first small convex set D_0 around z. I have no argument that D_0 has a convex neighbourhood that is not much larger. This would follow from a finite Caratheodory number together with (N) for hulls of finitely many points, and neither is known for a general G-space.

So the answer is: yes under (N) for compact convex sets, or under the weaker separation hypothesis of 6.1. It is open under (N) for points. In a general G-space I do not know whether any nonconstant quasiconvex function exists near a point.

**Consequence.** In a counterexample every nonempty open set contains a compact convex set without small convex neighbourhoods. Moreover, for every admissible K, U, x_0, r some z in S(x_0,r) has f(z) >= f(x_0) for every continuous quasiconvex f on K without flat spots.

## 7. One symmetric or almost-odd point

Let R = R_c, L = S(c,r), e < r/10.

**Proposition 7.1.** If |d(u,z) + d(Ru,z) - 2r| <= eta e for all u in B(c,e), z in L, then |d(Ru,Rv) - d(u,v)| <= 2 eta e on B(c,e).

*Proof.* Extend [u,v] beyond v to z in L. Then d(u,z) - d(v,z) = d(u,v). The hypothesis for u and v gives d(Rv,z) - d(Ru,z) >= d(u,v) - 2 eta e, so d(Ru,Rv) >= d(u,v) - 2 eta e. Apply this to Ru, Rv. QED

**Proposition 7.2 (almost-odd points need not exist).** For every n >= 2 there is a normed G-space in which the almost-odd condition with eta < 1 fails at every centre c, every r and every e.

*Proof.* Take ||x|| = |x|_2 + |x_1|. It is strictly convex, so segments are the unique geodesics. Let z - c be a multiple of the second basis vector with norm r, and u - c a multiple of the first with norm e. Then |u-c|_2 = e/2, and ||z - u|| = ||z - (2c - u)|| = (r^2 + e^2/4)^(1/2) + e/2. So the defect is at least e. QED

Opus-2 found the same obstruction independently (`collab/opus2/almost-odd-existence.md`, Theorem 9) and proposes an averaged condition (AO).

So the sentence "a G-space cannot violate almost-oddness at every point and every scale" is false. The condition contains differentiability of the distance in all directions z, which fails for norms that are not smooth. The scale invariant condition without this defect is

    (AS)   |d(Ru,z) - d(u,Rz)| <= eta e   for u in B(c,e), z in S(c,r), with r/e fixed.

It holds with eta = 0 in every normed space and at every point where R_c is an isometry of B(c,2r). For fixed n and fixed r/e, an ultraproduct argument shows that the following are equivalent: "there is eta(n) such that (AS) at one point implies manifold", and "if an ultralimit of rescaled n-dimensional G-spaces X_k satisfies (AS) with eta = 0 for the limit relation of R, then X_k is a manifold for most k". I did not prove either.

**A slice for (AS).** For fixed c and z in L put J_z = {u in B(c,e): d(u,z) = d(u,Rz)}. Moving u towards z lowers d(u,z) - d(u,Rz) strictly, by the triangle inequality and unique extension, and z is fixed. By Lemma 2.2, J -> L is Z-smooth near c in **every** G-space. If R is an isometry near c, then J is R-invariant; this is Opus-2-old's case.

In general, let E(u) = d(u,z) + d(u,Rz) - 2r, which is between 0 and 2 d(u,c). Moving u by v towards z lowers the difference by at least 2v - E(u), since d(.,z) + d(.,Rz) >= 2r at the new point. Let P be the projection to J_z along the motion, towards z or towards Rz, and tau = P R. Under (AS), for u in J_z the difference at Ru is at most 2 eta e, so the move has length at most d(u,c) + eta e. Since d(u,Ru) = 2 d(u,c),

    d(tau(u), u) >= d(u,c) - eta e.

So tau: J_z -> J_z is a fibrewise map fixing c (when the small ball is chosen with room for the move) and without fixed points outside a core of radius eta e. Also tau^2 = P R P R is fibrewise homotopic to P R R = id.

**The missing step.** tau is an involution only up to homotopy, and (AS) says nothing inside the core. Theorem R needs an involution. **Correction:** an earlier version said that a homotopy coherent C_2-structure, free off the core, would be enough. It is not: on an exotic homotopy sphere the family pr_1 near the diagonal has one. See `audit-R-P.md`, section 5. The workable route keeps T = 1 x R_c exact and weakens the slice instead (`audit-R-P.md`, section 6, and `collab/opus3/controlled.md`).

### 7.3 Can tangents produce such a point?

*What energy gives.* Let gamma be one geodesic and alpha any probability measure on the points a. By the energy estimate in 5.3, for almost every t and alpha-almost every a, the blow-ups of d(a,.) at gamma(t) are affine along the blow-up of gamma. This needs no measure on X. It concerns one line through the base point, and a fixed countable or alpha-generic set of a. (AS) concerns all u near c. To pass from one line to all directions one needs a measure on geodesics, invariant under the geodesic flow, for which small sets of directions at c stay small after the homothety to scale e. That is condition (AC). Under (AC), Theorem 5.3 already gives a normed tangent, and every point of it is symmetric.

*What recurrence gives.* Invariance under zoom and change of base point cannot produce a symmetric point.

**Proposition 7.4.** The one element family {H x R^(n-3)}, H the Heisenberg group with its Carnot-Caratheodory metric, is closed under zoom and change of base point and has entropy zero. No point o of it admits an isometry g fixing o with d(u,gu) = 2 d(u,o) for all u.

*Proof.* Dilations and left translations give the first statement. For H x R^(n-3), let u = (0,0,t) be on the centre of H, o the origin, and h(t) = d(o,u) = c |t|^(1/2). Isometries of H x R^(n-3) fixing o are, up to the choice of coordinates, automorphisms that commute with dilations (for H itself they act by O(2) on the horizontal plane, and by ±1 on the centre). They preserve the commutator subgroup, hence the centre line of H. So gu = (0,0,±t), and d(u,gu) is 0 or c |2t|^(1/2) = 2^(1/2) d(u,o). Neither is 2 d(u,o). QED

The description of the isometries fixing o is the known theorem that isometries of Carnot groups are affine (Hamenstadt, Kishimoto, Le Donne-Ottazzi), quoted from memory. This example is homogeneous, so Theorem 4.2 covers it if it ever occurs as a tangent. It shows that symmetry has to come from unique prolongation in X and not from the dynamics of tangents. I do not know whether H x R^(n-3) is a weak tangent of a G-space.

**Result for item 3.** A symmetric point in a weak tangent follows from (AC). It does not follow from energy along single geodesics or from recurrence. Even if one is found, the step "tau is an involution up to homotopy" is open.

## 8. Status

| Item | Status |
|---|---|
| Theorem A, step 4 (section 1) | proved from PQR Theorem 1, including stability |
| Lemmas 2.1, 2.2 | proved |
| Proposition 2.3 | follows from Opus-3's Theorem R, now audited in `audit-R-P.md` (correct with stated fixes); not a route to the general case |
| Proposition 3.1 and consequences | proved; item 4 is a remark about the constructions listed |
| Lemma 4.1, Theorems 4.2, 4.3, Lemma 4.4, Proposition 4.5 | proved from `astra/result.md` section 8 and the cited theorems |
| Theorem 5.1 (affine gap) | proved from Lemma 4.1 and `astra/result.md` section 8 |
| Theorem 5.3 (measure criterion) | proved, same inputs |
| Theorem 5.5 (zoom entropy) | proved, same inputs and standard entropy theory |
| Theorem 6.1, Corollary 6.3, Theorem 6.4 (local convexity) | proved; self-contained apart from topological homogeneity of G-spaces and, for 6.3, Fujioka-Gu Lemma 2.2 |
| Local convexity at points only | open; obstruction stated in section 6 |
| Propositions 7.1, 7.2 | proved |
| (AS) at one point implies manifold | open; gap stated in section 7 |
| Proposition 7.4 | proved from the quoted description of isometries of Carnot groups |
| Second Busemann conjecture | **open** |

Read in the source: PQR Theorem 1, the BFMW erratum, Le Donne (introduction and section 3.4), Fujioka-Gu sections 1 to 3. Quoted from memory: Montgomery-Zippin, Vol'berg-Konyagin and Luukkainen-Saksman, Quinn, Edwards, Daverman, entropy facts, isometries of Carnot groups. Two web searches found no earlier version of Theorem 6.1 or 6.4. That is not a proof of novelty.

No code was run for this note. All statements are proofs or citations, and none has been reviewed by a second reader.

## 9. Audit of Opus-2, Lemmas 2.1 and 2.2

**Lemma 2.1: correct.** In step (c) the image of A(r_1) -> A(r_3) equals the injective image of C_k(r_2), so it is Z. The direct limit as r -> 0 of H_*(T, T - U(p,r)) is H_*(T, T - p). The limit of A equals the limit of these images, and the maps between them are surjections Z -> Z. One point should be stated: k depends on the finite set of radii used, and infinitely many radii are handled by one k for each block of five.

**Lemma 2.2: correct.** The points asked about:

- *Lifting.* It has a short proof, so the citation can be dropped. G' is second countable, so take a sequence N_1 > N_2 > ... with intersection 1. The maps of Lie algebras Lie(G'/N_j) -> Lie(G'/N_i) are surjective for j > i. So a vector at level i lifts step by step to a compatible sequence. This is a one-parameter subgroup of the inverse limit, which is G'.
- *Orbit regularity.* The orbit need not be locally closed, and the proof does not use that it is. G'/K -> T is a continuous injection, so it is an embedding on compact pieces, and only a compact piece is used. Recurrence of the orbit is harmless, since u_chi(gx), for g near 1 and chi supported near N, evaluates u only on that piece. The equality dim G'x = dim Gx follows from the countable sum theorem, because compact pieces are closed in T.
- *Averaging.* chi concentrates at N and not at 1. This is harmless because the function on the orbit is pulled back from G'/KN and N is normal.
- *Box.* F(Psi_v^{-1} p) is C^1 in v, with derivative jointly continuous in (v,p). This is what the inverse function theorem with parameters needs, and uniqueness of v(p) makes the two maps mutually inverse.

With Lemma 4.4 above, Theorem 2 of Opus-2 extends as follows: if T contains an open set R^m x S with S x R^j of Quinn index one for some j, then X is a manifold. The bound dim S <= 2 is one way to ensure this.
