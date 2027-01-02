# Opus-2: doubling, tangents with small cohomogeneity, and light maps

Status, 2 January 2027. The second Busemann conjecture is **not** settled here. This note has one counterexample (G-space balls need not be doubling), two recognition theorems, one existence lemma for tangents, and an audit of Neon-6's No-Cantor-Fiber theorem. Internal draft, not externally reviewed.

Conventions: X is a classical G-space of dimension n >= 5 unless stated otherwise, rho is the extension radius, and P(A,t) is the largest cardinality of a t-separated subset of A. A *weak tangent* T is a proper pointed GH limit of (X, lambda_k d, x_k), with x_k in a compact set, lambda_k -> oo and lambda_k rho(x_k) -> oo. [O1] = `../../opus56/result.md` section 4. [A] = `../../astra/result.md`. "Homology manifold" means locally compact, separable metric, finite dimensional, ANR, with the integral local homology of R^n.

## 1. A straight G-space with no doubling ball

**Theorem 1.** For every n >= 2 there is a straight G-space metric d on R^n, with affine geodesics and the usual topology, such that no nonempty open subset is doubling. There is also a dense G_delta set of points x at which some sequence of blow-ups (X, lambda_k d, x), lambda_k -> oo, is not precompact.

*Construction.* Let q_1, q_2, ... be dense in R^n and let pi: R^n -> R^2 be a coordinate projection. For K_j = 4*2^j take equally spaced unit vectors u_(j,i) in R^2, i <= K_j, and choose numbers c_j < a_j < 1 with c_j = cos(2 pi/K_j). Set

    g_(j,i)(x) = clamp( (<pi(x - q_j), u_(j,i)> - a_j eta_j) / ((1-a_j) eta_j), 0, 1 ),
    d_j(x,y) = w_j * sum_i |g_(j,i)(x) - g_(j,i)(y)|,      d = |x-y| + sum_j d_j.

Choose w_j first, then eta_j, by induction:
- K_j w_j <= 2^(-j) min_(i<j) w_i / 8, and K_1 w_1 <= 1. Hence sum_(i>j) d_i <= w_j/8 everywhere.
- eta_j is so small that |x-y| + sum_(i<j) d_i <= w_j/8 on the Euclidean ball B(q_j, 2 eta_j). This is possible because the earlier terms are Lipschitz.

*It is a straight G-space.* Each g_(j,i) is a monotone function of a linear function, so each d_j is additive along affine segments. The series converges uniformly, so d is continuous and additive on segments. Since |x-y| is one summand, equality in the triangle inequality forces y to lie on the affine segment. So affine segments are the unique geodesics and prolong uniquely to lines. Also d >= |x-y| and d is continuous, so the topology is the usual one and closed balls are compact.

*It is not doubling.* Put p_(j,i) = q_j + eta_j u_(j,i) (in the plane used by pi). Then g_(j,i)(p_(j,i)) = 1, while g_(j,i) vanishes at q_j and at p_(j,k) for k != i. Hence

    d(q_j, p_(j,i)) <= (5/4) w_j,      d(p_(j,i), p_(j,k)) >= 2 w_j   (i != k).

So B(q_j, 5w_j/4) contains K_j points that are 2w_j-separated, with K_j -> oo and w_j -> 0. Every nonempty open set contains such balls for infinitely many j. The points in infinitely many of the open balls U(q_j, w_j) form a dense G_delta. At such a point, rescaling by 1/w_j gives a ball of radius 9/4 with K_j points that are 2-separated. QED

`check_star.py` evaluates the first four widgets with 60 digits (K = 8, 16, 32, 64). The largest value of d(q,p_i)/w is 1.0625 and the smallest value of d(p_i,p_k)/w is 2.0000 to four decimals.

Neon-6 found a non-doubling example independently (`../neon2/verify_nondoubling_gspace.py`), with rotational caps around one point. The extra content here is that the widgets are dense.

**Consequence.** Theorem 4.3 of [O1] cannot be made unconditional by proving that some ball is doubling: that is false for G-spaces in general. Theorem 1 gives manifolds, and has H^n locally finite by `../../neon-full/result.md` Theorem 1, so it says nothing against the conjecture.

## 2. Tangents with an isometry orbit of dimension at least n-2

**Theorem 2.** Let T be a finite dimensional weak tangent of X. If some orbit of Iso(T) has dimension at least n-2, then X is a topological n-manifold.

This extends Theorem 4.2 of [O1], where the orbit is all of T.

**Lemma 2.1 (limits).** A finite dimensional weak tangent T is a homology n-manifold.

*Proof.* Write X_k for the rescaled spaces. Balls of bounded radius in X_k are geodesically contractible inside themselves for large k.

(a) *T is an ANR.* Let f: bd(D^(m+1)) -> B(p,s) be continuous. Take a fine triangulation, move its vertex values to X_k, cone there, subdivide, and move the new vertex values back to T. This gives a vertex map into T, equal to f on boundary vertices, whose values at adjacent vertices differ by at most e_1. Repeat inside each small simplex with errors e_2, e_3, ..., with sum e_i as small as desired. Each repetition moves values by at most C_m e_i. The limit is a continuous extension of f with values in B(p, C_m s). So T is LC^m for all m. Since dim T is finite, T is an ANR.

(b) *Comparison maps.* On compact regions, nerves of fine covers and coning give u_k: T -> X_k close to the GH approximation (dim T is finite). Nerves and (a) give v_k: X_k -> T (dim X_k = n). The map u_k v_k is close to the inclusion, and is joined to it by short geodesics. The map v_k u_k is close to the inclusion, and is joined to it by a small homotopy because T is a fixed ANR.

(c) *Local homology.* Fix p in T and p_k -> p. Put A(r) = H_*(T, T - U(p,r)) and C_k(r) = H_*(X_k, X_k - U(p_k,r)). By the radial structure C_k(r) is Z in degree n, and restriction to a smaller r is an isomorphism. For r_0 > r_1 > ... > r_4 and k large, (b) and excision give maps

    C_k(r_0) -> A(r_1) -> C_k(r_2) -> A(r_3) -> C_k(r_4)

whose two-step composites are restrictions. Hence A(r_1) -> C_k(r_2) is onto and C_k(r_2) -> A(r_3) is injective. So the image of A(r_1) -> A(r_3) is Z in degree n. Restriction maps such an image onto the next one, and a surjection Z -> Z is an isomorphism. Singular chains have compact support, so H_*(T, T-p) = lim A(r) = Z in degree n. QED

**Lemma 2.2 (flow box).** Let G be a second countable, locally compact group acting continuously on a locally compact metric space T, and let some orbit Gx have finite dimension >= m. Then some point of T has an open neighbourhood homeomorphic to R^m x S, with S a closed subset of an open set of T.

*Proof.* By Gleason-Yamabe there are an open subgroup G' and compact normal subgroups N_i of G', decreasing to 1, with G'/N_i Lie. The orbit Gx is a countable union of translates of G'x, so dim G'x = dim Gx. Let K be the stabiliser of x in G'. A compact piece of G'/K is the inverse limit of its images in the manifolds M_i = G'/KN_i, because K is closed and the N_i are compact and decrease to 1. So dim M_i >= m for some i. Fix it and write N = N_i, M = M_i.

Choose one-parameter subgroups of G'/N whose velocities at the base point of M are linearly independent, m of them. They lift to one-parameter subgroups phi_1, ..., phi_m of G'. Put Psi_v = phi_1(v_1)...phi_m(v_m) for v in R^m.

*Smoothing.* For u in C_c(T) and chi in C_c(G') pulled back from a smooth function on G'/N, set u_chi(p) = int chi(h) u(h^(-1)p) dh. Since u_chi(gp) = int chi(gh) u(h^(-1)p) dh, the function v -> u_chi(Psi_v^(-1) p) is C^1, with derivatives continuous in (v,p).

*Nondegeneracy.* Let f be smooth with compact support on M. Its pullback to G'/K has compact support, because G'/K -> M has compact fibres. The orbit map embeds that compact set in T, and Tietze gives u in C_c(T) extending it. As chi concentrates at N, the functions g -> u_chi(gx) converge to f in C^1 near the base point. Using m coordinate functions for f gives F: T -> R^m for which D_v F(Psi_v^(-1) p) is invertible at v = 0, p = x, and continuous in (v,p).

*Box.* By the inverse function theorem with parameter p there are a neighbourhood U of x and delta > 0 such that, for p in U, the equation F(Psi_v^(-1) p) = F(x) has exactly one solution v(p) with |v| < delta, and v(p) is continuous. Let S be the set F = F(x) in a small neighbourhood of x. Then (v,s) -> Psi_v s and p -> (v(p), Psi_(v(p))^(-1) p) are mutually inverse homeomorphisms between a small box in R^m x S and a neighbourhood of x. QED

*Proof of Theorem 2.* Iso(T) is locally compact and second countable since T is proper. By Lemma 2.2, T contains an open set R^m x S with m >= n-2. By Lemma 2.1 and the Kunneth formula, S is a homology manifold of dimension k = n-m <= 2 (an ANR, as a retract of an open subset of T). Homology manifolds of dimension at most 2 are topological manifolds (Wilder; Bredon, *Sheaf Theory*, chapter V, section 16). So T contains an embedded closed n-disk. By [A] section 8, pointed version, X is a manifold. QED

**Corollary 2.3 (no uniqueness of tangents needed).** Suppose some closed ball B of X is doubling, with doubling measure mu. Suppose that for x in a non-null set of interior points, Tan(X,x), with the pointed GH topology, has topological dimension at most 2. Then X is a topological n-manifold. In particular this holds if Tan(X,x) is countable.

*Proof.* By Le Donne, Theorem 1.1(1) (arXiv:1012.2210), for some such x every T in Tan(X,x) satisfies (T,p) in Tan(X,x) for all p in T. T is doubling, hence finite dimensional, and has dimension n by Lemma 2.1. Let D be a closed ball of T with dim D = n. The map q: D -> Tan(X,x), q(p) = [(T,p)], is continuous, and its fibres are the intersections of D with orbits of Iso(T). Hurewicz's theorem for closed maps gives n <= dim q(D) + max dim(fibre) <= 2 + max dim(fibre). So some orbit has dimension >= n-2. Apply Theorem 2. QED

Remarks.
- Weak tangents with moving base points form a family closed under change of base point, by definition. So Theorem 2 can be used without Le Donne and without doubling: one needs one finite dimensional T for which {[(T,p)] : p in T} has dimension at most 2.
- Theorem 2 also holds when Iso(T) is replaced by any second countable locally compact group acting by homeomorphisms, for instance the similarity group. The same argument applies to X itself.
- *Why 2.* For an exotic Y of BFMW type, Y x R^m has an R^m-action with cohomogeneity dim Y >= 6, so some bound is needed. I did not study k = 3, 4, 5.
- This narrows, and does not remove, the gap in [O1]. A doubling counterexample would need families of tangents of dimension at least 3 at almost every point.

## 3. Proper weak tangents exist under finite box dimension

**Theorem 3.** Suppose some ball of X has finite lower box dimension: P(B,t_l) <= t_l^(-Q) for some Q and some t_l -> 0. Then X has a proper weak tangent. No doubling is assumed.

*Proof.* Rescale so that B = B(x_0,1) and put r = 1/10. Choose nested maximal r^k-separated sets N_k in B, all containing x_0. Let the parent of y in N_(k+1) be a nearest point of N_k, and y itself if y is in N_k. Take the tree of descendants of the node (x_0, 1). Descendants of (x,k) lie within r^k/(1-r) of x. Every net point of level > k within c r^k of x is a descendant of (x,k), where c = 1/2 - r/(1-r) > 0.38.

*Entropy.* Let X_(k+1) be uniform among the g(X_k) children of X_k. The path is determined by its endpoint, so E sum_(k<m) log g(X_k) = H(X_m) <= log |N_m|. Along a sequence of m this is at most C_0 m, with C_0 depending only on Q. Now choose k uniformly in [1,m] and use the combined probability.

*(i) All descendants.* Let n_i(x,k) be the number of descendants of (x,k) exactly i levels down. For all i and eta there is C(i,eta) with P(n_i(X_k,k) > C(i,eta)) <= eta for large m. For i = 1 this is Markov's inequality. For the step, take G with P(g > G) <= eta/3 and use C(i, eta/(4G)) at level k+1. Outside an event of probability at most eta/3 + o(1), the conditional probability of a bad child is below 1/G. Each child has probability >= 1/G when g <= G, so no child is bad, and n_(i+1) <= G C(i, eta/(4G)).

*(ii) Central steps.* Call step j central if X_(j+1) = X_j as points. This has conditional probability 1/g(X_j). Among L consecutive steps, the chance that fewer than L/2 have g <= G is at most 2C_0/log G, up to o(1). The chance of no central step together with at least L/2 steps with g <= G is at most (1-1/G)^(L/2). So for large L a window of L steps before k contains a central step with probability near 1. If step j is central, all later X_i lie within r^(j+1)/(1-r) < 0.12 r^j of X_j, so B(X_i, 0.26 r^j) is inside B(X_j, 0.38 r^j), whose finer net points are all descendants of (X_j,j).

Choose 0 = b_0 < b_1 < ... such that the window [k-b_(i+1), k-b_i) contains a central step except with probability 2^(-i-4). Choose constants C(b,l) so that n_(b+l)(X_(k-b), k-b) <= C(b,l) fails with probability at most 2^(-b-l-6). For each M, a large m gives a path and a k >= M for which all these conditions with indices at most M hold. Put x_M = X_k and lambda_M = r^(-k). For each i < M, the rescaled ball about x_M of radius 0.26 r^(-b) for some b in (b_i, b_(i+1)] has nets of mesh r^l with at most max_(b <= b_(i+1)) C(b,l) points. These bounds do not depend on M, so the rescaled spaces are precompact. Gromov's theorem gives a proper limit. All x_M lie within 0.12 of x_0, so limits taken in B and in X agree, and lambda_M rho(x_M) -> oo. QED

Limits of the theorem. It does not show that the limit is finite dimensional. That would be needed for Theorem 2. I do not know whether every finite dimensional G-space has a ball of finite lower box dimension.

## 4. Audit and repair of Neon-6's No-Cantor-Fiber theorem

**The stated method has a gap.** "Baire + Cantor tree" cannot be enough. The Cantor function from the Cantor set onto [0,1] has fibres of at most two points and image with interior, and its domain contains no arc. Some homology-manifold input is required. With that input the theorem is true, and the assumption on the image can be dropped.

**Theorem 4.** Let X be a homology n-manifold, n >= 1, and f: U -> R^n a light map (every fibre is totally disconnected) on a nonempty open U. Then one of the following holds.
1. There are an open ball W in R^n and a continuous g: W -> U with fg = id. Then g is an open embedding, so U contains an open subset homeomorphic to R^n.
2. Every nonempty open V in U contains a nonempty open V' for which f(V') contains a ball W such that { y in W : V' meets f^(-1)(y) in a set containing a Cantor set } is residual in W.

*Proof.* **Step 1, nonzero trace.** Homology manifolds are locally orientable (Bredon), so take V orientable. Choose x in V and a small open V' around x in V with compact closure in V and boundary disjoint from f^(-1)(f(x)), which is possible because f is light. For a small ball W around f(x), p = f restricted to U' = V' meet f^(-1)(W) is proper and light onto its image in W, and U' is nonempty. For proper p, Verdier duality with p^! Z_W = Z_(U') (orientations chosen, equal dimensions) gives

    H^0(U'; Z) = Hom(Rp_* Z, Z_W) = Hom(p_* Z, Z_W),

the last step because fibres are zero dimensional. The left side is nonzero, so there is a nonzero sheaf map tr: p_*Z -> Z_W. Sections of p_*Z over a small ball W' are locally constant functions on p^(-1)(W') with finitely many values. So tr(1_A) != 0 for some ball W' and some open and closed A in p^(-1)(W').

Call (A,W') a *block* if W' is a ball, A is open and closed in p^(-1)(W'), and the integer deg(A) := tr(1_A) is nonzero. This integer is constant over W', additive in A, and unchanged on smaller balls.

**Step 2, a block that never splits.** Suppose for some block (A,W) there is no ball W_1 in W for which A over W_1 is a disjoint union of two blocks. Fix y in W. By properness, a partition of the compact fibre F_y = A meet f^(-1)(y) into open and closed sets extends to such a partition of A over a small ball. Let E_y be the family of open and closed subsets of F_y with nonzero degree. For every partition of F_y into two parts exactly one part is in E_y, and it has degree deg(A). If E and E' are in E_y, so is their intersection: otherwise E - E' and E' would be disjoint with nonzero degree. So the intersection of E_y is nonempty and connected, hence a point g(y). If O is a neighbourhood of g(y), some E in E_y lies in O. It extends over a small ball around y to a set inside O with degree deg(A), so g(y') is in O for y' near y. Thus g is continuous and fg = id. By invariance of domain for homology manifolds, g is open. This is case 1.

**Step 3, every block splits.** Suppose every block splits over some smaller ball. Apply this to one block after another. Every ball carrying 2^k disjoint blocks contains a ball over which each of them contains two disjoint blocks. By maximal disjoint families there are open dense sets O_1, O_2, ... in W, each O_(k+1) refining O_k, with 2^k disjoint blocks over every component of O_k, compatibly nested. For y in the intersection, F_y maps continuously to {0,1}^N. Every finite-stage piece meets F_y, since a nonzero trace forces a nonempty fibre. By compactness the map is onto. An uncountable compact metric space contains a Cantor set. This holds for every V, which is case 2. QED

**Corollary 4.1 (Neon-6's theorem, strengthened).** Let X be a G-space of dimension n. If a continuous f: U -> R^n on a nonempty open set has no fibre containing a Cantor set, then X is a topological n-manifold. No assumption on the image is needed.

*Proof.* On a compact neighbourhood, fibres are countable compact sets, so f is light there. Case 2 is excluded. In case 1, X has a Euclidean chart, and G-spaces are topologically homogeneous. QED

**Corollary 4.2 (fibre components).** Let f: U -> R^n be continuous on an open subset of a normal ball of X, n >= 5, proper over a ball W with nonzero degree, and not necessarily light. Either a residual set of y in some ball have fibres with a Cantor set of components, or over some ball there is a unique essential component C(y) of each fibre, upper semicontinuous in y. In the second case, if every C(y) is cell-like, then X is a manifold.

*Proof.* Run steps 2 and 3 with components in place of points. If the C(y) are cell-like, induction over skeleta of a fine triangulation, using that each neighbourhood of C(y) contains a smaller one contractible in it, gives g with g(y) in any prescribed neighbourhood of C(B(y,e)). Then |fg - id| is as small as desired on a fixed closed ball. Apply `../../neon-full/result.md` Theorem 2(1). QED

**What this says about a counterexample.** If X is exotic, then for *every* light f: U -> R^n the fibres contain Cantor sets over a residual subset of some ball in the image of every open set. By Hurewicz, light maps to R^n are dense on compact n-dimensional sets, so this is not vacuous. It is compatible with almost every fibre being finite, so an integral multiplicity bound (for example finite H^n with f Lipschitz) does not contradict it by itself. What would suffice is one light f whose number of essential pieces is bounded over some open set.

I have no such bound for distance coordinates f = (d(p_1,.), ..., d(p_n,.)).

## 5. Dependencies and status

| Statement | Status |
|---|---|
| Theorem 1 | proved, elementary; numerical check in `check_star.py` |
| Lemma 2.1 | proved here in outline form; steps (a) and (b) are the standard nerve and coning arguments |
| Lemma 2.2 | proved, using Gleason-Yamabe and lifting of one-parameter subgroups |
| Theorem 2, Corollary 2.3 | proved from 2.1, 2.2, [A] section 8, Le Donne Theorem 1.1 and the dimension <= 2 theorem |
| Theorem 3 | proved, elementary |
| Theorem 4, Corollaries 4.1, 4.2 | proved, using Verdier duality; 4.2 also uses neon-full Theorem 2 |
| Second Busemann conjecture | **open** |

Checked against a source: Le Donne Theorem 1.1, in the local text. Cited from memory, to be confirmed before external use: Gleason-Yamabe and the lifting of one-parameter subgroups, the theorem that homology manifolds of dimension <= 2 are manifolds, and local orientability. A web search did not return a page stating the dimension <= 2 theorem.

Requested but not obtained: a homogeneous tangent, or a tangent containing an n-disk, in an arbitrary doubling G-space. Closure of Tan(X,x) under change of base point gives recurrence and not symmetry, and I found no way to use unique prolongation to get symmetry, because limits of unique geodesics need not be unique.
