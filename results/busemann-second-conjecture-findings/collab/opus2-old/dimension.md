# Hausdorff dimension of G-spaces: which tangents can occur

2 January 2027. Internal draft, not externally reviewed. **The second Busemann conjecture is still open, and so is the question whether a G-space homeomorphic to R^n can have dim_H > n.**

| Question | Answer |
|---|---|
| (a) Is a sub-Finsler Carnot weak tangent abelian? | **Yes**, for every norm (Theorem 1). The proof does not use extension of geodesics. |
| (a') Does the extension property alone force this? | **No** (Proposition 4). |
| Homogeneous weak tangents | They are Finsler manifolds (Theorem 2). |
| Carnot geometry at one scale | Excluded, with a uniform gap (Theorem 3). |
| (b) Positive entropy | Needed for dim_H > n in the doubling case (Theorem 6). Extension gives no further restriction by itself. |
| (c) Example with dim_H > n | Not found. The remaining statement is in section 6. |

Notation. X, X_i are G-spaces of finite dimension n, rho is the extension radius, balls are closed. A *weak tangent* is a proper pointed Gromov-Hausdorff limit T of (X_i, c_i, l_i d_i) with l_i rho(c_i) -> oo, all dim X_i = n. In a Carnot group T, |x| = d(1,x) and d(x,y) = |x^(-1)y|. Cohomology is Cech cohomology with coefficients F_2.

## 1. Midpoint sets in a weak tangent

For p, q in a metric space let M(p,q) be the set of b with d(p,b), d(b,q) <= d(p,q)/2.

**Lemma A (two balls).** In a normal region of a G-space, a nonempty intersection of two balls B(p,r), B(q,s) is contractible. (`THREE-BALLS.md`, first section: slide x towards q, and project radially to B(p,r).)

**Lemma B.** Let T be a weak tangent that is a Carnot group, or more generally finite dimensional and uniformly locally contractible on bounded sets. Then M(p,q) is nonempty and has the cohomology of a point, for all p, q in T.

*Proof.* Put a = d(p,q)/2 and M_h = B(p,a+h) ∩ B(q,a+h) in T, for 0 < h <= 1. Let N = dim T. All the sets below lie in one fixed bounded region D of T and in corresponding regions of the rescaled spaces X_i. There l_i rho(c_i) -> oo, so for large i geodesics in the region are unique, vary continuously, and Lemma A holds.

*Local contractions in T.* By hypothesis there is a function kap with kap(r) -> 0 as r -> 0 such that every ball B(x,r), x in D, contracts inside B(x,kap(r)). In a Carnot group one can take kap(r) = r, with y -> x delta_s(x^(-1)y), s from 1 to 0, where delta_s is the dilation.

*Approximation.* Choose e_i -> 0 and maps, not continuous, alpha_i: D -> X_i and beta_i: alpha_i-neighbourhood -> T that change distances by at most e_i, with d(beta_i alpha_i(x), x) <= e_i, and p_i = alpha_i(p), q_i = alpha_i(q). Put Y_i = B(p_i,a+2h) ∩ B(q_i,a+2h).

*The map u_i: M_h -> Y_i.* M_h is compact of dimension at most N. Take a finite open cover of M_h by sets of diameter at most e_i and order at most N+1, and a partition of unity, which maps M_h to the nerve. Send the vertex of a set V to alpha_i(x_V), x_V in V. The vertices of a simplex of the nerve have images at mutual distance at most A = 3e_i. Extend over simplices by geodesic coning from the least vertex in a fixed order. A point of a k-simplex lies within (k+1)A of every vertex (`../../PACKING.md`, section 1). So u_i is continuous and d(u_i(x), alpha_i(x)) <= (N+2)A. Hence d(p_i,u_i(x)) <= a + h + e_i + (N+2)A <= a + 2h for large i, and likewise for q_i. So u_i maps into Y_i.

*The map v_i: Y_i -> M_(3h).* Y_i is compact of dimension at most n. Take a cover of Y_i by sets of diameter at most e_i and order at most n+1, and send vertices to T by beta_i. Extend over skeleta: if the image of the boundary of a k-simplex lies in B(x,r), x the image of its least vertex, cone it by the contraction of B(x,r) inside B(x,kap(r)). After at most n steps the image of each simplex lies within b_i of its vertices, where b_i depends on e_i, n and kap, and b_i -> 0. So d(v_i(y), beta_i(y)) <= b_i + 2e_i, and v_i maps Y_i into M_(3h) for large i.

*The composite.* For x in M_h, d(v_i u_i(x), x) <= c_i, where c_i -> 0. The inclusion M_h -> M_(3h) and v_i u_i are homotopic in M_(3h) for large i. In a Carnot group the homotopy is (x,s) -> x delta_s(x^(-1) v_i u_i(x)), whose tracks stay within c_i <= h of x, hence in M_(2h). In general the two maps are close maps into a space that is uniformly locally contractible on D. So they are joined by a homotopy with tracks of diameter at most h, by the same skeletal extension on M_h x [0,1], followed by one short homotopy from each map to its nerve approximation.

*Conclusion.* By Lemma A, Y_i is contractible. So v_i u_i is null-homotopic in M_(3h), and so is the inclusion M_h -> M_(3h). Hence the restriction of reduced Cech cohomology from M_(3h) to M_h is zero. M(p,q) is the intersection of the decreasing compact sets M_h. By continuity of Cech cohomology, its reduced cohomology is the direct limit of that of M_(h_j), h_j = 3^(-j), and every structure map is zero. So it vanishes. Each M_h is nonempty, because Y_i contains the midpoint of [p_i,q_i], up to e_i. So M(p,q) is nonempty by compactness. QED

**Lemma C (Smith).** A continuous involution j of a nonempty compact metrisable space M of finite dimension with the F_2-cohomology of a point has a fixed point.

*Proof.* If not, M -> Q = M/j is a double covering. The exact sequence of F_2 -> pi_*F_2 -> F_2 on Q gives

    H^k(M) -> H^k(Q) -> H^(k+1)(Q) -> H^(k+1)(M).

In degree 0, H^0(Q) -> H^0(M) is an isomorphism, so H^0(M) -> H^0(Q) is zero. Hence H^k(Q) = H^(k+1)(Q) for all k >= 0, and all are F_2. But Q has finite dimension. QED

## 2. Theorem 1

**Theorem 1.** Let a sub-Finsler Carnot group T, with any norm on its first layer V_1, be a weak tangent of G-spaces of dimension n. Then T is abelian. So T is a normed space, of dimension n.

*Proof.* Let s be the step, V_s the last layer, and suppose s >= 2. Take z = exp(Z), Z in V_s, Z not 0. Then z is central. Put L = |z| > 0 and M = M(1,z) = {b : |b| <= L/2, |b^(-1)z| <= L/2}. Define

    j(b) = b^(-1) z.

- j maps M to M: |j(b)| <= L/2, and |j(b)^(-1) z| = |z^(-1) b z| = |b| <= L/2, because z is central.
- j(j(b)) = z^(-1) b z = b.

M is compact and finite dimensional. By Lemmas B and C there is b in M with b = b^(-1)z, so b^2 = z. In a simply connected nilpotent group square roots are unique, so b = exp(Z/2). This is the dilate of z by 2^(-1/s). So |b| = 2^(-1/s) L > L/2, which contradicts |b| <= L/2. Hence s = 1.

T is then R^m with a norm. By `../opus2/result.md`, Lemma 2.1, T is a homology n-manifold, so m = n. QED

*Example.* In the Heisenberg group with the Euclidean norm, M(1,z) is a circle, the midpoints of the rotated lifts of one round circle, and j is its antipodal map. A circle is not a limit of contractible lenses.

*What is used.* Only three facts about the approximating spaces: bounded dimension, and contractibility of two-ball lenses, hence unique geodesics that vary continuously. Prolongation of geodesics is not used. So the theorem holds for limits of such uniquely geodesic spaces in general.

**Theorem 2 (homogeneous tangents).** Let T be a finite dimensional, isometrically homogeneous weak tangent. Then T is a homogeneous Finsler manifold G/H of dimension n. In particular dim_H T = n.

*Proof.* T is a proper geodesic space. By Berestovskii ([arXiv:1412.7893](https://arxiv.org/abs/1412.7893), Theorems 7 and 9) T = G/H is a manifold with an invariant Finsler or sub-Finsler metric. In the second case its tangent cone at a point is a nonabelian Carnot group (same paper, Theorem 12). A tangent cone of a weak tangent is a weak tangent, by a diagonal sequence. This contradicts Theorem 1. T is a homology n-manifold, so its dimension is n. QED

**Corollary (unique tangents).** Let B be a ball of X with a doubling measure mu, such that Tan(X,x) has one element for mu-almost every x in B. Then almost every tangent is an n-dimensional normed space, and there is a set of full mu-measure in B with dim_H <= n.

*Proof.* Le Donne ([arXiv:1012.2210](https://arxiv.org/abs/1012.2210)): for a geodesic space the tangents are almost surely sub-Finsler Carnot groups. Apply Theorem 1. The dimension bound is Theorem 6 below, whose hypothesis holds because every zoom measure is carried by normed spaces. QED

*Correction to the question as posed.* This does **not** give dim_H B = n. Null sets of mu could have larger dimension. For the conjecture this does not matter: such an X is a manifold by `../../opus56/result.md`, Theorem 4.3.

## 3. A uniform gap at a single scale

**Theorem 3.** Let C be a family of nonabelian sub-Finsler Carnot groups that is compact for pointed Gromov-Hausdorff convergence, for example one group with all norms between two fixed norms. There is eta = eta(C,n) > 0 such that for no n-dimensional G-space X, no x and no R with 100R < rho(x) is B(x,R) within distance eta R of the unit ball of a member of C, in the pointed Gromov-Hausdorff sense.

*Proof.* Otherwise there are X_i, x_i, R_i with eta_i -> 0. Rescale R_i to 1 and pass to a subsequence with limit T in C. The balls B(x_i,1) converge to the unit ball of T. The proof of Lemma B takes place in a ball of radius 1/2 if |z| <= 1/10, and uses only that lenses in B(x_i,1/2) are contractible. So Theorem 1's proof applies to T. QED

So approximate contact or sub-Riemannian geometry cannot occur in a G-space at **any** admissible scale, not only in the limit. This excludes the simplest source of dim_H > n, where a metric on R^3 looks like the Heisenberg group (dimension 4) over a long range of scales. It agrees with obstruction (c) in Neon-5's list (`../neon.md`), where contact pancakes acquire conjugate points, and it needs no smoothness or curvature.

**Proposition (symmetries).** Let T be as in Lemma B, and K a finite 2-group of isometries of T fixing p and q. Then K fixes a midpoint of p and q. So the fixed set of K is empty or a geodesic space. An isometric involution of T that exchanges two points fixes a midpoint of them. In particular every isometric involution of T has a fixed point.

*Proof.* K acts on M(p,q). Smith theory for 2-groups, by induction on the order from the mod 2 acyclicity of fixed sets (Bredon, *Introduction to Compact Transformation Groups*, chapter III). For one involution Lemma C suffices. The closed set Fix(K) is proper and has midpoints, so it is geodesic. QED

The same holds for p-groups with coefficients F_p.

## 4. The extension property alone is not enough

`../opus3/result.md` excludes the Heisenberg group because vertical pairs lie on no line. This does not generalise to all Carnot groups.

**Proposition 4.** Let H be the sub-Riemannian Heisenberg group, and G = H x R with first layer R^2 + R and norm |v| + |t|. Then G is a nonabelian sub-Finsler Carnot group in which every two points lie on an isometrically embedded line.

*Proof.* The length of a horizontal curve is the length of its H-part plus the variation of its R-part. So d((h,t),(h',t')) = d_H(h,h') + |t-t'|. Let t <= t'. Follow (h,t-r), r from +oo to 0, then a geodesic from h to h' in H x {t}, then increase the last coordinate from t to t' and on to +oo. The R-part is monotone and the H-part is a geodesic. So the curve is minimising on every interval. QED

By Theorem 1, G is not a weak tangent. So for norms of this kind one needs the topology of the approximating spaces. The closed condition that does the work is acyclicity of midpoint sets, not extension.

## 5. Zoom measures

Let B be a doubling ball with doubling measure mu. Zoom measures P are defined in `../../opus56/result.md`, 5.3: limits of averages over log-scales s in [0,K] of the laws of (X, e^s d, x).

**Theorem 5.** Almost every space in a zero-entropy ergodic component of a zoom measure is an n-dimensional normed space.

*Proof.* The proof of Theorem 5.5 there shows that almost every such (Y,y) is isometrically homogeneous. By Theorem 2, Y is a homogeneous Finsler manifold. By Poincare recurrence for the zoom, almost every (Y,y) is the limit of (Y, e^(s_j) d, y) for some s_j -> oo. This limit is the tangent of a Finsler manifold, a normed space. QED

**Theorem 6.** Suppose that every zoom measure of (B,mu) has zero entropy on almost every ergodic component. Then there is a set of full mu-measure in B with dim_H <= n.

*Proof.* By Theorem 5 all zoom measures are carried by the compact set N of n-dimensional normed spaces. Fix M > 0. There is C = C(n) such that, in a space close enough to N at the relevant scales, a ball of radius 2 is covered by at most C e^(nM) balls of radius e^(-M). Call (x,s) bad if (X, e^s d, x) is not that close to N. The complement of an open neighbourhood of N is closed and has measure 0 for every zoom measure. So the (mu x ds)-proportion of bad pairs with s in [0,K] tends to 0 as K -> oo.

Divide [0,K] into steps of length M, with a phase chosen by averaging. By Chebyshev there are d_K -> 0 and sets A_K in B with mu(B - A_K) <= d_K mu(B), such that each x in A_K has at most d_K K/M bad steps. Cover A_K step by step, separately for each of the at most 2^(K/M) patterns of bad steps. A ball of radius e^(-s) that contains a point x with that pattern lies in B(x, 2e^(-s)). So it needs at most C e^(nM) smaller balls in a good step, and at most D = D(M) in a bad one, by doubling. Hence

    log N(A_K, e^(-K)) <= (K/M) (log 2 + log C + nM) + (d_K K/M) log D + O(1).

Divide by K. The limsup is at most n + (log 2C)/M. Choose K_j with sum of d_(K_j) < e. The intersection of the sets A_(K_j) has measure at least (1-e) mu(B), and lower box dimension at most n + (log 2C)/M. Let e -> 0 and then M -> oo along sequences. QED

**Answer to (b).**
- *What is forced.* If no set of full mu-measure has dimension at most n, some zoom measure has a component with positive entropy, whose spaces are not homogeneous. By Theorem 3 they also stay a definite distance from every compact family of nonabelian Carnot groups, at every scale and base point.
- *What extension adds.* By itself nothing that bounds the dimension: Proposition 4 satisfies it with n = 4 and dim_H = 5, even in a homogeneous space. So any further restriction has to combine it with acyclic midpoint sets or with another topological property of the approximations.
- *Positive entropy is weak information.* Ordinary self-similar fractals have it, because zooming at a random point reads a random address. So a deterministic self-similar construction is not excluded by Theorem 5, unless the blow-ups at almost every point are homogeneous.

## 6. Construction: what is excluded, and the exact statement that blocks it

An example with dim_H > n must avoid all of the following.

| Mechanism | Excluded by |
|---|---|
| Affine geodesics | `../../neon-full/result.md`, Theorem 1 |
| Each new scale chosen as small as needed | Theorem B of `../opus3/result.md` |
| Smooth high-frequency waves, conformal obstacles, compactly supported Riemannian changes | `../neon.md` |
| Contact or Carnot geometry, exact or approximate, at one scale | Theorem 3 |
| Homogeneous blow-ups, or blow-ups with homotheties of one fixed ratio about every point | Theorem 2, with Proposition 4.5 of `../../opus56/result.md` |
| Unique tangents almost everywhere, if full mu-measure is meant | Corollary in section 2 |
| Locally semiconvex metrics | [Fujioka-Gu, arXiv:2606.13346](https://arxiv.org/abs/2606.13346), Lemma 6.7 embeds normal balls bi-Lipschitzly in Euclidean space. This gives finite dimension. Equality with n near generic points follows from the chart in the proof of their Theorem 1.5. |

Let F be a class of pointed proper spaces homeomorphic to R^3. Call F *scale-invariant* if it is compact for pointed Gromov-Hausdorff convergence, and closed under (Y,d,y) -> (Y,ld,y) for l > 0 and under change of base point.

> **(Q3)** Is there a scale-invariant class F of straight G-spaces homeomorphic to R^3 with a member of Hausdorff dimension > 3?

**Proposition 7.** Let F be scale-invariant and consist of straight G-spaces homeomorphic to R^3.
1. Unique prolongation has a modulus that does not depend on the scale: for every e > 0 there is h > 0 such that, for all Y in F and R > 0, if d(p,q) = R, d(p,x) = d(p,x') = 2R, and d(q,x), d(q,x') <= (1+h)R, then d(x,x') <= eR.
2. Every homogeneous member of F that is a limit of its own rescalings e^(s_j)Y, s_j -> oo, is a normed space.
3. If a member has a ball in which no set of full measure, for some doubling measure, has dimension <= 3, then F has a member that is not homogeneous, at positive distance from all normed spaces and from each compact family of nonabelian Carnot groups.

*Proof.* (1) If it fails, rescale to R = 1. By compactness a limit in F has d(p,q) = 1, d(p,x) = d(p,x') = 2, d(q,x) = d(q,x') = 1 and x, x' different, against unique prolongation. (2) Theorem 2 and the last step of Theorem 5. (3) All members are uniformly doubling by compactness. By Theorem 6 some zoom measure, carried by F, has a component of positive entropy. Almost every member of it is not homogeneous. Indeed a homogeneous one would be normed by the argument of Theorem 5, hence fixed by the zoom, with entropy zero. So it is not a normed space, and the set of normed spaces is closed. The last part is Theorem 3. QED

So (1) is exactly the "scale-invariant proof of unique prolongation" asked for, and a yes to (Q3) is the same as an example that is doubling at all scales with that uniformity. (For the converse, the weak tangents of such an example are straight G-spaces of dimension 3, hence homeomorphic to R^3.) I did **not** find such a class, and I have no proof that it does not exist.

**Where my attempts stop.** To show that the answer is no, one would want a quantity that is subadditive under subdivision and controls packing. For n = 2 the natural candidate is the area defined by a Crofton measure on lines, where two lines meet at most once. I did not check that such a measure exists for every continuous G-metric on the plane, so I do not claim the case n = 2. For n = 3 there is no such measure, because there are no totally geodesic surfaces. The lens condition of section 1 gives acyclic sets and no count of balls. Opus-3's Theorem B covers only fast limits.

**If F in (Q3) is replaced by a general G-space,** two more cases appear: balls that are not doubling, and doubling balls whose weak tangents have non-unique geodesics. Theorems 1 to 6 still apply to the second but do not settle it. Only Theorem 3 says anything about the first.

## 7. Consequences for the conjecture

- A homogeneous weak tangent already implied that X is a manifold. Theorem 2 adds that the metric there is Finsler, so **homogeneous tangents never carry excess dimension**. The dimension gap of `../../PACKING.md` can come only from balls that are not doubling, from non-homogeneous tangents, or from null sets.
- Theorem 3 is a restriction at every scale on a counterexample, and it does not assume doubling.
- The mechanism may be useful elsewhere: in a limit of G-spaces, every symmetry of a pair of points fixes a midpoint. A limit in which some pair has a symmetric, non-acyclic set of midpoints cannot occur.

## 8. Status

| Statement | Status |
|---|---|
| Lemmas A, B, C | proved |
| Theorem 1 | proved |
| Theorem 2 | proved, using Berestovskii's theorems as stated in his survey and Lemma 2.1 of `../opus2/result.md` |
| Theorem 3, symmetry proposition, Proposition 4 | proved |
| Theorem 5 | proved, conditional on Theorem 5.5 of `../../opus56/result.md` |
| Theorem 6 and the unique tangents corollary | proved, same condition for Theorem 6 as used through Theorem 5; the corollary needs only Le Donne and Theorem 1 |
| Proposition 7 | proved, item 3 through Theorem 6 |
| (Q3), and dim_H > n in general | **open** |
| Second Busemann conjecture | **open** |

Theorem 1 was not found in a short literature search. I make no priority claim.
