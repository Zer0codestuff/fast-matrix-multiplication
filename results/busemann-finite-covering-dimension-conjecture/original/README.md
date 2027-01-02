# Finite covering dimension of arbitrary Busemann G-spaces

**Proof manuscript for independent verification, January 2, 2027.** This addresses the first of Busemann's two long-standing G-space conjectures, as distinguished in Fujioka–Gu (2026), §1. It does not assert that every finite-dimensional G-space is a manifold in dimensions at least five. All spaces and sheaves below are abstract mathematical objects. There is no computational performance claim.

## Abstract

Every Busemann G-space has finite Lebesgue covering dimension. The proof does not assume convexity of balls, a curvature bound, an ANR structure, a finite-dimensional approximation, or finite covering dimension. We first use the local geodesic involutions to construct a continuous simultaneous translation of point germs. This trivializes the spectral dualizing sheaf locally. A compact double of a small metric ball then allows application of Land–Volpe's compact duality theorem to obtain finite integral and stable cohomological dimension, with no prior covering-dimension assumption. A distinct unstable argument completes the proof: on any open subset of a space with locally constant shape and uniformly bounded compact-subset cohomological dimensions, a sufficiently highly connected sphere has only nullhomotopic maps. The argument preserves the complete Postnikov limit, including its possible derived-limit obstruction. Extending an arbitrary closed-subset map first to its neighborhood, and then by a cutoff of a nullhomotopy, yields the actual absolute-extensor criterion for finite covering dimension. In particular the proof never infers finite covering dimension from finite ordinary or stable cohomological dimension for a general compactum.

## 1. Statement and precise inputs

A G-space here has the classical Busemann axioms: a finitely compact metric space (closed bounded sets compact), Menger convexity, local extendibility of shortest segments, and uniqueness of their extensions of specified length. Equivalently one can use the complete locally compact geodesic formulation with local unique extensions in Fujioka–Gu, arXiv:2608.20800v2, §2.1. In particular a nontrivial G-space is geodesic and connected.

**Theorem A.** For every nonempty Busemann G-space X, there is a finite integer n such that:
- its Lebesgue covering dimension is n;
- its sphere-spectrum dualizing sheaf is locally constant and invertible, with stalks equivalent to the n-fold suspension of the sphere spectrum;
- every compact subset of X has covering dimension at most n, and every normal closed ball has covering dimension n.

For a nontrivial space n is positive. Consequently X is a finite-dimensional ANR integral homology manifold by classical G-space theory. This proves the finite-dimensionality conjecture (1) in Fujioka–Gu, §1. Their 2026 disjoint-disks theorem becomes applicable without a separate dimension hypothesis whenever n is at least five; the resolution obstruction is still not asserted to vanish.

**Theorem B (unstable dimension criterion).** Let Z be a locally compact second-countable metrizable space such that its anima-valued constant-sheaf functor preserves all small limits on every open subset. Suppose for some integer b >= 0, every compact K in Z and every abelian group G have sheaf cohomology H^j(K;G) = 0 for j > b. Then every compact subset of Z has covering dimension at most b+3. If, additionally, every compact K has classical integral cohomological dimension at most b, then every compact subset of Z has covering dimension at most b.

The local shape hypothesis holds, in particular, on spaces with a basis of actually contractible open subsets. Unlike the much weaker property LC-infinity (or local nullhomotopy of inclusions), this ensures preservation of whole Postnikov limits by the constant-sheaf functor. Theorem B does not assume that the full infinity-topos of sheaves of spaces is hypercomplete.

We use the following primary sources, with explicit versioning.

1. Berestovskii–Halverson–Repovs, *Locally G-homogeneous Busemann G-spaces*, Differential Geometry and its Applications 29 (2011), 299–318, arXiv:1105.1439, https://arxiv.org/pdf/1105.1439. Definition 2.1 and Remark 2.2 (G-space axioms, properness, geodesics, local uniqueness); Lemma 3.2 and Proposition 3.3 (local radius and normal ball cone); Corollary 3.12 (topological homogeneity); Proposition 3.13 and Theorem 3.16 (ANR and integral homology manifold once finite covering dimension is established). Theorem 3.16 explicitly uses the finite-dimensional Alexandrov equality of covering and integral cohomological dimension.
2. Land–Volpe, *Homology manifolds via six functor formalisms*, arXiv:2607.00236v1, https://arxiv.org/html/2607.00236v1. We use §3.1, Lemmas 3.2, 3.5, 3.6 (local shape and shape homotopy invariance); Corollaries 2.15, 2.28 (base change for the dualizing sheaf under local contractibility); Theorem 3.35 (compact Hausdorff anima-locally-contractible space with locally constant dualizing sheaf has invertible dualizing sheaf); Lemma 4.13 (invertibility local and equivalent to locally constant invertible stalks); Lemma 3.33 (!-cohomological dimension of a smooth space); Proposition 3.30 (classical characterization on compact metrizable spaces); and Lemma 4.6 (local shape of a point computes the stalk). All the hypotheses of Theorem 3.35 are specified without an assumption of finite covering dimension. Corollary 2.28 is used in the stable category of spectra or HZ-modules, not as an unstable duality statement.
3. Lurie, *Higher Topos Theory*, https://people.math.harvard.edu/~lurie/papers/HTT.pdf. Theorem 7.1.0.1, printed p.690, identifies actual homotopy classes into a geometric realization with connected components of global sections of the corresponding constant sheaf on any paracompact space. Proposition 7.1.5.8, pp.710–712, and its proof establish continuity of sheaf sections under a countable closed exhaustion inducing the final topology. The proof explicitly identifies F(X) with the homotopy inverse limit of the sections of its restrictions. Corollary 7.1.5.6 gives restriction continuity at a closed subspace. We use the ordinary Postnikov convergence of spaces and the homotopy inverse-limit sequence for a countable tower, not convergence of arbitrary sheaf Postnikov towers.
4. The classical metric-space dimension criterion: every map from a closed subset into the ordinary sphere S^m extends to the metric space if and only if its Lebesgue covering dimension is at most m. The equivalence and the finite-dimensional Alexandrov equality are stated directly in Dranishnikov, *On classifying spaces for dimension*, Topology and its Applications 2023, DOI 10.1016/j.topol.2022.108360, https://www.sciencedirect.com/science/article/pii/S0166864122003650. The latter is also stated in the proof of [1], Theorem 3.16. We use the equality only after proving finite covering dimension.

## 2. A continuous simultaneous translation of point germs

Let c be a point of X and choose r > 0 sufficiently small that 10r < rho(c), where rho is the radius of local extendibility in [1], Definition 3.1. If all such radii are infinite this condition is automatic. Lemma 3.2 gives rho(m) > 9r whenever d(c,m) < r.

For any m in this neighborhood and z with d(m,z) < rho(m), define the local reflection R_m(z) by
$$
 d(m,R_m(z))=d(m,z),qquad
 d(z,R_m(z))=2d(m,z).
$$
For z=m set R_m(m)=m. For z distinct from m, this is the equal-length extension of z--m past m. For clarity, existence can be proved by taking the maximal attainable length t in the closed interval [0,d(z,m)] satisfying d(z,w)=d(z,m)+d(m,w) and d(m,w)=t. The attainable endpoints lie in a compact ball, so the maximum exists. If it is shorter than d(z,m), local extendibility of z--w yields a further segment, and cutting it at the desired length if necessary gives a larger attainable t, a contradiction. Concatenation is a shortest path because equality of endpoint total distances holds; the part through m is then a shortest subpath. Uniqueness of R_m(z) is exactly the uniqueness-of-extension axiom. Reflection is involutive throughout this ball, since the reflected endpoint is the same distance from m and the same metric equality gives the reverse extension.

The reflection depends jointly continuously on m,z on its open domain: along any convergent sequence of pairs in this domain the reflected points lie in a fixed bounded compact ball. Every convergent subsequence of reflected points satisfies the two equalities by continuity of d, and their unique solution is the prescribed reflection at the limiting pair. When z=m, the first equality alone forces the reflected point to converge to m. Thus compactness and uniqueness imply convergence of the whole sequence.

Let U=W=B_open(c,r), and for p in U let m(p) be the unique midpoint of c--p. Midpoints are continuous in p by the same compactness and uniqueness argument (using local unique geodesics). Set
$$
 phi_p(z)=R_{m(p)}R_c(z),qquad
 psi_p(y)=R_cR_{m(p)}(y).
$$
Here phi is defined on W, while psi is defined on B_open(c,3r), uniformly for p in U. Indeed d(c,m(p)) < r/2; R_c preserves d(c,z); and the triangle inequality gives d(c,R_m(v)) <= d(c,v)+2d(c,m). The forward result is in B_open(c,2r). For the inverse, d(m,y)<3.5r<rho(m), and its intermediate result is in B_open(c,4r)<rho(c). Each reflection is involutive, so the formulas are inverse wherever these compositions have the indicated domains.

Consequently
$$
 V=\{(p,y)\in U\times B_{\rm open}(c,3r):\psi_p(y)\in W\}.
$$
is open in U x X, and Phi:U x W -> V, Phi(p,z)=(p,phi_p(z)), is a homeomorphism over U. Moreover phi_p(c)=p, because the prescribed reflection of c about m(p) is p. In particular V contains the graph of the inclusion U -> X. This is a joint moving-germ trivialization, not merely a separate choice of one homeomorphism for each p. It does not require the metric sphere about c to be star-shaped about p or require any convexity between arbitrary local geodesics.

## 3. The duality step: a finite integer from a compact double

Every point has a basis of contractible open balls by [1], Proposition 3.3: the radial cone coordinate identifies the open ball with the cone of radial parameter less than 1. Shape is invariant under ordinary homotopy equivalence by [2], Lemma 3.6. For such a basic open B and any anima A, evaluation of the constant sheaf A_X on B is therefore A. The canonical comparison
$$
 a_X^*(\lim_i A_i) \longrightarrow \lim_i a_X^* A_i
$$
is an equivalence on every such basic open; evaluation preserves limits and restriction to a basis is conservative for sheaves (as opposed to restriction to individual stalks). This proves preservation of all small limits. This proves the same statement on any open subset of X, since it too has the indicated basis. Thus X is An-locally contractible in the exact terminology of [2], with universal local contractibility in LCH spaces by Lemma 3.2. Stabilizing gives local contractibility in spectra and HZ-modules, as used in [2], Corollary 2.28.

Let D be spectra and a_Z:Z -> * the structural map of a locally compact Hausdorff space. Write omega_Z=a_Z^! S for the D-valued dualizing sheaf. For the projection q:U x X -> U, base change under the local contractibility just proved gives omega_q=pr_X^* omega_X. For an open inclusion v:V -> U x X, extraordinary pullback v^! equals ordinary restriction v^*, so the relative dualizing sheaf of V -> U is the restriction of omega_q. Applying the homeomorphism Phi from §2 over U and the same base change on U x W identifies this restriction with pr_W^* omega_W. Pull back this identification by the section p -> (p,c) of U x W -> U. On the V side its image under Phi is p -> (p,p). We obtain
$$
 \omega_X|_U \simeq a_U^*(c^*\omega_X).
$$
Here c^*omega_X agrees with c^*omega_W because W is open in X. This explicitly proves local constancy of the dualizing sheaf without any assumption of its stalkwise finite generation, without assuming covering dimension, and without testing an equivalence only on point stalks.

Now let B be any sufficiently small closed normal ball about c, with boundary link L. The double Y=B union_L B is compact Hausdorff and metrizable. Its interiors are open charts in X. The radial product collar of the common equator in Y is L x (-delta,delta), homeomorphic, by radial reparameterization, to an annulus in a slightly larger normal ball in X. Thus every point of Y has an open chart homeomorphic to an open subset of X. By locality [2], Lemma 3.5, Y is An-locally contractible; by local restriction of the dualizing sheaf and the preceding paragraph, omega_Y is locally constant.

Apply [2], Theorem 3.35 with R=S. Its assumptions are precisely compact Hausdorff, An-locally contractible, and locally constant dualizing. It gives invertibility of omega_Y. The stalk at c, which lies in an interior chart, agrees with that of omega_X. As c was arbitrary, omega_X is invertible by its local constancy and Lemma 4.13. Invertible ordinary spectra are the suspensions of S. Consequently the stalk suspension degree n is locally constant, and one integer n works on all connected X. It is nonnegative by the local-shape description [2], Lemma 4.6: the suspension spectrum of the pointed local shape is connective. In the nontrivial case the local relative H_0 vanishes, so n>=1. To justify the latter directly, the local-shape and ordinary homology comparisons in [2], Corollary 3.25 and Lemma 4.6 apply to X and X minus a point, which both have contractible-ball bases; connectedness and nonemptiness of the punctured space give surjectivity on H_0. The one-point case is already trivial.

The local contractibility and invertible dualizing sheaf now establish spectral smoothness by [2], Corollary 2.28. Lemma 3.33 gives
$$
 \dim^!_{\mathbb S}(X)=n.
$$
We can repeat the entire local/compact argument in HZ-modules, or use extension of scalars [2], Lemma 4.14, to obtain an HZ-smooth space with dualizing stalk Sigma^n HZ. Hence
$$
 \dim^!_{H\mathbb Z}(X)=n.
$$
Concretely, the latter means Gamma_c(X,F) is (-n)-connective for every connective sheaf of HZ-modules F.

Let i:K -> X be any compact subset, a closed proper inclusion. The direct image i_*=i_! preserves connectivity: its stalks are the original connective stalks on K and zero outside K by proper base change, and connectivity of sheaves is characterized by those stalk degrees. (Detection of membership in a t-structure by stalks does not assume stalks detect all equivalences.) The composition identity a_K! = a_X! i_! yields dim^!_{HZ}(K) <= n. Since K is compact, a_K!=a_K*, so the global spectrum of any connective HZ-module sheaf on K is (-n)-connective. In particular, with the constant Eilenberg–Mac Lane spectrum HG for any abelian group G, its cohomology H^j(K;G) is zero for j>n. Proposition 3.30 of [2] also gives the classical integral cohomological dimension bound dim_Z K<=n, by the relative criterion for all closed subspaces of K. These facts apply to every compact subset, whether locally contractible or not.

Up to this point finite ordinary and stable cohomological dimension have been established, but not finite covering dimension. The next section supplies the required genuinely unstable step.

## 4. Proof of the unstable dimension criterion (Theorem B)

### 4.1 Compact exhaustion: retain the derived limit

Let U be any open subset of Z, where Z has the hypotheses of Theorem B. Being locally compact and second countable metric, U admits a countable compact exhaustion K_0 subset int_U K_1 subset K_1 subset int_U K_2 subset ... with union U. For instance take finite unions of closures from a countable relatively compact open basis, at each step including enough basis opens to cover the preceding compact set and the next basis open in the enumeration. A subset of U is open if its intersection with every K_i is open in K_i, since every point lies in the interior in U of some K_i. Each space is paracompact. Thus HTT Proposition 7.1.5.8 applies literally.

For any abelian G and any positive k denote by E_k=K(G,k) the Eilenberg–Mac Lane anima. By the section-continuity identity in the proof of that proposition, applied to the constant E_k sheaf on U,
$$
 \Gamma(U,(E_k)_U)\simeq
 \operatorname*{holim}_{i}\Gamma(K_i,(E_k)_{K_i}).
\tag{1}
$$
This is an actual homotopy inverse limit. On each K_i the groups pi_0 and pi_1 of the right-hand mapping space at the constant zero map are H^k(K_i;G) and H^{k-1}(K_i;G), respectively. This is the ordinary Eilenberg–Mac Lane definition of sheaf cohomology; the constant functor preserves finite limits and the Eilenberg–Mac Lane objects are truncated, so no hypercompleteness hypothesis is required here. The spaces are group objects with their canonical zero sections. If k>=b+2, both groups vanish by the compact-subset hypothesis. A countable homotopy inverse limit of pointed path-connected simply-connected spaces is path-connected, since its pi_0 is determined by the limit of pi_0 and the possible lim^1 of pi_1, which are both trivial. Equivalently, replace the tower by fibrations and successively match path homotopies, using simple connectivity. Thus
$$
 H^k(U;G)=0\quad (k>b+1).
\tag{2}
$$
This argument retains a spare degree for the possible derived limit. It does not incorrectly identify direct or inverse limits of individual cohomology groups with cohomology of U.

### 4.2 The whole unstable Postnikov tower, before taking sections

Set m=b+3. The ordinary sphere S^m (as an anima, with a chosen basepoint) is (m-1)-connected, and in the infinity-category of spaces it is the limit of its Postnikov tower P_k=tau_{<=k} S^m. Since U has the limit-preservation hypothesis, unlike a general compact space we have
$$
 \Gamma(U,(S^m)_U)
 \simeq \operatorname*{holim}_{k}\Gamma(U,(P_k)_U).
\tag{3}
$$
Indeed the constant sheaf functor on U preserves this entire small limit, and the global section functor is a right adjoint and preserves limits. We do NOT invoke a Whitehead or hypercompleteness theorem for the arbitrary sheaves of U. Only constants and actual limit preservation by the constant functor occur.

Write M_k for the pointed section space Gamma(U,(P_k)_U). For k<m it is contractible. The homotopy fiber at the constant basepoint of P_k -> P_{k-1} is the Eilenberg–Mac Lane anima K(pi_k(S^m),k), for k>=m. The homotopy fiber at the constant basepoint of M_k -> M_{k-1} is therefore Gamma(U,K(pi_k(S^m),k)_U), since both constant sheaf and global sections preserve pullbacks. These fiber spaces have zero pi_0 and pi_1 by (2), because k and k-1 are both > b+1. The coefficient groups are abelian because m>=3. Induction using the homotopy exact sequence of each fiber proves that every M_k is path-connected and simply-connected. For the pi_0 assertion, every component of M_k maps to the single component of M_{k-1} and meets the homotopy fiber over the basepoint; that fiber is connected, so there is only one component. For pi_1 use the adjacent pi_1 groups of the fiber and base. Each stage has its constant basepoint section. Taking the whole countable tower in (3), the same homotopy inverse-limit argument now proves
$$
 \pi_0\Gamma(U,(S^m)_U)=*.
\tag{4}
$$
The vanishing of pi_1 at finite stages is material: mere vanishing of pi_0 would not rule out an unstable lim^1 obstruction. This is why the proof keeps m=b+3.

By HTT Theorem 7.1.0.1, whose domain hypothesis is only paracompactness, (4) identifies with the set of actual continuous-map homotopy classes [U,S^m]. We use any finite simplicial realization of the sphere. Thus *every actual continuous map from the open subset U to S^m is nullhomotopic*. This last assertion is about ordinary continuous homotopies on U, not just homotopies after stabilization, after applying singular complexes to U, or after hypercompletion.

### 4.3 Absolute extension from arbitrary closed subsets

Fix a compact subset B of Z. Let A be a closed subspace of B and f:A -> S^m an arbitrary continuous map. Since A is compact, it is closed in Z. The ordinary sphere is an absolute neighborhood extensor for metrizable spaces, so f extends to a map g on some open neighborhood U of A in Z. One can see this without an ANR theorem about Z: extend the real coordinates of f to Z by Tietze, then normalize their vector on the open neighborhood where its length is nonzero. By §4.2 there exists an actual continuous homotopy H:U x [0,1] -> S^m from g to the fixed basepoint s0.

Choose an open neighborhood O of the compact A with compact closure in U; this is possible by local compactness and metric regularity. Choose a continuous lambda:B -> [0,1] equal to 0 on A and 1 on B minus O. The disjoint closed sets admit this elementary Urysohn function. Define F on B by F(x)=H(x,lambda(x)) for x in B intersect closure(O), and F(x)=s0 for x in B minus O. These pieces are closed in B, cover B, and agree on their intersection because lambda=1 there, so F is continuous. It restricts to f on A. The empty A case is immediate.

Since every closed-subset continuous map to S^m extends, the ordinary covering-dimension criterion gives dim B<=m=b+3. This proves the first assertion of Theorem B. If additionally dim_Z B<=b, Alexandrov's theorem is now applicable, because dim B is already finite, and gives dim B=dim_Z B<=b. The theorem is proved.

This approach uses only finite cohomological dimension on compact subsets *plus the separate constant-sheaf limit preservation on open neighborhoods*. It does not assume all closed subsets possess constant shape, nor attempt to commute an unstable Postnikov limit through their constant-sheaf functors.

## 5. Conclusion for G-spaces

Apply Theorem B with Z=X and b=n from §3. All open subsets have the limit preservation from the actual contractible-ball basis. Every compact subset K has H^j(K;G)=0 for j>n and dim_Z K<=n by the closed inclusion argument. It follows that every compact K has dim K<=n. A proper geodesic metric space is a countable union of closed bounded balls about a basepoint, each compact; the countable closed sum theorem for covering dimension in metrizable spaces gives dim X<=n.

For equality, once dim X is finite, [1], Theorem 3.16 implies that local integral relative homology is Z in degree dim X and zero otherwise. On the other hand [2], Lemma 4.6 and the shape/singular comparison on X and X minus a point identify that relative homology with the HZ-homology of the local stable shape, hence with the unique nonzero summand in degree n computed in §3. Therefore dim X=n. For any normal closed ball B of positive radius, its interior is a nonempty open subset of X. By topological homogeneity [1], Corollary 3.12, homeomorphic images of that interior cover X; by Lindelofness take countably many. The corresponding images of B are closed compact and cover X, so dim B<n would imply dim X<n by the countable closed sum theorem, a contradiction. Thus every normal closed ball has dimension n, and [1], Proposition 3.13 establishes that X is an ANR. This completes Theorem A.

The public 2026 disjoint-disks result [5] now supplies DDP for every G-space whose (automatically finite) dimension is at least five. The proof above establishes the first Busemann conjecture, not the second. In particular an exotic ANR integral homology manifold can have the local stable and unstable homology characteristics of a manifold, so the Quinn index cannot simply be inferred from this computation.

## 6. Current primary prior-art gate and boundaries

[5] Fujioka–Gu, *The disjoint disks property for Busemann G-spaces*, arXiv:2609.21357v1, https://arxiv.org/html/2609.21357v1. Theorem 1.1 uses finite covering dimension explicitly. Its Corollary 1.2 reduces the manifold problem in dimensions at least five to the resolution obstruction.

[6] Fujioka–Gu, *Busemann G-spaces with convex balls*, arXiv:2608.20800v2, https://arxiv.org/html/2608.20800v2. Section 1 states both conjectures remained unsolved in full generality. Specifically (1) is finite covering dimension of every G-space, (2) is manifoldness of every finite-dimensional G-space. Theorem 1.1 assumes sufficiently small metric balls convex. Section 3.1 (Lemma 3.1 and Remark 3.2) needs strict convexity to turn distance comparisons along extended geodesics into a finite coordinate embedding. Appendix A explicitly gives a counterexample to the stronger uniform starlikeness hypothesis. We do not use that implication, or convexity, or Helly's theorem.

[7] Fujioka–Gu, *Geodesically complete Busemann spaces of nonpositive curvature*, arXiv:2612.16269v1, https://arxiv.org/abs/2612.16269, December 10, 2026. Its scope assumes synthetic nonpositive Busemann curvature. Their primary author current publication list, https://sites.google.com/view/tadashifujioka/english, records this and both works [5],[6]; no full arbitrary-G-space finite-dimensionality theorem is listed. Earlier December updates 2602.05740v3 likewise concern curvature/MCP assumptions rather than this exact generality.

[8] Dranishnikov, *On classifying spaces for dimension*, DOI 10.1016/j.topol.2022.108360. Problem 1.2 asks whether an infinite-dimensional compact metric space of finite stable cohomotopy dimension exists. Nowak, *Stable cohomotopy groups of compact spaces*, Fundamenta Mathematicae 180 (2003), 99–137, DOI 10.4064/fm180-2-1, studies that stable dimension. This manuscript does not resolve the general Nowak question. Theorem B distinctly uses the constant-sheaf limit preservation on open neighborhoods in an ambient locally compact metric space; it does not follow from a compact space having finite stable dimension alone.

[9] Quinn, *Problems on homology manifolds*, Geometry & Topology Monographs 9 (2006), 87–103, https://msp.org/gtm/2006/09/gtm-2006-09-006s.pdf, §5.1 describes infinite-covering-dimensional integral homology manifolds and the distinction between local connectivity, local contractibility and ANR. The hypotheses here are stronger: the G-space possesses an actual basis of contractible opens, from exact local geodesic cones, so the ambient constant sheaf preserves complete limits. The examples cited by Quinn cannot be used to replace that property by LC-infinity. Theorem B would in fact preclude any such infinite-dimensional example with the stated constant-sheaf limit preservation and uniformly bounded cohomological dimension of compact subsets.

Searches through the current date included arXiv, current author lists, GitHub/AI preprint result indices, and precise finite-dimensionality and local-shape keywords, before and after the proof. No equal-scope general G-space proof was located. This is still a versioned proof submission for independent mathematical verification, not a claim that the comparison search is exhaustive.

## 7. Exact finite sanity controls and reproducibility limits

The companion verifier checks literal rational Euclidean reflection/composition identities, strict-radius bookkeeping, finite suspension/double chain-homology identities over two prime fields, and all integer degree guards of the two-limit argument on a finite parameter range. These are deterministic exact sanity checks; none is a substitute for the universal topological and infinity-categorical proof in §§2–5. There are no empirical experiments, hardware results, or Lean completion claims. The proof uses published advanced results [1]–[4] explicitly; an axiom-free formalization of the full result would have to provide faithful formal implementations of those deep dependencies as well as the new argument.
