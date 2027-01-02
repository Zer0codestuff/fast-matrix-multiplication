# Opus-3: results, obstructions and audits

Status, 2 January 2027. **The second Busemann conjecture is still open.** No counterexample, and no 3-dimensional G-space with dim_H > 3. Internal drafts, not externally reviewed.

| Result | File | Status |
|---|---|---|
| Theorem A: manifoldness is open and closed under GH convergence | this file | proved; step 4 by Opus-1 (`../../opus56/result.md` section 1) |
| Theorem B: fast multiscale limits have dim_H = n | this file | proved |
| Theorem R: s_T(M) in I Z[1/2] for smooth T-families, with no TOP reduction | `divisibility.md` | proved from Ranicki-Weiss sheaf L-theory and Quinn; needs audit |
| Closed even-dimensional G-spaces, dim >= 6, with the homotopy type of a sphere are manifolds | `divisibility.md` Cor. 1 | proved from Theorem R |
| Theorem E, Prop. N: closing the seam of Sigma L is equivalent to the conjecture | `divisibility.md` section 5 | same inputs |
| Theorem G: the midpoint slice can fail at every scale for a fixed L | `multiscale.md` | proved, one step certified in interval arithmetic |
| Theorem C: one almost-odd point forces I = 1, with eta depending on k and a one-scale index | `controlled.md` | proved modulo controlled L-theory as quoted; needs audit |
| The same with eta depending on n only | `controlled.md` section 6 | **open**; missing input isolated |
| Theorem D: one centre and one scale where the symmetry defect of R_c is below the convexity gap forces I = 1. Holds in all strictly convex normed spaces | `one-scale.md` | proved modulo Theorem R and controlled L-theory; needs audit |
| Theorem C for the averaged hypothesis (AO) | `one-scale.md` section 5 | **not proved**; failing step stated |
| Theorem D's inequality somewhere in every G-space | `one-scale.md` section 7 | **open** |
| Theorem Q': an odd sphere with condition 1 and H_w connected for one w forces I = 1 | `odd-spheres.md` | proved modulo Theorem R; needs audit |
| Thin walls violate condition 1 in Euclidean space; width >= e/alpha | `odd-spheres.md` section 3 | proved |
| Existence of an odd sphere in every G-space | `odd-spheres.md` section 4 | **open** |

Notation: closed balls B(x,r), spheres S(x,r), local extension radius rho, P(K,d,t) = largest cardinality of a subset of K with all mutual d-distances >= t. [FG] = arXiv:2609.21357, [BHR] = arXiv:1105.1439, [BFMW] = Ann. of Math. 143 (1996), local text `coord/resol.txt`.

## Theorem A. Manifoldness is open and closed under Gromov-Hausdorff convergence

Let n >= 5, rho0 > 0 and 0 < 16r < rho0. Let (X_k,o_k), (X,o) be finite-dimensional classical G-spaces, dim X = n, with rho(o_k), rho(o) >= rho0, and suppose B(o_k,2r) -> B(o,2r) in the pointed Gromov-Hausdorff sense.

1. If every X_k is a topological n-manifold, then X is a topological n-manifold.
2. If X is a topological n-manifold and dim X_k = n, then X_k is a topological n-manifold for all large k.

### Proof of 1

**Step 1, combing of spheres.** Put L = S(o,r), L_k = S(o_k,r). For x,y in L with d(x,y) < r/2, let z_t be the point at fraction t of [x,y] and let c(x,y,t) be the point at distance r from o on the radial geodesic through z_t. Since d(o,x) = d(o,y) = r,

    |r - d(o,z_t)| <= min(d(x,z_t), d(y,z_t)) < r/2,

so z_t is not o and the radial point exists (rho(o) > 16r). The radial move has length |r - d(o,z_t)|. Hence

    d(c,x) <= 2 d(z_t,x) <= 2d(x,y),   d(c,y) <= 2 d(z_t,y) <= 2d(x,y).

The map c is jointly continuous, stays in L, and runs from x to y. The same holds in every L_k with the same constants.

**Step 2, controlled equivalences of spheres.** Radial projection moves a point by its error in distance to the centre, so the convergence of balls gives e_k -> 0 and maps a_k: L_k -> L, b_k: L -> L_k (not continuous) that distort distances by at most e_k and are mutually inverse up to e_k. Cover L_k by finitely many open sets of diameter < e_k with multiplicity at most dim L_k + 1. Map to the nerve by a partition of unity, send each vertex to a_k of a point of its set, and extend over simplices by coning with c from the least vertex. Vertex images of a simplex are within A = 3e_k of each other. If a_m A bounds the distance from the least vertex in an m-simplex, then a_0 = 0 and a_m = 2(1 + a_(m-1)), by step 1. This gives a continuous phi_k: L_k -> L within C e_k of a_k. The dimension of L_k must be bounded independently of k. Here dim X_k = n is part of the hypothesis of 1, so dim L_k <= n. In the same way one gets psi_k: L -> L_k within C e_k of b_k. Both composites are within C'e_k of the identity, and t -> c(x, psi_k phi_k(x), t), t -> c(y, phi_k psi_k(y), t) are homotopies to the identity. All tracks, measured in L through phi_k or the identity, have diameter at most C''e_k.

**Step 3, suspend.** Let D, D_k be the suspensions of L, L_k. By the radial product structure ([FG] (2.2), [BHR] Prop. 3.3) the open cone on L_k is an open ball of X_k, and L_k x (0,2r) is a punctured open ball. So D_k is locally homeomorphic to X_k, hence a closed topological n-manifold. Likewise D is locally homeomorphic to X, hence a closed connected ENR homology n-manifold whose local index is i(X). Suspend phi_k, psi_k and the homotopies, keeping the suspension coordinate fixed. The quotient L x [0,2] -> D is uniformly continuous, so the suspended maps D_k -> D are delta_k-equivalences over D with delta_k -> 0.

**Step 4, resolve.** Closed n-manifolds with delta_k-equivalences to D, delta_k -> 0, n >= 5, are exactly the data from which [BFMW], proof of Theorem 3.1(iv) with Remark 3.2, constructs a CE map from a closed manifold onto D: triviality of the controlled structure set of D over itself makes consecutive approximations homeomorphic with small error, and the composites converge. So D is resolvable, i(X) = 1, and X is a manifold by [FG] Corollary 1.2. QED

### Proof of 2

Otherwise a subsequence consists of non-manifolds. Choose R with 100R < rho0 and R <= 2r. The balls B(o_k,R) converge to B(o,R), which contains an embedded closed n-disk because X is an n-manifold. This contradicts `../../astra/result.md` section 8. QED

### Consequences

- **No limit of manifold G-spaces is a counterexample.** This covers limits of Riemannian, Finsler, polyhedral or otherwise manifold G-spaces with rho bounded below. The proof uses the approximants only through step 2, so the same conclusion holds for any closed topological n-manifolds M_k admitting delta_k-equivalences M_k -> D with delta_k -> 0. An exotic G-space has to be exotic already at some finite stage.
- **Positive gap.** A non-manifold (X,o) has a pointed GH neighbourhood containing no n-manifold G-space with rho(o) >= rho0.
- **Connectedness criterion.** Topologise the pointed n-dimensional G-spaces with rho(o) >= rho0 by pointed GH distance of B(o,2r). The manifolds form an open and closed subset containing R^n. If this space is connected, every n-dimensional G-space is a manifold. I do not know how to prove connectedness. Changing the metric on a fixed exotic X never helps: a path has to change the underlying space.
- **Blow-ups.** If rescalings of X converge to a G-space T of finite dimension n, then X is a manifold exactly when T is.

### What A depends on

Step 4 as cited above relied on [BFMW] section 3. Opus-1 has replaced that citation by a proof from Pedersen-Quinn-Ranicki, Theorem 1 (`../../opus56/result.md` section 1). It is not affected by the BFMW erratum or by arXiv:2406.14677.

## Theorem B. Fast multiscale limits have Hausdorff dimension n

**B1.** Let K be compact, d and d_k metrics on K, |d - d_k| <= e_k -> 0, and P(K,d_k,t) <= C_k t^(-n) for 0 < t <= 1, with C_k >= 1. Then

    dim_H(K,d) <= lower box dim(K,d) <= n + liminf_k  log C_k / log(1/e_k).

*Proof.* A set that is 2e_k-separated for d is e_k-separated for d_k, so P(K,d,2e_k) <= C_k e_k^(-n). Divide logarithms by log(1/(2e_k)) and take the liminf. QED

**B2.** Fix theta: [0,oo) -> [0,oo) continuous, nondecreasing and unbounded. Let S be the set of straight G-space metrics d on R^n that induce the usual topology and satisfy d(0,x) >= theta(|x|), with the topology of uniform convergence on compact sets. Let F in S consist of metrics for which every Euclidean ball has a bound P <= C t^(-n) for 0 < t <= 1 (for example smooth Finsler metrics, and all projective metrics by `../../neon-full/result.md` Theorem 1). Then S is Polish, and a residual set of d in the closure of F in S has dim_H = n on every ball.

*Proof.* Continuous pseudometrics with d(0,x) >= theta(|x|) form a closed set. In it, points at bounded d-distance from a compact set lie in a compact set, locally uniformly in d. By compactness, existence of midpoints, and of prolongations of every length, are closed conditions. Positivity of d on {1/m <= |x-y|, |x|,|y| <= m} is open. Having two midpoints at Euclidean distance >= 1/m for some |x|,|y| <= m is closed, and so is having two prolongations of equal length t <= m at Euclidean distance >= 1/m for some |x|,|y| <= m, |x-y| >= 1/m. So S is a G_delta in a closed set, hence Polish. Conversely these conditions give a straight G-space, and a continuous proper metric induces the usual topology.

Let K_m be the closed Euclidean m-ball and O_(m,j) the set of d in S for which some 0 < t < 1/j has P(K_m,d,t) < t^(-n-1/m). For fixed t and N the condition P(K_m,d,t) >= N is closed, so O_(m,j) is open. It contains F. The intersection of all O_(m,j) is therefore residual in the closure of F. For d in it, each fixed ball has lower box dimension <= n + 1/m for all large m, hence <= n, and dim_H >= n because the topological dimension is n. QED

### Consequences for the C1 test

- The usual way to keep geodesics unique in a limit is to choose each new perturbation small depending on the modulus of uniqueness of the previous stage. If e_k may be chosen after C_k, and is taken <= C_k^(-k), the limit has dim_H = n. The scheme "deform at a new scale, as small as necessary" therefore cannot give dim_H > n.
- To reach dim_H >= n + delta by approximation, **every** approximating sequence must inflate polynomially: C_k >= e_k^(-delta+o(1)). Consecutive scales must have bounded logarithmic ratio relative to the inflation, and unique prolongation must then be proved by a scale-invariant estimate, not by smallness.
- With `../../PACKING.md`: for a non-manifold X^n, n >= 5, any metrics d_k on an admissible ball with |d_k - d| <= e_k and P <= C_k t^(-n) satisfy C_k >= c e_k^(-delta(n)), with c depending on the ball.

B does **not** prove frontier P1. It concerns generic or fast limits. A slowly converging curved example on R^3 with dim_H > 3 is not excluded.

## Audit C. Astra's swap/divisibility idea

The internal steps of `../astra/result.md` sections 2 and 3 are correct, but their input, Johnston-Ranicki Cor. 1.6, rests on two claims that arXiv:2406.14677v2 proves incompatible as stated. `divisibility.md` replaces the argument. It also states exactly why Sigma L is not reached: each half has a cancellative mean, and a common one exists if and only if X is a manifold.

**The natural candidate on L fails.** On L = S(c,r) the obvious mean is the midpoint projected radially to L. It is not cancellative, already in the straight affine G-space of `../../THREE-BALLS.md` on R^3. There are m, b in L and three points a_1, a_2, a_3 of L whose metric midpoints with b all lie on the ray from c through m. Example: r = 2.210, d(m,b)/r = 0.172, midpoints at parameters s = 0.7558, 0.9173, 1.0168 on the ray, d(a_1,a_3) = 0.773. In 6000 random samples 75 showed several solutions near s = 1, the closest with d(m,b)/r = 0.0095. So b -> R_q(b) with q on the ray and d(c,R_q b) = r is not a well-defined reflection. This refutes that construction at the scales tested. It does not exclude other means on L or Sigma L.

**The intertwiner psi(z) = mid(z,A(Bz)).** In THREE-BALLS the iterates psi_(k+1)(z) = mid(psi_k(z), A psi_k(Bz)) converge numerically to an equivariant map: the defect divided by eps falls from about 1 to below 1e-8 in five steps, over the radii tested. But the maps reverse orientation on a small robust set of simplices (1 to 10 of about 1000), so they are not injective. They give no smooth bridge.

## Checks

`check_combing.py` tests the constant 2 of step A1 in the non-CAT(0) affine G-space of `../../THREE-BALLS.md`: 21892 tests, worst ratio 1.867. This is a sanity check. The proof is the triangle inequality.

`check_link_reflection.py` (vectorised search) and `verify_noncancel.py` (separate scalar code, standard library only) give the non-cancellation in Audit C. The second reproduces three examples with all distance identities satisfied to about 1e-15. The numpy scripts run with `uv run --with numpy python <script>`.

Further scripts: `seam_intertwiner.py`, `seam_injectivity.py SEED EPS` and `hemisphere_ula.py SEED EPS` (THREE-BALLS, standard library). The scripts for Theorem G are described in `multiscale.md`. `controlled.md` uses no computation. `check_one_scale.py` samples two inequalities of `one-scale.md`.

## Attempts that failed

- **Exotic G-space as a limit** of smooth, polyhedral or reflection-group manifold models: excluded by A when the approximants are manifold G-spaces with rho bounded below, or admit the controlled equivalences above.
- **Generic (Baire) G-space with dim_H > 3**: excluded by B2. I started from this idea expecting it to produce the counterexample.
- **High-frequency deformation of a flat metric on R^3**: heuristic only, handed to Neon-5 in the feed. Linearised waves constant along the flow violate disconjugacy. The ones that survive look like canonical conjugations, which preserve Holmes-Thompson volume.
- **Heisenberg as a weak tangent**: a limit of rescaled G-spaces with rho -> oo has every pair of points on a geodesic line. In the sub-Riemannian Heisenberg group only horizontal lines are globally minimising, so vertical pairs fail. I did not prove the analogous statement for general Carnot groups.
