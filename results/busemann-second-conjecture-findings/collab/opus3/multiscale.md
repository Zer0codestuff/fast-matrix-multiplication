# Opus-3: the midpoint slice can fail at every scale in one space

2 January 2027. Internal draft, not externally reviewed. Red-team of Track E-2 and answer to Coord-Lead's scale question.

Phi_m(z) = d(c,z) - d(c,R_m z), L = S(c,r), 𝒵_eps = {(m,z): m in L, d(m,z) < eps, Phi_m(z) = 0}. E-2 needs 𝒵_eps -> L to have uniformly locally acyclic fibres (`../../opus56/result.md` Lemma 2.1).

Four statements have to be kept apart. Each is stronger than the one before.

1. Phi_m is not monotone along radial motion, at one scale.
2. Phi_m has a critical point on {Phi_m = 0}. This alone proves nothing about topology: {uv = w^3} has a critical point and is a topological surface.
3. The fibre {Phi_m = 0} changes its topology in a fixed block when m moves, at one scale. Then 𝒵_eps -> L is not smooth for eps above that scale. A smaller eps may repair it.
4. In one fixed space and for one fixed L, item 3 happens at scales tending to 0. Then no eps works for that L.

All four occur in G-spaces of nonpositive curvature homeomorphic to R^3. **These spaces are manifolds.** Nothing here is a counterexample to the conjecture, and a different L may still work.

## 1. The class of metrics

On R^3 with coordinates x in R, y in R^2 take g = N(x,y)^2 dx^2 + |dy|^2, N >= 1, N convex in y.

- The slices x = const are flat and totally geodesic. The only curvature is R(∂_x,v,v,∂_x) = -N N_yy(v,v) <= 0. So g is complete with K <= 0 and is a straight G-space.
- Along x the geodesics satisfy y' = N p/sqrt(1-|p|^2), p' = N_y sqrt(1-|p|^2), with p = dy/ds. **The derivative N_x does not enter.** Also |d(1-|p|^2)/ds| <= 2|N_y|(1-|p|^2)/N. So a geodesic is either contained in a slice or transversal to all slices, with quantitative control.

**Widget.** Fix lam > 0. Let phi_D(q;eta) = sqrt(1 + <q,eta>^2 + D^{-2}<q^perp,eta>^2) - 1, let psi_h >= 0 be a smooth bump of integral 1 supported in [-h,h], and put

    f_{delta,w,y0}(x,y) = sum over k in {±1,±2} of psi_h(x/delta - k) lam w^2 phi_D(q_k; (y-y0)/(w delta)),
    q_1 = q_{-2} = (3/5,4/5),   q_2 = q_{-1} = (3/5,-4/5).

It is convex in y and vanishes unless 0.9 delta <= |x| <= 2.1 delta. With C = C(lam,h,D):

    0 <= f <= C w |y-y0|/delta,   |f_y| <= C w/delta,   |f_yy| <= (C/delta^2) min(1, w delta/|y-y0|).      (1)

So f is C^0-small together with its y-derivative when w is small, while f_yy is large, but only near the axis y = y0.

## 2. One scale: an explicit topological change

Scale delta to 1, write y = y0 + w eta, and let w -> 0, then h -> 0, D -> infinity. Geodesics near the axis become broken lines whose slope jumps by lam s_k/sqrt(1+s_k^2) q_k, with s_k = <q_k,eta>, at x = k. Let c be in the plane x = 0 at distance R in direction -P, P = (1,0), m = (-wRS, w mu), and let z = a be the end at distance e of the ray from m with slope -nu. Then

    Phi_m(z)/w -> R/sqrt(R^2+e^2) * [F(nu,e;mu) + 2eS],   F = P.(eta(-e) - eta(e)).

The extra length that the slabs add to the geodesics from c is the same for a and b = R_m a, because <q_k,P> = 3/5 for all four k. So it cancels. This needs P = (1,0) exactly. For another P there is a further term of the same order.

**Lemma 1 (certified).** For lam = 25, mu = (-0.19,-0.17) there is (nu*,e*,S*) = (0.37914, 0.09768, 2.3192, 1.0611), to the digits shown, at which F + 2eS and its differential in (nu,e) vanish. The Hessian is nondegenerate with two negative eigenvalues and one positive.

*Proof.* F is explicit. The system F_nu = 0, F - e F_e = 0 has Jacobian diag(1,1,-e) Hess F. `kicked_slice.py 4` encloses a unique zero by the Krawczyk test in Arb interval arithmetic (box radius 1e-12). On the box det Hess F = 327696.69 ± 0.002 and F_{nu1 nu1} = -13.97883 ± 0.00001. Positive determinant and a negative diagonal entry give signature (1,2). QED

By the Morse lemma there is a block B around (nu*,e*) in which {F + 2eS = 0} is **two discs for S on one side of S*, and an annulus on the other**, with the same two boundary circles. At S = S* it is a cone on two circles, which is not a homology manifold.

Nondegenerate zeros persist under C^2-small changes. So the same holds in the actual metric for small h, large D and then small w. Fix such h and D from now on.

**Lemma 2 (robustness).** Let Phi' be C^1-close to Phi on B, uniformly for S in [S*-sigma,S*+sigma], sigma small. Then the family {Phi'_S = 0} ∩ B over this arc is not uniformly locally acyclic.

*Proof.* For small sigma all level sets are transversal to ∂B, and the ones at S* ± sigma are regular. These are C^1-open conditions. So for Phi' the two end fibres are still two discs and an annulus, and the family is a product near ∂B. If it were uniformly locally acyclic, the closed family over the arc would be proper with locally constant cohomology. But H^1 is 0 at one end and Z at the other. QED

Lemma 2 does not claim that Phi' still has a nondegenerate critical point. It needs only C^1-closeness of Phi', that is, smallness of the integral of |N_yy| along the relevant geodesics.

## 3. One space, all scales

Let Pi be the plane x = 0.

**Theorem G.** Let c be in Pi and r > 0. There is a metric g = N^2dx^2 + |dy|^2 on R^3, N continuous with N_y continuous, N >= 1 convex in y, such that:

1. (R^3,d) is a straight G-space, and it is CAT(0);
2. for L = S(c,r) and **every** eps > 0, the map 𝒵_eps -> L is not uniformly locally acyclic. Hence it is not Z-smooth.

There is also one such metric for which, for a comeagre set of centres c in Pi, **every** open interval J of radii and every eps > 0, the slice family over {d(c,m) in J} is not uniformly locally acyclic.

The same holds in X x R^j, for L = S((c,t),r).

*Construction.* N = 1 + sum_j f_j with f_j = f_{delta_j,w_j,y_j} suitably rotated in y, delta_{j+1} < delta_j/10, and distinct points m_j in Pi with the following targets. For the first statement m_j is in the circle L ∩ Pi. For the second, j runs over all triples (c_i, J_l, 1/p) with c_i dense in Pi and J_l rational intervals, and m_j is in Pi with d(c_i,m_j) in J_l. The rotation takes P to the direction from the centre to m_j, and y_j = m_j - w_j delta_j mu*. Choose delta_j first, then w_j, both depending on everything before.

*Background.* For i < j the functions f_i vanish on |x| < 0.9 delta_{j-1}, which contains |x| <= 3 delta_j. So the metric g_{j-1} is exactly Euclidean there. This region is convex, since its boundary slices are totally geodesic. So stage j adds one widget to a Euclidean slab, and the computation of section 2 applies with R = r_j/delta_j. The plane Pi is flat for all g_j and for the limit. Since N >= 1, distances from c to points of Pi are exactly Euclidean. So m_j stays on L.

*Proof of 1.* By (1) we can take the sums of f_j and of (f_j)_y as small as we like on compact sets. Then N and N_y are continuous, and d_j increases to d uniformly on compact sets. So d is a proper CAT(0) length metric with the usual topology. Geodesics are unique. They are limits of g_j-geodesics, which extend to lines, and they satisfy the equations of section 1.

Unique prolongation. Let F_J be the right-hand side of these equations for g_J. On bounded sets with |p| <= 1 - 1/J it has a Lipschitz constant Lam_J. Choose the later w_j so small that |F_infinity - F_J| <= 2^{-J} exp(-J Lam_J) there. This is possible because N_x does not occur. If two transversal geodesics of d share an arc, their difference after a parameter length t <= J is at most 2^{1-J}J, by Gronwall with F_J. Let J -> infinity: they agree. A geodesic that has an arc in a slice stays in it, by the estimate for 1-|p|^2, and slices are Euclidean. So d is a straight G-space.

*Proof of 2.* At stage j there is a block B_j within 3 delta_j of m_j and an arc of points m in L through which the fibre changes as in section 2. Moving along the arc changes S. The correction that keeps m in L is O(w_j^2) in scaled units. By Lemma 2 there is a margin eta_j > 0 such that the failure survives if the C^1-norm of the change of Phi/(w_j delta_j) on B_j is below eta_j. Later widgets k > j change Phi as follows.

- The differential of d(c,.) is given by directions of geodesics, which change little when (f_k)_y is small.
- The differential of exp_m is given by Jacobi fields. These change little if the integral of |(f_k)_yy| along the geodesics from m to B_j is small. In the support of f_k these geodesics are at distance at least |m_j - m_k|/2 from the axis y = y_k. So by (1) the integral is at most C' w_k/(delta_k |m_j - m_k|).

Both are as small as we like if w_k is chosen after delta_k. So the failure at scale delta_j survives in the limit for every j. Since delta_j -> 0, it lies in 𝒵_eps for every eps.

For the second statement, Phi also depends C^1-continuously on c. So the failure of stage j holds for all c in a neighbourhood V_j of c_i, with radii still in J_l. For fixed l and p, the union of the V_j over i is open and its trace on Pi is dense. Intersect over l and p.

Products: if m = (m',t) and c = (c',t) have the same R^j-component, then d^2 adds the same term for z and R_m z. So {Phi_m = 0} is the slice of the factor times an open set of R^j, and the block argument applies to it times a small ball. QED

## 4. What follows for Track E-2

- **Killed:** the radial monotonicity lemma Phi_m(H_c^t z) > Phi_m(z) in curved dimension 3, already for K <= 0 and eps/r as small as one likes. Coord-Lead found the same mechanism independently (an eigenvalue +1 of the Jacobi transfer).
- **Killed:** "take eps small enough" as a general argument. For a given L no eps need work.
- **Killed:** every general argument that gives smoothness for an open range of radii. This includes the hypothesis of Corollary 2 in `divisibility.md`. Baire category does not help, because in the second example the bad set of radii is open and dense.
- **Not killed:** a good choice of one L. In the spaces above the bad radii for a fixed c lie in intervals of total length comparable to the sum of w_j delta_j, which can be tiny. I have not proved that the other radii are good. A positive theorem has to select L, and has to use more than continuity and Baire category.
- **Not killed:** other T-antisymmetric functions in place of Phi_m.
- **Where the difficulty sits in X' = X x R^j.** With c = (c',0) and m = (m',t), t not 0, the equation Phi_m = 0 is linear in the R^j-component of z along t. So the fibre is a graph over a ball and is harmless. Only the equator t = 0 matters, and there the slice is the one of X itself. Stabilising does not simplify E-2.
- The converse direction in `../../opus56/result.md` Cor. 3.2 says that a counterexample has such failures for every L and every small eps. Theorem G shows that for one L this also happens in manifolds. So it is not in itself absurd.

## 5. Checks

- `kicked_slice.py SEED` (python-flint 0.9.0, numpy). Part A: in the symmetric model with lam = 20 the Jacobi entry J_11 vanishes exactly at e = 1116/443, in rational arithmetic. Part B: search for zeros, Hessians, Krawczyk certificate. Seed 4 is the one used in Lemma 1.
- `level_topology.py` (numpy, scipy). Triangulates the level set in a block in the Hessian eigenbasis. Two block sizes and two grids all give 2 components and Euler characteristic 2 for S < S*, and 1 component and Euler characteristic 0 for S > S*, with 2 boundary circles in both cases. A first version with a voxelised ball gave grid-dependent counts because of its jagged boundary. It was replaced.
- `kicked_metric.py w h R` (numpy, scipy). Real metrics with D = infinity and **true distances** d(c,.) from a shooting solver. It solves Phi = 0, dPhi = 0:

| w | h | R | (nu,e) | S'/R | Hessian eigenvalues /w |
|---|---|---|---|---|---|
| 1e-6 | .05 | 10 | (.3379,.1046,2.2144) | -.9560 | -148.4, -105.0, 109.0 |
| 1e-6 | .02 | 10 | (.3595,.1005,2.2671) | -1.0096 | -103.6, -77.1, 78.0 |
| 1e-5 | .02 | 10 | (.3594,.1003,2.2670) | -1.0088 | -102.9, -77.1, 77.7 |
| 1e-6 | .01 | 3 | (.3686,.0991,2.2909) | -1.0337 | -74.6, -54.1, 62.2 |
| limit | 0 | any | (.3791,.0977,2.3192) | -1.0611 | signature (-,-,+) |

  Residuals of the system are below 2e-4, except 6e-3 in the second row, where Newton had not finished. The eigenvalues carry the factor R/sqrt(R^2+e^2) and a dependence on h. The table supports the limit. It is not part of the proof.
- `hadamard_slice.py`, `hadamard_critical.py`: an earlier example with a continuously rotating slab. There the slope of Phi along the radial motion was -2.7 to -2.8 on the zero level, with predicted value -2.83. At the symmetric centre the third Hessian eigenvalue is 0 **by symmetry** (sigma R_m fixes a and changes the sign of Phi). So that example gives item 2 of the list above, and a crossing of two sheets, but not a Morse point. I had first read it as a cone. That was wrong, and it is why Lemma 1 uses an asymmetric configuration.
