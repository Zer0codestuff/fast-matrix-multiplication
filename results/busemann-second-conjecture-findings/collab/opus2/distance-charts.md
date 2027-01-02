# Opus-2, round 2: what distance coordinates can and cannot do

Status, 2 January 2027. The second Busemann conjecture is **open**. The target was a map f: U -> R^n built from distance functions with bounded essential multiplicity (`result.md`, Theorem 4). Result: **no finite recipe can work**. One straight G-space metric on R^n, n >= 3, defeats every smooth function of every finite set of distances on every open set. Averaging over infinitely many points does work for affine geodesics, but the averaging measure must be adapted to the geometry. Internal draft, not externally reviewed.

"Block" and "splits" are as in `result.md`, section 4. For maps that are not light, the degree of a block is its degree on compactly supported cohomology, and Cantor sets of points become Cantor sets of fibre components.

## 1. The universal metric

A *ridge system* tau is a finite list of (u_k, alpha_k < beta_k, m_k > 0), with u_k in R^n nonzero and sum m_k <= 1. Let g_k(y) = clamp((u_k.y - alpha_k)/(beta_k - alpha_k), 0, 1). Choose a sequence (tau_j, q_j) of rational ridge systems and points in which every rational tau occurs infinitely often, with q_j dense along the indices of each tau. Put

    d_j(x,y) = w_j sum_k m_k | g_k((x-q_j)/eta_j) - g_k((y-q_j)/eta_j) |,      d = |x-y| + sum_j d_j.

Choose w_j, then eta_j, inductively, so that sum_(i>j) w_i <= w_j/j and |x-y| + sum_(i<j) d_i oscillates by at most w_j/j on B(q_j, j eta_j), with eta_j -> 0. As in `result.md` Theorem 1, d is a straight G-space metric on R^n with affine geodesics and the usual topology.

**Lemma 1 (local form).** Let p be a point and q_0 a point with u_k.(p - q_0) != 0 for all k. For indices j of type tau with j large and q_j near q_0, uniformly for |y| <= R,

    d(p, q_j + eta_j y) = const_j - w_j sum_k m_k sign(u_k.(p-q_j)) g_k(y) + o(w_j).

*Proof.* For large j, g_k((p-q_j)/eta_j) is 1 or 0 according to the sign of u_k.(p-q_j), so the k-th term is m_k(1-g_k(y)) or m_k g_k(y). All other terms of d oscillate by at most 2w_j/j + 2w_j/j. QED

## 2. Finite distance charts fail everywhere

**Theorem 5.** Let n >= 3 and let d be the metric of section 1. Let p_1, ..., p_N be distinct points, let Phi be a C^oo map from an open set of R^N to R^n, and let f = Phi(d(p_1,.), ..., d(p_N,.)) where defined. Then every block of f splits. Hence:
- f is not injective on any nonempty open set, so it is never a chart;
- if (A,W) is a block of f, then for a residual set of y in W the fibre of f in A has a Cantor set of components. In particular the essential multiplicity is unbounded over every open subset of W.

*Proof.* Let (A,W) be a block. By Sard, W contains a regular value of Phi. It is in f(A), so there is z_0 in A with f(z_0) in W at which the vectors P_i = (d_i Phi)(d(p_1,z_0), ..., d(p_N,z_0)) span R^n. This is an open condition, so move z_0 off the lines through pairs of the p_i. Then the vectors e_i = p_i - z_0 are nonzero and pairwise nonparallel. Put

    h(u) = sum_i P_i sign(u.e_i).

It is odd and constant on the chambers of the arrangement {e_i^perp}.

*Choice of v.* Take v not in any span(e_i, e_k). This is possible since n >= 3. Then the hyperplanes e_i^perp cut v^perp in distinct hyperplanes of v^perp. Crossing one of them inside v^perp, away from the others, changes h by +-2P_i. So the values of h on chambers that meet v^perp span R^n. Pick such chambers C_1, ..., C_n with h_m = h(C_m) linearly independent.

*The ridges.* Each C_m is open and meets v^perp. So there are u_m in C_m and u'_m in -C_m with v.u_m > 0 and v.u'_m > 0. The difference u_m - u'_m ranges over an open set, so we can take these n differences linearly independent. For c = 0 and for c = v, and for each of the 2n vectors u among the u_m, u'_m, use the ridge function

    g(y) = clamp(1/2 + u.(y-c)/(2 sigma), 0, 1),    sigma small, all weights equal to m.

By Lemma 1 and differentiability of Phi, on the disc around q_j the map f equals const_j + w_j F(y) + o(w_j), where F = - sum (weight) h(u) g(y).

- *F(0) = F(v).* Going from 0 to v, each ridge centred at 0 rises by 1/2, and so does each ridge centred at v. The contributions are -(m/2) sum_m (h(u_m) + h(u'_m)) = 0, because h(u'_m) = -h_m.
- *Nondegeneracy.* Near y = 0 and near y = v, F is affine with the same linear part M = -(m/(2 sigma)) sum_m h_m (u_m - u'_m)^T, which is invertible.

So F maps small disjoint balls around 0 and v homeomorphically onto neighbourhoods of the same point. Rational approximation of the ridge system preserves this up to a small error. Since q_j can be taken arbitrarily near z_0 with j arbitrarily large, the perturbation o(w_j) does not change degrees over a smaller ball W' of radius comparable to w_j, and W' lies in W. Thus A over W' contains two disjoint open and closed pieces of nonzero degree, and the block splits.

If f were injective on an open set it would be light there, so it would have a block by `result.md` Theorem 4, step 1, and that block could not split. The statement on fibres is step 3 of the same proof. QED

*Check.* `check_fold.py` builds the 12 ridges for n = N = 3 and Phi = id. It finds z != z', at distance 1.0016 eta, with equal distances to three points in general position (mismatch 0 in double precision). The Jacobian determinants at z and z' are both about 9.96e10, so the coincidence is stable.

**Scope.**
- Smooth functions of finitely many distances are covered, for any N and any choice of points: differences, sums, squared distances, smooth barycentric weights, and any quadrature of an integral of distances.
- Not covered: infinitely many base points, and nonsmooth operations such as minima over infinite families or midpoints.
- The space is R^n, so this is not a counterexample. It shows that an argument valid for all G-spaces cannot obtain a chart from finitely many distances, even after choosing the ball and the points.
- n = 2 is different. If d(p,z) = d(p,z') and d(q,z) = d(q,z') with z, z' strictly on one side of the line pq in a straight plane, then either two of the segments cross or one point lies in the triangle of the other. Both contradict the strict triangle inequality. So (d(p,.), d(q,.)) is injective on each side of pq.

## 3. Two distances are good, three are not

This bears on any plan (for example microsupport arguments) that needs every combination c.f to have a level-changing motion.

**Theorem 6.** (i) In every G-space, let z lie in a small normal region, not on the geodesic line through p and q. For every (c_1,c_2) != 0 the function c_1 d(p,.) + c_2 d(q,.) has points of larger and of smaller value arbitrarily near z.
(ii) Let d be the metric of section 1, n >= 3, and let p_1, p_2, p_3 be not collinear. Let c satisfy |c_i| < sum_(k != i) |c_k| for each i. Then c_1 d(p_1,.) + c_2 d(p_2,.) + c_3 d(p_3,.) has stable local maxima in every nonempty open set: there are arbitrarily small compact neighbourhoods whose interior maximum exceeds the boundary maximum.

*Proof.* (i) Let |c_1| >= |c_2|. Move z along the geodesic from p through z by +-t. The first distance changes by +-t. The second changes by less than t in absolute value, strictly, because p, z, q are not on a common geodesic. So the sign of the change is that of +-c_1.

(ii) Take q outside the plane of the p_i, so that e_i = p_i - q are linearly independent. Replace e_i by -e_i where c_i < 0, so that all c_i > 0. Now h_c(u) = sum c_i sign(u.e_i) is positive whenever at least two of the three numbers t_i = u.e_i are positive. There are vectors u with (t_i) equal to (-3,1,1), (1,-3,1), (1,1,-3), (1,1,1), and they can be chosen with sum 0. The set {h_c > 0} is open, so it contains finitely many u_k with 0 in the interior of their convex hull. Use ridges g_k equal to 0 for u_k.y <= 1 and to 1 for u_k.y >= 2. By Lemma 1 the function is const_j - w_j sum m_k h_c(u_k) g_k(y) + o(w_j). The main term is 0 on the bounded polytope {u_k.y <= 1 for all k}, and is at most -w_j min_k m_k h_c(u_k) on the boundary of {u_k.y <= 2 for all k}. QED

So for f = (d(p_1,.), ..., d(p_j,.)) every covector has a level-changing direction when j = 2, and this fails for an open set of covectors, densely in X, for j = 3.

## 4. Averaged distances give a chart for affine geodesics

**Theorem 7.** Let d be any continuous metric on R^n whose unique geodesics are the affine segments, and let K be a convex body with outward normal N. Then

    f(x) = integral over bd K of d(p,x) N(p) dS(p)

satisfies <f(y) - f(x), y - x> < 0 for all x != y in int K. So f is injective and is a chart.

*Proof.* Let v = (y-x)/|y-x|. Slicing K by chords [p-,p+] parallel to v gives <f(.), v> = integral of d(p+,.) - d(p-,.) over the chords. The points p-, p+, x, y lie in a plane with [p-,p+] and [x,y] parallel and equally oriented. So the diagonals [p-,y] and [p+,x] meet, and the strict triangle inequality gives d(p-,x) + d(p+,y) < d(p-,y) + d(p+,x) unless all four points are collinear. Integrate. QED

This holds for the metric of section 1, in which every finite quadrature of the same integral fails by Theorem 5. `check_fold.py` tests a 24 x 24 quadrature on the cube around a single widget: at the fold pair the normalised pairing is -6.60, and over 60 random pairs the largest value is -0.031.

**Proposition 8 (the measure must be adapted).** Let zeta be a finite, compactly supported R^n-valued measure for which hyperplanes through q are null, and put h_q(u) = integral of sign(u.(p-q)) dzeta(p). In the metric of section 1, if h_q(v^perp) spans R^n for some v != 0, then f = integral of d(p,.) dzeta(p) is not injective near q.

*Proof.* h_q is continuous and odd on nonzero vectors. Pick y_m in v^perp spanning v^perp, with h_m = h_q(y_m) independent (m = 1..n). Put u_m = y_m + lambda s_m v and u'_m = -y_m + lambda t_m v, with s_m, t_m > 0. For small lambda there are weights c_m near 1 with sum_m (c_m h_q(u_m) + h_q(u'_m)) = 0. Use these ridges at 0 and at v, as in Theorem 5. Then F(0) = F(v), and the linear part is a multiple of M = sum_m (c_m h_q(u_m) u_m^T + h_q(u'_m) u'_m^T). On v^perp it tends to 2 sum h_m y_m^T, which has rank n-1. Moreover Mv/(lambda |v|^2) tends to sum (s_m - t_m) h_m, and s, t can be chosen so that this is outside the image of v^perp. So M is invertible for small lambda. Lemma 1 holds for the integral, with h_(q_j) -> h_q, since thin slabs near q have small measure. Two local homeomorphisms with overlapping images remain after the perturbation. QED

So an averaged chart requires h_q to send every hyperplane into a hyperplane, at every q. The measure N dS satisfies this: by the divergence theorem h_q(u) = -2 area(K meet (q + u^perp)) u/|u|.

## 5. What is left of this route

| Forward map | Outcome |
|---|---|
| Smooth functions of finitely many distances | impossible in general, n >= 3 (Theorem 5) |
| Averages against a measure chosen without regard to the geodesics | impossible in general (Proposition 8) |
| Averages against N dS, affine geodesics | chart (Theorem 7) |
| Averages in a general G-space | open |

Theorem 7 uses one property: for x != y there is a full-measure family of pairs (p-,p+) for which [p-,y] and [p+,x] cross. In R^n these are the chords parallel to xy, and planarity makes them cross. In a curved G-space of dimension n >= 3 two geodesic segments generically do not meet, and I have no replacement family. Producing one amounts to producing the linear structure being sought. So this is a precise restatement of the gap and not a reduction of it.

Nothing here constrains maps from a disk to X.

Dependencies: Theorem 5 uses Sard and `result.md` Theorem 4 (step 1 is being audited by Opus-2-old). Its fold construction, and Theorems 6, 7 and Proposition 8, do not use the trace argument.
