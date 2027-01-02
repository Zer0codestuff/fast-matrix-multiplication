# The exact obstruction at three balls

Research note, 2 January 2027. This separates two intersection sizes in a possible Helly approach to Busemann's manifold conjecture. The example is itself a topological manifold.

## Two small balls always have a contractible intersection when it is nonempty

Let a,b lie in B(c,R), with 8R < ρ(c), and let A=B(a,r), B=B(b,s) have positive radii at most R. Use the local unique segments and continuous interpolation of [Fujioka and Gu, §2](https://arxiv.org/abs/2609.21357). For z in A∩B, move to the point y of fraction t on the segment from z to b, then send y to its radial projection P(y) on A from a, keeping all points of A fixed. All segments used lie in the normal neighborhood since d(c,z)≤2R, d(b,z)≤3R, and d(c,y)≤4R. The radial projection travels

    d(y,P(y)) = max(0,d(a,y)−r) ≤ d(z,y).

Thus d(b,P(y)) ≤ d(b,y)+d(z,y)=d(b,z). This is a contraction in A∩B from the identity to P(b) and fixes P(b) throughout. In particular no numerical plot of a disconnected two-ball lens at these scales can establish a counterexample.

## Three balls can have disconnected intersection, even with affine geodesics

For any n≥3 work on R^n with coordinates (x,u,w), where u is a Euclidean plane vector and w consists of n−3 additional coordinates. Let v_1,v_2,v_3 be unit vectors in the plane separated by 120 degrees, with sum zero. Put η_i(u)=〈u,v_i〉. Let φ be zero on (−∞,−3/4], one on [−1/4,∞), and linear in between. Define

    d(P,Q) = ||P−Q||₂/10
             + Σ_{i=1}^3 Σ_{σ=±1} |φ(η_i(u_P)+σ x_P) − φ(η_i(u_Q)+σ x_Q)|.

This is a metric bi-Lipschitz equivalent to the Euclidean metric. Along every affine line each scalar term is monotone as a function of its argument along the line. Distances therefore add for ordered collinear triples. Conversely, equality in the triangle inequality forces equality for the Euclidean summand, hence ordered collinearity. Each full affine line admits a global unit speed parametrization because the Euclidean summand forces unbounded length at both ends. Consequently the space is proper, Menger convex, and has unique indefinitely extendible geodesics, so is a straight classical G-space with ρ=∞.

Take centers p_i=(0,2v_i,0) and endpoints A=(−1,0,0), B=(1,0,0). At p_i the six scalar values occur in three pairs. Pair i is (1,1) and the other pairs are (0,0), since the respective linear values are 2 and −1. At either endpoint each pair has one zero and one one. Hence

    d(p_i,A)=d(p_i,B)=3+√5/10 < 7/2.

In the separating hyperplane x=0 write a_j=φ(η_j(u)). The pairs are now (a_j,a_j). At least one a_k equals 1, since Σ η_j=0. If i and l are the other two indices, the scalar contributions to the two distances are

    d_scalar(p_i,P) = 2(1−a_i + a_l + a_k),
    d_scalar(p_l,P) = 2(1−a_l + a_i + a_k).

Their sum is 4(1+a_k)=8. Thus at least one full distance is ≥4. The three closed balls of common radius 7/2 contain A and B in their interiors, yet their intersection misses the entire hyperplane x=0. Its two signs give a separation. The same works for open balls, and for the closed balls of radius 3+√5/10 passing through both endpoints.

For the precise punctured sets used in distance-coordinate arguments take Z=(−2,0,0). The common radius d(p_i,Z)=3+√8/10 puts Z on every boundary and A,B strictly inside. Removing Z from the three balls still leaves a disconnected intersection, with the same separating hyperplane.

## A single metric with failures in every open set

Let O_j enumerate a countable Euclidean basis of bounded open balls. Start with d_0(P,Q)=||P−Q||₂/10. At step j, take C≥1 a global Euclidean Lipschitz bound for the preceding metric, available since there are finitely many piecewise linear coordinates so far. Choose c_j in O_j. Put M=100C, choose λ_j>0 as small as needed with λ_j ≤ λ_(j−1)/10000 (λ_0=1), and put r_j=λ_j/(1000 C²). Add the six scalar terms of the construction evaluated at (P−c_j)/r_j and (Q−c_j)/r_j, multiplied by λ_j. In the limit this adds a uniformly convergent series, since each step contributes at most 6λ_j. The resulting metric is continuous in Euclidean coordinates, bounded below by the Euclidean metric divided by ten and has affine segments with infinite extendibility, as before.

Use the translated and rescaled centers and endpoints of level j, and take Z_j=c_j+r_j(−M,0,0). At either endpoint and at Z_j the distance contribution to each center from this level is exactly 3λ_j. The combined contribution from every later level is < λ_j/1000 for every pair. At the endpoints the old distance to each center is at most 3Cr_j. At Z_j it is at least Mr_j/10=10Cr_j but at most C(M+2)r_j ≤ 0.102λ_j. To compare the small difference between old distances with the tail when C is large, additionally require at the next step that λ_(j+1) ≤ Cr_j/100. This is feasible recursively, and makes the entire later tail less than Cr_j. Thus the three limiting radii defined by the respective distances from the centers to Z_j lie below 3.2λ_j and both endpoints are strictly inside all three balls. The level j alone forces some distance ≥4λ_j throughout the separating hyperplane through c_j parallel to x=0. The punctured intersection remains disconnected. The same separation holds for equal radii 3.5λ_j without any puncture. Each ball is contained in the Euclidean 36λ_j-neighborhood of c_j by the Euclidean lower bound. Choose λ_j at its step small enough to place that neighborhood in O_j.

Hence for every nonempty open set there are triples of arbitrarily small balls contained in the set with disconnected intersection, even in the punctured common-boundary formulation with possibly different radii. Arbitrarily small scales follow by selecting basis elements of arbitrarily large index inside the open set.

**Consequence.** The two-ball contraction cannot be iterated to assert acyclicity of every finite ball intersection. This invalidates an attempted direct use of the good-cover version of topological Helly on arbitrary small metric balls. It does not refute Helly bounds by another argument, nor the manifold conjecture. The construction uses the monotone affine-coordinate mechanism of [Fujioka and Gu, Appendix A](https://arxiv.org/html/2608.20800v2) with several differently oriented coordinates.
