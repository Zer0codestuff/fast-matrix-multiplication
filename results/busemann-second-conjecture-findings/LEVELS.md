# Thickening maps in double distance levels

Proposed reduction for the second Busemann conjecture, 2 January 2027. This uses the small point-inverse argument in [§6 of the transfer note](astra/result.md). The reduction below does not require the exact levels to be ANRs, to be locally flat or to carry a flow. It does not show that they always admit the needed maps.

Fix a finite-dimensional classical G-space X, with n = dim X ≥ 5, a center c, 0 < 8r < ρ(c), L = S(c,r), p in L and 0 < s < 2r. Let h(z)=d(p,z) on L, E = {z in L : h(z)=s}. [Fujioka and Gu, §2, Lemma 2.2](https://arxiv.org/html/2609.21357v1) give a continuous operation T(z,t) on a closed band h⁻¹(J), where J is a compact subinterval of (0,2r) with s in its interior. For 0<t<t₀ it satisfies

    T(z,0)=z,   d(T(z,t),z) ≤ 2t,   h(T(z,t)) > h(z).

In particular, no monotonicity between two positive times is assumed.

**Claim.** There is a constant a(n)>0 such that a single continuous map f:[0,1]^(n−2)→E with every point inverse of sup-norm diameter less than a(n) implies X is a topological n-manifold. In particular it would suffice that any one such E contain a topologically embedded closed (n−2)-disk. A hypothetical counterexample excludes even these small-fiber maps in every such E.

**Proof.** Write d_n for the threshold in §6 of the transfer note, and fix 0<a<min(1/4,d_n/(4√n)). Put

    σ = min {d(f(u),f(v)) : ||u-v||_∞ ≥ a}.

This number is positive by compactness if the fiber hypothesis holds with constant a. Fix an integer m>2/a, and let t_1 < min(t₀,σ/5) be positive. Write q(z,t)=h(T(z,t))-h(z). Choose t_1>t_2>...>t_m>t_(m+1)=0 so for j=1,...,m−1,

    max {q(z,t) : z in h⁻¹(J), 0 ≤ t ≤ t_(j+1)}
      < min {q(z,t) : z in h⁻¹(J), t_j ≤ t ≤ t_1}.

Each right side is strictly positive by compactness. Uniform continuity at time zero allows the next choice. Parametrize these times by a piecewise linear decreasing function τ with τ((j−1)/m)=t_j. Define

    P(u,w) = T(f(u),τ(w)).

If two P-values coincide, the corresponding u's differ by less than a in sup norm since both endpoints moved by at most 2t_1 and 4t_1<σ. The w's differ by at most 2/m: if separated by more, there are two consecutive marks of the subdivision between them, so the two height increments lie on opposite sides of a strict gap. The starting heights are the same. This proves the claimed bound on w. The argument includes the last interval adjacent to time zero, since two strict interior marks suffice for a distance greater than 2/m.

Now take radial coordinates centered at c. Place P(u,w) at radial distance r(1+v/2) for 0≤v≤1 along its ray. By the radial product description in equation (2.2) of the same paper, equality of these images forces equality of v and equality of P. Thus this n-cube map has all point-inverse diameters less than a in sup norm. Restrict along z ↦ (z+1)/2 from the Euclidean unit n-disk into the cube. Its point inverses have Euclidean diameter at most 2√n a < d_n. Its image is contained in the contractible normal open ball of radius 2r. The transfer criterion gives index one, and Fujioka and Gu, Corollary 1.2, gives the conclusion.

**Robust form.** It is also enough to have continuous approximations into L whose heights converge uniformly to s and for which the displayed separation σ is bounded below by the same positive constant. Use the same t_j for every map, with t_1 chosen using the common bound. The finitely many inequalities have a positive minimum gap. For sufficiently accurate approximations twice the height error is smaller than this gap, so the collision argument is unchanged. Height error tending to zero by itself would not suffice.

**Scope check.** Proposition 3.3 in the same paper identifies E as a homology manifold in Mitchell's sense. This does not construct an embedded disk, nor imply the small point-inverse hypothesis. The extension from one to two real parameters above works precisely because we have one strict level-changing motion and an independent radial coordinate.
