# A897–A899: colored correction principle and a six-rank floor

## Formal rigidity of separated 60-term presentations

Let U=⊕U_i and W=⊕W_i for the four cells, while the intrinsic V spaces
V_i are pairwise disjoint (though not collectively direct). At a
separated 15+15+15+15 presentation the (U_b,W_a) off-diagonal sector
of the differential, b≠a, has exactly two pieces:

  sum_a δu^(b)⊗v_a⊗w_a + sum_b u_b⊗v_b⊗δw^(a).

Since V_a∩V_b=0, both must vanish independently. The 15 paired dyads
of each opposite pair of each cell are independent: any dependence
would remove a term from the rank-15 decomposition. Thus every
off-diagonal δu or δw must vanish. Similarly a first-order motion
into a new outside U/W complement must vanish, since its sector has
only one source. In a formal power-series family, take the first
degree where any off-channel coordinate is nonzero. Its coefficients
give exactly the same injective system, since terms involving two
off-channel coordinates start at a higher degree. Contradiction.
This does not exclude other components, degenerations with poles,
nonminimal intermediate rank, or helper changes.

A897 independently computes the twelve physical cross blocks, each
with 180 columns, from the exact integer A892 scheme. The full rank
2160 is reproduced over F_101 (so also over Q), and separately F_2.

## Exact transfer parametrization under a V-color restriction

Require each term's V factor to belong to one of the four original
V spaces, but let U and W be arbitrary, not tied to their cells.
There are no pairwise intersections, so every nonzero V factor has a
unique color. Pass to the canonical Mat3 coordinates of A891. Write
P_i for the isolated 15-product tensor, embedded into the full
U and W supports but using a shared abstract V=Q^9. Denote by Y_i the
canonical tensor represented by terms of color i. Because the fourth
V embedding is exactly the signed sum of the first three, equality
of the physical tensor is equivalent to

  Y_i = P_i − σ_i E  for i=0,1,2,
  Y_4 = P_4 + E,

where σ=(+1,−1,−1) and E is one arbitrary tensor in U⊗Q^9⊗W.
This is necessary and sufficient, not a component-wise relaxation.
Thus the minimum number of products for V-colored formulas is the
minimum of the sum of the four indicated tensor ranks.

## Lower bound on the transfer tensor

Let r=R(E)>0, and let S_U,S_W be its intrinsic factor spaces, of
dimensions u,w. Put u_i=dim(S_U∩U_i), w_i=dim(S_W∩W_i), d_U=u−u_i,
d_W=w−w_i. We prove that either sign of E satisfies

  R(P_i±E) ≥ 15 + max{ d_U − min(r−d_W,u·w_i),
                       d_W − min(r−d_U,w·u_i) }.

Given a *minimum* decomposition of P_i±E, each factor span is its
intrinsic mode space. In fact the opposite dyads are independent,
so contraction of an arbitrary quotient annihilator forces each
factor into the actual support. The quotient by U_i of the intrinsic
U space therefore has dimension d_U: the projection of P_i to the
quotient is zero and that of E has U flattening rank d_U. Select
d_U factor vectors whose images are a basis and project to U_i
along a complement containing them. This preserves P_i and drops
d_U summands.

Independently, in a minimum decomposition of E select d_W W factors
independent mod W_i. Projection to W_i along a complement containing
them drops d_W terms of E; its image on S_W lies inside S_W∩W_i.
Thus the remaining E tensor has rank ≤min(r−d_W,u·w_i), even after
the previous U projection. Subtract this remaining E tensor from the
projected presentation of P_i±E; the rank of P_i is exactly 15.
This proves the first inequality. Swap U/W for the second.

Since the four U_i and four W_i are direct, Σ u_i≤u and Σ w_i≤w.
In particular the sum of prices is ≥3(u+w)−4r, and always
1≤u,w≤r≤uw for a nonzero E. Bounds 0≤u_i,w_i≤6 also hold.

A898 exhausts these integer intersection profiles for the weaker
price max(d_U+d_W−r, d_W if u_i=0, d_U if w_i=0). A899 uses an
independent min-plus DP, reproduces that baseline, and upgrades to
the displayed stronger bound. It certifies nonnegative sum for every
r=1,...,6. At r=7 the bound alone can be negative, first witnessed at
u=w=4 with all (u_i,w_i)=(1,1): this is a dimension profile, not a
realizable rank-saving transfer. A V-colored 59-product quartic
scheme thus requires a common E of rank at least 7. Uncolored V
factors outside these four spaces may evade this parametrization.

Reproduction: fmm_a897_coupled_quad_cross_jacobian.py;
fmm_a898_colored_correction_dimensional_bound.py --max-rank 8;
fmm_a899_colored_correction_dimensional_dp.py --max-rank 9.
No rank-312 formula or global 59 obstruction claimed.
