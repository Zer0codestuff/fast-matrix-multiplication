# Koszul lower bounds for the projected high-channel model

Let A_g be the 23 common-factor directions from the 2×4×7/r46 Perminov outer identity. For any choice of discarded directions, quotient the 8-dimensional A space by their span. Its kernel is checked exactly, so the active group mask is precisely the set of g with nonzero projected A_g. Let Q be any rank-d quotient-coordinate matrix and u_ij=Qe_ij.

On a stratum with r physical C coordinates, the projected outer tensor is
T_r = Σ_{i=0,1; j=0,…,3; t=1,…,r} u_ij ⊗ e_(j,t) ⊗ e_(t,i).
For exterior degree p on the A quotient, consider the linear map Λ^p(Q^d)⊗B* → Λ^(p+1)(Q^d)⊗C, given by wedging with u_ij. Its matrix is a direct sum over t of r copies of the tiny matrix for T_1. A rank-one term with nonzero A factor contributes at most binom(d−1,p) to its rank (rank of exterior multiplication by a fixed nonzero vector). Since a whole group matrix of rank s_g factors into exactly s_g terms, every physical high-group channel representation satisfies

Σ_(g surviving) s_g ≥ ceil(r·rank(K_p(T_1)) / binom(d−1,p)).

The quotient rows may be made integral by independent denominator clearings, invertible over Q. A computed rank modulo prime 1009 is at most the rational rank since a minor with nonzero residue is a nonzero integer minor. The D86 strict rows agree or improve at second prime 1013. This establishes exact lower bounds, without assuming tightness of a modular rank or using numerical SVD.

D86 effects at r=5: 2,010 of 9,436 F30 masks strengthen. In 5 cases a 7-dimensional quotient upgrades 20→24; in 249 cases a 4-dimensional quotient upgrades 15→19; and 21 2-dimensional quotients upgrade 5→10. 6,578 small modular ranks were tested. The per-row basis, p, modulo rank and rank-one charge are serialized for independent replay.

The proof is uniform in r: each recorded quotient/p/small-rank witness applies at all r with only the factor r changing. Likewise, on nested ragged strata j with multiplicities h_j and r_j kept outer C positions, use independent quotient inequalities stratum by stratum and sum: if the total concatenated missing-axis width per group is m_g=Σ_j h_j s_(g,j), then the corresponding lower bound on Σ_(g surviving) m_g is Σ_j h_j·ceil(r_j·rank(K_p(T_1))/binom(d−1,p)). No monotonicity of the independent redistributed stratum ranks is needed. This is a lower bound for the scoped grouped-channel representation, not a scalar or global tensor-rank claim for a large target.

D87 additionally tests exterior multiplication in B or C. Each output multidegree g_t counts wedge coordinates from the five disjoint (physical-C-index) slabs, and an input wedge degree pairs with a dual repeated-factor label t, adding one in that coordinate. The map is block diagonal over these multidegrees. An input saturated in all s wedge directions in its own t produces zero and is omitted exactly. Coordinate permutations of the r slabs make sorted degree-pattern blocks equivalent up to row/column permutations/signs; the orbit count is r! divided by the product of repeated-degree factorials. Independent full-map modulo replay checks the block logic. Capping tested minors gives only lower bounds and must never be treated as an exact rank of an omitted block.
