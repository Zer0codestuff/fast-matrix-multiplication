# F728. The nonlocal slope barrier for every five-column circuit pencil

Private checkpoint extending F727 to **all** fixed 4×5 coefficient matrices M whose four-column minors are all nonzero, even if the derived interpolation points collide or have exceptional collinearities. Over an infinite constant field (equivalently after extension to one), the same triangular masked width-t tensor and packet architecture satisfy

    Σ rank(Q_i) ≥ 4t + ceil(t/5).

This continues to permit arbitrary nonlocal paired matrices, arbitrary rank redistribution and ramification. The assumptions remaining are the precise two-level first-factor pencil, the circuit condition on M, and ε²Q_i regular. No claim is made for unrestricted border rank. Use the same target, symbols and DVR conventions as F727.

## 1. Five affine points and collision accounting

Let λ generate ker M; all λ_i are nonzero. Solve M A=e_a, M B=e_b and write (u_i,v_i)=(A_i/λ_i,B_i/λ_i). For the normalized regular matrix P_i'=ε² Q_i/λ_i, its leading matrix is

    P_i'(0)=e_top⊗[u_i I,v_i I,0]+Z.

Let H_0 be the two-dimensional space spanned by c'=(λ_i c_i) and d'=(λ_i d_i). It is exactly the annihilator of (1,u,v) in K^5. Indeed these three columns are independent by applying M to their λ-scaled versions; c',d' are independent and annihilate them. Consequently there are at least three distinct affine points and they are not all collinear.

Group nodes into clusters C of equal (u_i,v_i), of sizes s_C. The top kernels K_C now coincide within a cluster and are disjoint in direct sum across distinct clusters: choose a single linear combination of the x,y input tests separating the finitely many distinct points, and use the distinct eigenvalues as in F727. Let d_C=dim K_C, D=Σ_C d_C, e=t−D. Let W_C be the corresponding width summands. Top row block W_C of P_i'(0), for i not in C, has leading columns x_C,y_C with coefficients u_i−u_C,v_i−v_C. Changing x,y basis just for the pivot test makes the first difference nonzero simultaneously. For i in C the block is zero.

Write r_i=rank Q_i, U=Σ r_i−4t. If s_C=1, then r_i≥t−d_C. If s_C≥2, for every distinct pair i,j∈C the vector e_i−e_j lies in H_0. It is the coefficient weight for a nonzero combination of c,d. Thus (P_i'−P_j')/ε² tends to the corresponding matrix αc+βd of the masked tensor. Every such nonzero combination has rank exactly 2t: it maps (x,y) surjectively onto middle output by αx+βy, and w injectively into the separate top and third outputs by (βw,αw). Rank semicontinuity and the sum bound give r_i+r_j≥2t. Averaging over pairs gives Σ_{i∈C}r_i≥s_C t.

Let τ_C denote the nonnegative slack in the displayed bound for each cluster. Then

    U=e+Σ_(s_C≥2) d_C+Σ_C τ_C ≥0.

Pivot packet i on the top rows belonging to all clusters other than its own C(i), and the corresponding x-test columns, as in F727. Let b_i be its regular residual rank, i.e. b_i=r_i−(D−d_C(i)). The total satisfies

    B=Σ b_i = U+4e+Σ_C(s_C−1)d_C ≤ 5U,

since s_C≤3 (at least three distinct points) and e+Σ_(s_C≥2)d_C≤U. Unlike the singleton proof, this accounts for distinct collision classes in the budget.

## 2. A two-moment criterion and a single-moment criterion

For any active packet subset I ⊂ {1,…,5}, fix the pivots above. Ensure every C with d_C>0 has an i_C∈I outside C, and choose the gauge H as in F727 with H E_(i_C)|W_C=U_(i_C)^3|W_C. Form S from R_i^3−H R_i^g for i∈I, with regular quotient π; then dim S≤Σ_{i∈I}b_i. This gives π(P_i'^3−H P_i'^g)=Δ_i V_i on I, with the selected gauge columns zero.

For a set of weights h∈H_0 supported in I, the leading coefficient map of the x,y equations on each W_C has rows

    (h_i(u_i−u_C))_(i∈I\C),  (h_i(v_i−v_C))_(i∈I\C).

These rows annihilate the constant column vector. If, combining the chosen weights, their span has codimension exactly 1 for every C, the gauged map has a unit left inverse as in F727. Therefore Δ_i=o(ε²) on I. We choose I as the union of the supports of the used weights; then both regular moments and all relevant w terms involve only I.

If both c',d' are used, the c' w moment contradicts quotient width as in F727 (top c'/w target is zero). If instead a single weight h=αc'+βd' with α≠0 is used, the actual w moment in the quotient forces, in the residue,

    α π̄ = β π̄ H̄ pr_G,

with pr_G:W→G the good top projection. For C meeting I choose any j∈C∩I. The image of H̄|W_C is contained in the image of Z_3 restricted to the x-test columns of W_C; this follows by evaluating the gauge definition using the diagonal leading pivot and U_(i_C)^3 there. The latter image is contained in im R_j^3(0), because V_j vanishes there at leading order. Also R_j^g(0)=0: the pivot reproduces all good top rows at leading order, with its own cluster rows zero. Thus π̄ kills that image whenever C meets I. For other C, the same observation bounds the image dimension by b_j for any j∈C. Choose one such inactive j per cluster. Surjectivity of π̄ and α≠0 therefore give

    t ≤ dim S + Σ_(C∩I=empty) b_j ≤ B ≤ 5U.

This also applies if β=0; it uses only the actual support of the single weight, not unproved regularity of moving kernel coefficients.

## 3. Five distinct points

Choose the x-test coordinate so all u_i distinct (the c,d equations on the x,y plane do not change). Fix a point j. Set ρ_i=(v_i−v_j)/(u_i−u_j) for the other four. Restricting h∈H_0 to those four and multiplying by u_i−u_j gives exactly the vectors orthogonal to 1,ρ (the omitted h_j is recovered by the sum-zero equation). Consequently the kernel of the two-moment coefficient map is the set of f with f and fρ both in span(1,ρ). When there are at least three distinct slopes, this consists exactly of constant f because a nonzero degree-2 polynomial cannot vanish at three distinct values. This covers the case where every j sees at least three directions.

If a point sees exactly two directions, there are two cases.

- Four points on one line and one point off it: both c',d' have zero weight on the off-line point. Take I as the four collinear nodes and use both weights. For j on the line the restricted and weighted x rows alone span the sum-zero space on its other three collinear nodes. To see it, h_j is eliminated by Σh_i=0 and the single nontrivial remaining affine equation is Σ_(i≠j)h_i(u_i−u_j)=0. For the point j off the line all four slopes are distinct. The weighted x space on those four is exactly annihilator(1,ρ); including the y space gives unique constant kernel as above. All required arrays are covered.
- Otherwise there are two three-point lines meeting at j, with two other points on each. Each triple supports a unique nonzero affine relation, giving two independent weights in H_0. At least one of these weights h has α≠0 when expressed as αc'+βd'. Take its support I, the three nodes on that line; all three weights are nonzero. For a point on the line the other two active nodes give two nonzero weighted difference vectors of rank 1, with constant kernel. For a point off the line there are three distinct directions to the line nodes, giving rank 2, again with constant kernel. Thus the single-moment criterion applies.

One direction at any point would force all five collinear and is impossible.

## 4. Colliding points

If a pair of twin nodes i,j gives h=e_i−e_j with α≠0, take I={i,j}. The lone cluster meeting I has no pivot coordinates in these two packets on its own W_C, so no gauge condition is needed for it. Everywhere else the two leading difference vectors are equal nonzero prior to multiplying by the opposite signs, giving the single-moment unit test. The statement of §2 on gauge choices can simply omit a cluster with no variables in any active packet; in constructing H set its desired columns to zero and include its identity coordinates in the invertible array (which still reduces to I_G). For such a cluster the top projected residue of H is zero.

If no twin contrast has α≠0, there can be exactly one double cluster and three singletons: a triple yields two independent twin contrasts, as do two double clusters, contradicting all of them lying on the pure d' line. So d' is proportional to the unique twin contrast. Take h=c'+βd' with one twin coordinate zero. After combining duplicates the nonzero weights give the unique affine dependence of the four distinct noncollinear points. At least three are in its support, with each represented by exactly one active node. If the support has three points, they are collinear and the fourth is outside that line; the same rank 1 or 2 test from the preceding section applies. If all four are in support, no triple collinear is possible (otherwise that triple's dependence is the unique one). At each cluster, the other three active points then give rank 2, so the single-moment criterion applies. The selected weight has α=1.

These cases exhaust the repeated-point configurations and complete the proof. In particular removing the genericity of the auxiliary slope matrix is not a claim about the still-excluded pencils with a zero coefficient in their unique null relation.
