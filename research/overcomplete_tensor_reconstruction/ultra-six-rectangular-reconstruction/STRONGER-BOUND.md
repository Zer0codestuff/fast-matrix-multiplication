# An explicit border-rank bound beyond the single Koszul flattening

The rational certificate [stronger-bound.json](stronger-bound.json) gives a \(3\times14\times12\) tensor with full three-slice Koszul flattening rank **34**, but **border rank at least 18**. The flattening alone only gives 17. There is an explicit 19-term decomposition, so its border and exact ranks are confined to 18 or 19. It is also missed by every single-mode Koszul exterior flattening, even after projecting one or more modes. In wedge degree p along a d-dimensional mode with remaining dimensions b,c, the source and target dimensions divided by the rank-one cap are d·b/(d−p) and d·c/(p+1). Their minimum is at most b+c (compare to their weighted average). On the two large modes, b+c is at most 17. On the three-dimensional mode the only nontrivial wedge degree is one, with verified rank 34. Projecting that mode below dimension three gives only ordinary flattenings. Other generalizations of Koszul or Young flattenings are not covered. This example does not give a new lower bound on an unrestricted ordinary matrix multiplication tensor.

## From the same conic witness

Use the [two-bridge model](README.md) with three five-label groups, two bridges, and hence \(r=17,m=14\). Write \(I=\bigoplus_i a_i^\perp\otimes b_i\), and let \(P_0=\operatorname{span}_i(a_i\otimes b_i)\). The witnessed incidence contains the 17 planted projective pairs and they are all simple. The replay chooses rational points on the three nonsingular conics

    y z − x² = 0,
    y z − (x−z)² − 2 z² = 0,
    x z − y² − 3 z² = 0.

The first two meet only at \([0:1:0]\) and \([3/2:9/4:1]\); neither point lies on the third. Transversality between the conics is not required for the two-bridge argument. The selected label groups and bridge points avoid all other conics. The program checks the five-point conic uniqueness and the pairwise bridge determinants exactly.

There is a larger vector space \(P\) of slices \(X\in A\otimes B\) such that \(\lambda\wedge X\in I\) for every \(\lambda\in A\). Construct a rank-two \(X\in P\setminus P_0\) as follows. In volume coordinates let \(H_p=\rho_p Q_p\) be the symmetric matrix of the \(p\)-th conic, scaled by a nonzero vector \(\rho\) in the kernel of the two bridge evaluations. The kernel is one-dimensional and every coordinate of \(\rho\) is nonzero, by the pairwise bridge determinants. For each label in group \(p\), solve

    a_i × x_i = −H_p a_i.

For a bridge use the corresponding weighted sum of the \(H_p\)'s. Every right hand side is perpendicular to \(a_i\), so the equation has a solution. Fix a single functional \(g\) with \(g(a_i)\ne0\) for every label, and impose \(g(x_i)=0\), making the solutions unique. Then \(X=\sum_i x_i\otimes b_i\) has matrix rank at most two because every \(x_i\) lies in the same plane. For each \(\lambda\), the maps \(H_p\lambda\) are the hidden corrections that place the wedge lift in the product of the annihilator planes. Thus \(X\in P\).

It is not in \(P_0\): if \(X=\sum_i s_i a_i\otimes b_i\), then within each five-label group \(x_i-s_i a_i=h_p\) is one constant vector, by the explicit \(B\)-kernel relations. The cross-product equation would force the skew matrix of \(h_p\) to agree with \(H_p\) on five spanning points. A nonzero symmetric matrix cannot equal a skew matrix in characteristic zero. In fact \(X\) has rank exactly two: a rank-one \(X\in P\) would give a projective pair in the same incidence and therefore belong to \(P_0\).

Choose the other factors \(c_i\) by the triple blocks in the main proof. The original flattening has rank \(2r\). Add the new slice \(X\) to one tensor coordinate. The new image stays in \(I\) since all wedges of \(X\) lie there, and the exact replay certifies the flattening rank stays 34 at coefficient one. Every rank-17 decomposition would have to use the original incidence pairs and therefore have all its slices in \(P_0\), a contradiction. Adding the rank-two \(X\) gives the rank upper bound 19.

## Why this also excludes border rank 17

Suppose the new tensor is a complex limit of tensors of rank at most 17. Near the limit their flattenings have rank exactly 34: a nonzero 34-minor stays nonzero and the assumed rank gives the upper bound. Their image subspaces approach \(I\). Each length-17 decomposition yields 17 distinct pairs in the incidence for its image, since its 17 annihilator planes must be independent.

Every limit of those pairs is in the observed incidence, by compactness of the product of complex projective spaces. Near any of its 17 simple points there is at most one pair for each nearby image. Indeed choose affine factor charts and as many incidence equations as there are local variables, with a nonsingular Jacobian at that point. The implicit function theorem gives at most one simultaneous solution of those equations nearby; the other incidence equations cannot introduce more. Therefore the 17 pairs converge bijectively to the 17 original pairs, up to permutations. Their \(a_i\otimes b_i\) are independent at the limit. Use a fixed nonzero minor of their frame to solve continuously for the last factors; these cannot diverge after normalizing the projective representatives in the affine charts. The limit would again have its slices in \(P_0\), which is false. This proves border rank at least 18 without a numerical approximation.

    python3 -B stronger_bound.py

The replay uses only rational arithmetic. It checks the explicit conic and bridge assumptions, the nonoriginal rank-two slice, the shared image and its rank, and writes all data needed to reconstruct the perturbed tensor. This example shows how the incidence test can strengthen a familiar rank certificate even when no smaller decomposition is sought.
