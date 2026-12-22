# F693. Coherent exterior equations strengthen the scalar balanced test

Local generalization of F687, not a resolution of even-width <2,2,t>. Work over an algebraically closed field, any characteristic, with square n×n slices and an invertible reference contraction. Let m=2s≤n and W be any slice-parameter subspace of dimension at least 3. If geometric border rank≤n+s, the entire compound matrix (all size-m minors) of the normalized commutator on the Grassmannian Gr(2,W) admits a coherent factorization
  wedge^m C = p⊗q,
where both p and q have entries which are global sections of the Plücker line bundle O(s). Pointwise p,q are Plücker vectors for m-planes, or zero. On the 3-dimensional W used below this says both have coordinates homogeneous degree s in a,b,c. In particular it is not sufficient that each minor admits some independent factorization.

Proof for exact decompositions on the dense open of F687: from C=U_y V_x−U_x V_y, take p=top exterior product of the columns [U_y,-U_x] and q=top exterior product of the rows [V_x;V_y]. Change of basis on the two-plane multiplies each by det^s, so these polynomial equivariants descend as sections of O(s) (ordinary Plücker chart sections with the indicated transitions). The sections p and q individually satisfy the pointwise Plücker equations (as polynomial identities). The nonzero resulting projective p⊗q locus is closed: take the closed product of the two Plücker-valued section loci in their respective projective spaces, and use the morphism induced by multiplication of sections followed by exterior outer product. It is defined everywhere on that product: over the integral Grassmannian a nonzero p and nonzero q are simultaneously nonzero on an open set. Projective image is closed; include zero for affine cone. Pull back by the regular coefficient map on the invertible reference chart for the border conclusion.

## Example isolating the difference with scalar factorability

Let m=2s, s≥1, n=2m+1. Decompose the matrix space into V⊕U, dim V=m, dim U=m+1. Choose four slices I, X, Y, Z with X=diag(I_V,0_U), Y strictly upper block with V×U block P=[I_m | 0], and Z similarly with Q=[0 | I_m]. Then [X,Y]=Y, [X,Z]=Z, [Y,Z]=0. The normalized commutator for W=(X,Y,Z) therefore has upper block aP+bQ (up to renaming the bivector coordinates), and all other blocks zero.

Every pointwise commutator has rank≤m; for (a,b) not both zero its rank equals m. All nonzero size-m minors use exactly the V rows and m of the U columns. Their unsigned polynomials, as the omitted column varies, are
  a^m, a^(m-1)b, ..., ab^(m-1), b^m.
These monomials follow by the unique matching on the remaining bidiagonal interval. Each monomial does factor as a product of two homogeneous degree-s forms (in every characteristic). But a coherent product p⊗q needs its single nonzero row factor p_V (degree s) to divide all these minors. Their gcd in k[a,b,c] is 1. Thus border rank≥n+s+1=5s+2, in every characteristic. The same row gcd test works for any nonzero compound matrix with a constant row support and incompatible common gcd. This example does not claim matching upper or exclusion by all pre-existing flattenings.

In general when m=2s=n (including the original full 2×2×t specialization), the compound has a single coordinate and the coherent factorization does not go beyond F687. A new even-width bound needs more information.
