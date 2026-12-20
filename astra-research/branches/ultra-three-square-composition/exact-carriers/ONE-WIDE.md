# A sharp mixed-width frontier with exactly one four-wide sector

Let n_h∈{1,2,3,4}, with exactly one width four, and let t be the number of widths at least three, including the width-four sector. Over every characteristic-two field and for integer/all-ring wrappers, the exact optimum in this common-first-leg model is

    L=M+min{r : binom(r,2) ≥ t+2}.

The upper is integral with coefficients 0, ±1. The lower in fact applies whenever there is at least one width greater than or equal to four, irrespective of how many such widths occur. This does not claim optimality for all heterogeneous profiles with several widths four.

## Upper

Use the signed subset sums of the main construction but give the unique width-four sector a triple of parity labels. Give each width-three sector a distinct pair, avoiding the three pairs inside that triple. There are enough pairs exactly at the claimed bound. Give width-two sectors singletons, width-one the empty set. All intersections of distinct nonempty assignments have size at most one. For each h the literal h gate supplies channel zero, and each incident parity label supplies its own channel by subtracting the other incident pure terms. These supports are disjoint **within that sector**, giving the exact bilinear wrapper, even over ordered arbitrary rings.

## Lower: one missing quadratic cannot accommodate a four-wide sector

Let E,H and r be as in the main proof. H's columns p_i are points of K^r spanning it. Let V₂ be the space of homogeneous quadratics in r variables, and ev₂ evaluation at the p_i. The squares of the coordinate variables have independent evaluations (Frobenius powers of H basis vectors). Their span maps to zero through (E^[2])ᵀ. The rank-one characteristic coefficient in every width-at-least-three sector shows the composite has image dimension at least t. Therefore

    dim ker ev₂ ≤ binom(r,2)−t.

It suffices to show that dim ker ev₂≥2 in the presence of a four-wide sector; restrict any wider one to width four. Work over an algebraic closure, which preserves the linear evaluation ranks. Put d_i=(T_i)₁₁, B_i=T_i−d_i I₄, and write B(x) as the linear pencil on K^r whose coefficients represent the H-entry-vectors of B_i, so B(p_i)=B_i. For any two-plane U in the four-dimensional slot matrix space, all 2-minors of U→K^4/U under B(x) vanish at each p_i. This follows because B_i differs from the rank-one T_i by a scalar. These are homogeneous quadratic polynomials. If ker ev₂ is zero, they vanish identically, giving the obstruction of GEOMETRY.md. Otherwise suppose its dimension is one with generator q. For every x on X={q=0}, all those minors vanish. The elementary two-plane lemma of GEOMETRY.md now gives

    B(x) = λ(x) I₄+R(x),     rank R(x)≤1,

with unique λ(x). On any vector subspace contained in X, λ is linear: the difference of the scalar parts in an addition would be a scalar matrix of rank four expressed as a sum of three matrices of rank at most one; homogeneity and λ(0)=0 follow from uniqueness.

If q is reducible it is a product of two linear forms. It cannot be a repeated form because the p_i span. The two hyperplanes span the ambient space, so their two linear λ functions, agreeing on the intersection, extend to one linear form on K^r.

If q is irreducible, then X is normal. Over the algebraic closure in characteristic two, the even polar rank is either at least four, or is two with q nonzero on the polar radical (otherwise q is a binary quadratic and factors). In both cases the singular locus, equal to the intersection of the polar radical with X, has ambient codimension at least three. Thus the irreducible hypersurface is regular in codimension one and Cohen–Macaulay, giving normality by Serre's criterion. If the linear map x→B(x) has rank at most two, every nonzero pulled-back quadratic minor factors as a binary quadratic on its image, so cannot be a multiple of the irreducible q. Hence in that case all such quadrics vanish identically and λ is globally linear as above. Otherwise X∩ker B has codimension at least two in X.

On X minus ker B, λ is regular. Indeed B has top-left entry zero and hence is not scalar there. After a constant similarity choose a nonzero off-diagonal entry B_ij; if B is diagonal non-scalar, one elementary shear already gives such an entry. For any k distinct from i,j, use the rank-one minor on rows i,k and columns j,k in B−λI:

    λ = B_kk − B_ik B_kj / B_ij.

This makes λ regular in a neighborhood of each point, including when a different similarity is used at another point, because the scalar part is unique. The regular function extends across X∩ker B by normality and codimension at least two. Its homogeneous degree is one by scalar homogeneity and density. A degree-one element of the affine homogeneous coordinate ring K[x]/(q) is the restriction of a linear form. All the 2-minors of B−λI vanish on the dense open and hence on all of X, so the extension has the uniquely determined scalar value even at parity columns where B vanishes. This gives linear λ(p_i) at every slot in every case.

At the original slots, uniqueness of the scalar part implies λ(p_i)=−d_i. Therefore d is in H after base extension, contradicting Eᵀd=e_h. This proves the claimed lower. It uses only the known elementary normality of quadrics and no prior-comparison assumptions beyond the already scoped rank-one fixture.
