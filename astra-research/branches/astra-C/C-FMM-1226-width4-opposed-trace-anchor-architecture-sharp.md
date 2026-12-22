# C1226. The literal linked-anchor architecture stops at eleven

For the disjoint opposed width-four trace mask of C1214, consider starting with **any** exact six-product decompositions of the two width-two halves, independently. A linked-anchor merge consumes disjoint products in the form
\[
  \sum_{i=1}^{k} a_i b v_i\quad\text{in the B-trace half},\qquad
  \sum_{i=1}^{k} a_i u_i c\quad\text{in the C-trace half},
\]
with a single common B ray in the first half, a single common C ray in the second half, and matched short A rays. It replaces 2k products by k+1 through the C1214 first-order shared-center formula. There is no way to save two products from the initial twelve using disjoint linked-anchor merges, even over an algebraically closed field and even if arbitrary short and long linears are allowed in each local six-product tape. C1214 attains one saving. This is an architecture lower, **not** a geometric border-rank lower for the operator.

## 1. No local ray has multiplicity three

The B-only half is X acting on traceless B matrices by X↦XB. For any projective ray b in its three-dimensional B dual, the plane ker b in the three-dimensional traceless input space contains an invertible matrix over the algebraic closure. Indeed, the projective singular locus of a traceless 2×2 matrix is the nonsingular conic \(\alpha^2+\beta\gamma=0\) in P², in every characteristic. In characteristic two its Jacobian vanishes only at [1:0:0], not on the conic. No projective line lies on it. Evaluating a six-product formula on an invertible element of ker b kills every product of B ray b but leaves a rank-four linear map on X. At most two products can be killed. The same holds for the transposed C-only half. In particular linked groups have k≤2.

## 2. Two duplicated B rays force their short spans into one ruling

Let b_1,b_2 be two distinct repeated B rays, each attached to two products. Choose nonzero Z in ker b_1 ∩ ker b_2. Evaluation at Z leaves at most the two other products, so X↦XZ has rank at most two and is not zero. Thus Z has rank exactly one. Both remaining products survive with independent short forms and independent C vectors.

Now choose B_0 invertible in ker b_2. Evaluation leaves exactly four available products: the two attached to b_1 and the two outside the repeated rays. Since the slice has rank four, their short forms and C vectors are separately bases and all coefficients are nonzero. Write P_1 for the span of the two b_1 short forms. Under the inverse slice map \(M(B_0)^{-1}\), the two C vectors of the surviving products from Z generate precisely the common kernel of the two b_1 short forms: this is immediate in those two four-element bases. Equivalently,
\[
  P_1^\perp = \operatorname{im}\big(M(B_0)^{-1}M(Z)\big)
            = \{XZ B_0^{-1}:X\in \operatorname{Mat}_2\}.
\]
This is the two-dimensional space of matrices whose rows lie in the same fixed one-dimensional row space \(L\). Choose a nonzero column \(u\) annihilating \(L\). Then \(P_1\) is exactly \(\{\rho^T Xu:\rho\in K^2\}\), the input/right-fixed ruling of rank-one short forms. Interchange b_1,b_2 to get the same ruling statement for the other repeated ray. The argument also permits a third repeated ray among the two outside products, so covers the (2,2,2) case.

By transposition, if two C rays repeat in the opposite half, the corresponding pair spans belong to the *other* ruling, with output/left factor fixed. On the common true short matrix space, planes of opposite rulings intersect in exactly a line; they cannot be equal. Two linked merges each require one duplicated ray in each half, and matching both short factors would force equality of their two-dimensional spans (independence also follows from the rank-four ker slice). This contradiction establishes the scoped architecture lower.

The proof uses extension to the algebraic closure only to choose invertible ker slices in small finite fields; impossibility over a closure implies impossibility over the original field. It does not prohibit diagrams starting with polar six-term leaves, regrouping a single long-ray product into multiple gates and merging more globally, or genuinely coupled rank-10 degenerations. It explains why simply replacing the C1214 six-leaf by another exact six-leaf cannot deliver a second saving. No publication.
