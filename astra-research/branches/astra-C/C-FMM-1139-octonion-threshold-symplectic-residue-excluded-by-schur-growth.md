# C1139. Schur growth excludes the entire two-step symplectic residue at the octonion double-pole boundary

In a hypothetical length-17 real octonion arc at P=2m and common reduced head rank one, the C1135 **Type I** residue (N³=0, N²=Rz) is impossible. The Type II head-one table, higher head rank, and higher poles are not asserted excluded. Underlying exact statement: the Type I multiplication has no ≤17-term fully-socle-incident decomposition in the C1137 sense. This does not claim an unrestricted exact rank lower for that algebra.

## 1. The common radical code has dimension at least six

Normalize the coefficient-row tapes as in C1137. Let A,B,C denote the three eight-dimensional row images, R,S,T their respective seven-dimensional radical images, and u_A,u_B,u_C the unit rows. Weighted coordinate dot product ⟨,⟩ is diagonal nondegenerate. R,S,T all contain the common constant line K·1, each is perpendicular to both other complete row spaces, and each triple product of radical rows has zero weighted moment. Pairwise complete row intersections have dimension at least six, since the seven-dimensional radical image on the third side annihilates their sum in dimension 17.

Those intersections lie in the two corresponding radical spaces: the unit-like row argument of C1137 §2 applies at 17 for Type I. In detail the shared radical preimage would have dimension ≥5, whose projection in the six-dimensional symplectic quotient by z has dimension ≥4. The comparison with a common unit-like row identifies the two physical preimages modulo z up to a common sign (endpoint pair sign minus); exchanging shared radical rows then forces that entire projected space isotropic. Its dimension exceeds the symplectic maximum three. Consequently pairwise complete intersections equal the pairwise radical intersections, of dimension ≥6.

In fact dim(R∩S∩T)≥6. This is immediate if two of R,S,T coincide. Otherwise each pair intersection has dimension exactly six. If the common intersection had dimension five, then (R∩T)+(S∩T) has dimension seven and equals T, so T⊂R+S, an eight-space. The pairwise sums all equal this eight-space H0. Each radical space annihilates the other pair's sum, so H0 is totally isotropic. Each complete row space lies in H0^⊥ (it annihilates the other two radical spaces), of dimension nine. Therefore complete pair intersections would have dimension at least seven, contrary to their literal six-dimensional radical intersections.

## 2. A Schur stabilizer on any radical pair

Write P=RS for the linear span of coordinatewise products, d=dim P, H=St(P)={h:hP⊂P}, h=dim H, and E=P^⊥. We have T⊂E by the zero triple-radical moment, so d≤10. Both R,S are in P, and H⊂P as 1∈P. By [Mirandola–Zémor, Theorem 3.3](https://arxiv.org/abs/1501.06419), applicable to vector subspaces of K^r under componentwise product, h≥14−d≥4.

Neither R nor S is H-stable. For example HR=R would imply H⊂R, whence dim(H∩S)≥h−1 since dim(R∩S)≥6. For x∈R and y∈H∩S the pairing F_C(x,y)=⟨u_C,xy⟩ would vanish since xy∈R and u_C annihilates R. But F_C on R×S is the pullback of the perfect symplectic pairing on their physical radical quotients; its kernel in S is exactly the constants. This contradicts h−1≥3. The other side is identical. Apply Kneser now to HR and HS (linear products, each of dimension ≥8). Their product is still P: H is an algebra, contains 1 and stabilizes P. Thus

    h ≥ 16−d.

The weighted dot product makes H self-adjoint as coordinate multipliers, so E=P^⊥ is H-stable. Since 1∈T⊂E, also H⊂E. Set e=dim E/T=10−d and K0=H∩R∩S∩T. The common radical intersection is codimension at most one in T, so

    dim K0 ≥ h−e−1 ≥ 5.

Thus K0/constants is at least four-dimensional. For x∈K0 and y∈T, the actual coordinate product xy lies in E.

## 3. No possible Schur dimension

Since h≤d and h≥16−d, we have d∈{8,9,10}.

- **d=10.** Then E=T, and ⟨u_A,xy⟩=0 for x∈K0,y∈T since u_A annihilates T. The perfect symplectic pairing on the physical middle quotients says that the kernel in S is just the constants, contradiction.
- **d=9.** Now E/T is a line. The restrictions of u_A and u_B under the weighted dot product both kill T and are nonzero on E, by the same kernel argument if either were zero. They are proportional by a nonzero scalar κ. For x∈K0 and all y∈T, conclude Ω(f_B x,f_C y)=κ Ω(f_A x,f_C y), where f_A,f_B,f_C are the respective physical maps from radical rows to their middle (mod-z) vectors. The map f_C is onto, so f_B x=κ f_A x on K0. On K0×K0 the functional ⟨u_C,xy⟩ is symmetric by literal commutativity of coordinate multiplication, yet its physical form is κΩ(f_A x,f_A y). Thus f_A(K0) is isotropic of dimension ≥4 in dimension six, contradiction.
- **d=8 with R≠S.** Since R,S⊂P and distinct with intersection dimension six, P=R+S. Then u_C annihilates P, making the rank-six form F_C vanish. If at least two of R,S,T are distinct, choose that pair at the outset (all arguments are permutation-stable; the signs of the perfect skew brackets can be absorbed in κ).
- **All R=S=T, residual d=8.** In this case the three pair forms evaluated with u_A,u_B,u_C on R×R are linearly independent by the anticommuting symplectic-adjoint argument in C1137 §3 (it requires only the equal radical spaces, not the length-16 hypothesis). They all annihilate R as linear functionals on P, since the weighted cross pairings vanish there. So d≥dim R+3=10, contrary to d=8.

This exhausts the degree-two-radical Type I at the actual octonion threshold. The proof uses the incidence of every specialized gate against z in each mode, not a transfer of an unrestricted ordinary-rank impossibility or any classical commutative CW rank number.
