# A1637 — Both four-slot patterns with all three external circuits of size three are impossible

Scope: A1463 rank-14 completion U, ordinary exact rank in characteristic zero (we may extend to the algebraic closure). Uses A1636's four remaining support profiles, C exact rank14, and C/L_h exact rank13. The two five-slot patterns remain.

## Inner rank accounting at a two-slot intersection

Suppose I_A∩I_B is two slots. Their lifted C factors have a nontrivial weighted sum s_C+δ_A L_C, because this is the complete s_A s_B contraction. The coefficients on the two slots are nonzero. Those lifted C factors are linearly independent: if proportional then both lie on that sum's line, hence either both inner factors vanish (δ_A=0, against minimality) or both lie on L_C (against rank(C/L_C)=13). The two therefore span the entire lifted C space on I_A, whose rank is 2 by A1564 or the A1635 rank-one case. It follows that:
- If δ_A=0, inner C rank on I_A is 1, the common two inner C factors are proportional, and the total inner C span on I_A∪I_B has dimension at most 2.
- If δ_A≠0, inner C rank on I_A is 2 and the common pair is independent in inner C (proportional inner factors would both lie on L_C). The inner C span of I_A∪I_B is precisely that of I_B, of dimension at most 3. It is at most 2 if inner A on I_B has rank 2: the I_B contraction with only inner A,C legs is L_C a_A of rank 1, so the two inner ranks sum to at most 4 by Sylvester.

Rotate. Put ε_A=1 iff δ_B≠0, ε_B=1 iff δ_C≠0 and ε_C=1 iff δ_A≠0. When all three pairwise intersections have size two, the inner A span on I_B∪I_C can exceed 2 only if (ε_A,ε_B)=(1,0); the analogous cyclic assertions hold for B,C. At most one such transition exists in a cyclic binary vector of length three. All near spans have dimension at most 3.

## Four-slot triangle (one triple slot, three pair slots)

Every pair of circuits covers the whole four-slot packet, so its original inner factors occupy dimensions at most (2,2,3) up to permutation, with no restriction on the δ. Any 2×2×3 tensor over the algebraic closure has ordinary rank at most 3. To verify this without a genericity assumption, contain its space of paired 2×2 slices in a projective plane in P³. That plane is spanned by points from its intersection with the smooth determinant quadric: a nontangent section is a nondegenerate conic, and a tangent section is two distinct lines (rank of the restricted nondegenerate quadratic form on a hyperplane is at least 2). Thus any such slice space is contained in the span of three rank-one matrices. Compressing the four inner terms to three contradicts exact rank(C)=14.

## Four-slot equal pair (two triple slots j,k; one AB-only t; one C-only p)

Take I_A=I_B={j,k,t}, I_C={j,k,p}; all indices here are labels, not positions. M_B has rank one: the same lifted C set has rank 2 as the trailing set of I_A and as the leading set of I_B, whereas a rank-two M_B would give leading rank 3. Thus a_A=δ_Bδ_A L_A with δ_Bδ_A≠0 (A1564). If δ_C≠0 too, the previous counting gives (2,2,3) for the packet: only C's pair-union omits a slot, so C can add one dimension; the other two cover the packet. Excluded.

If δ_C=0, the inner Y_j,Y_k,Y_p are on one common ray b: the I_C trailing lifted B-space contains s_B from the j,k mixed contraction. Write Y_j=λ_j b, Y_k=λ_k b, Y_p=λ_p b, with all λ nonzero. If Y_t also lies on b, the whole packet is one matrix slice of rank≤3 (inner A and C each have dimension≤3). Otherwise the packet is the pair of slices
`M = Σ_(i=j,k,p) λ_i X_i Z_i^T,quad N=X_t Z_t^T`
against independent b,Y_t. The inner spans in both A and C have dimension at most 3: inner C on I_A=I_B has rank two because δ_A≠0; inner A on I_B likewise has rank two because its mixed contraction δ_B≠0. If rank(M)≤2, the packet has rank≤3. Otherwise X_j,X_k,X_p and Z_j,Z_k,Z_p are bases; M is diagonal with entries λ_j,λ_k,λ_p in them. Also
`X_t=x_j X_j+x_k X_k,quad Z_t=z_j Z_j+z_k Z_k.`

The s_A exterior slice with B,C kept inner gives
`b⊗(α_j λ_j Z_j+α_k λ_k Z_k)+α_t Y_t⊗Z_t=L_B⊗a_C.`
Because b and Y_t are independent and α_t,Z_t nonzero, Z_t is proportional to the first nonzero row vector in parentheses. Thus z_i=θ α_i λ_i for i=j,k with θ≠0. Next, the *lifted* A factors on I_B have rank two (trailing rank always two); the j,k factors form a basis, since their inner factors are independent. Therefore their lifted representation of X_t+α_t s_A also gives α_t=α_j x_j+α_k x_k. Consequently the trace of the rank-one normalized slice is
`tr(N M⁻¹)= z_j x_j/λ_j+z_k x_k/λ_k = θ α_t ≠0.`
Any rank-one matrix with nonzero trace is diagonalizable with eigenvalues (trace,0,0). Conjugate it to diagonal in the chart where M is identity. The two-slice tensor consequently has rank≤3, even over the base field. This again reduces the four inner products to three, a contradiction.

## Outcome

If three exterior circuits all have size three, their union must have size five and have one of only two profiles: a common slot plus two different pair-shared slots and two private slots; or two common slots plus one private slot from each circuit. Neither a 4-slot nor 6-slot nor identical packet survives. No rank-152 algorithm or proof of impossibility at rank 152 is claimed. Next: test the polarized five-slot core when the mixed contraction pair intersections are two common slots, and use the single pair intersection in the other shape.
