# Second-column obstruction: the dimension-two common kernel would require rank at least 34

This is a new conditional lower bound for scalar ⟨2,4,5⟩ in Yang's strong normalization. It eliminates the entire dim N=2 branch at hypothetical rank31 (also 32 and 33), but not the remaining small-common-kernel cases.

## Setup

Let R be the number of products, W:F^R→F^20 their output map, and C_0(a),C_1(a), B_0(v),B_1(v) the two physical inner-coordinate code families, with a∈F^4 and v∈F^5 labeling the same outer row/column coordinates for both colors. The componentwise product identities are

W(C_0(a)B_1(v))=W(C_1(a)B_0(v))=0,
W(C_0(a)B_0(v))=W(C_1(a)B_1(v))=a⊗v.

Work over an algebraic closure, after Yang's diagonal and strong normalization. By D91, if dim N=2 then on S=supp B_1 the first-color A code and second-color B code have the univariate normal form x·degree≤3 and ux·degree≤4 respectively, with pointwise x,u nonzero on S and at least eight distinct t-values; B_1 is zero off S. Rescale the whole pair of A families on S by x^{-1} and whole pair of B families by (ux)^{-1}, and compensate by rescaling W columns on S by ux². Thus we can assume

C_0(a_i)|_S=t^i, B_1(v_j)|_S=t^j, 0≤i≤3, 0≤j≤4

for genuine bases (a_i) and (v_j) of the physical outer coordinates; use these same bases in both diagonal identities.

## Dimension argument

The map W_S:F^S→F^20 is surjective, because the correct-color products C_1(a_i)B_1(v_j) have support in S and images the 20 basis tensors. Its kernel contains the eight independent evaluated polynomials 1,t,…,t^7, given by C_0(a_i)B_1(v_j), so s=|S|≥28.

Let Z=W(F^{S^c}), e=dim Z≤R−s, and define K=ker( F^S —W_S→ F^20 → F^20/Z ). Then
dim K=s−20+e ≤ R−20.
Write D=diag(t) on F^S. Both K and D K contain the seven independent vectors t,…,t^7, since K contains every vector 1,t,…,t^7. Consequently
dim(K+D K)≤2(s−20+e)−7
and its annihilator has dimension at least
s−2(s−20+e)+7=47−s−2e ≥ 47−2R+s ≥ 75−2R.

For clarity, every functional λ in this annihilator vanishes on K, so it arises uniquely from an output form h on F^20/Z and hence from a form on F^20 that vanishes on Z. Write b_j=B_0(v_j)|_S and g_i=C_1(a_i)|_S. Because contributions of S^c disappear in the quotient, the two vectors t^i b_j and t^j g_i have the same image there for every i,j, namely a_i⊗v_j mod Z. Their difference lies in K. For 0≤i≤2,0≤j≤3, multiply that difference by D; λ annihilates DK, giving

h(a_(i+1)⊗v_j)=λ(t^(i+1)b_j)=λ(t^(j+1)g_i)=h(a_i⊗v_(j+1)).

Thus the 4×5 table of h values is Hankel (entries depend only on i+j), a space of dimension 8. The correspondence λ↦h is injective, so 75−2R≤8 and R≥34 by integrality. This contradicts R=31,32,33 whenever dim N=2. The argument genuinely uses the second-color output identities; this is not just the first-column Yang/Koszul dimensional comparison.

## Scope

Yang's normalized dim N cannot exceed 2 by Lemma 8 (otherwise C E_0⊂E of dimension5 has required dimension ≥dim N+3). D92 therefore leaves only dim N=0,1. For ρ=4, rank31 equality in Yang's bound forces dim N=1 and a commuting, cyclic three-dimensional quotient algebra (provisional next note); the low-common-kernel cases are not claimed solved.
