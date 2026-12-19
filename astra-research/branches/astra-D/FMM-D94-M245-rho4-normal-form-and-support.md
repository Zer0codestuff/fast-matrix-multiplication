# Rank31 equality at ρ=4, and support control in the ρ=3 compression branch

Partial structural reductions only, not a proof of rank32.

## Rank31 with ρ=4

Yang v3 forces dim L=6 and rank H=9. Choose F_1 of rank4; S=im F_1 and N_1=ker F_1 (dimension1). The contribution H(a,b,0) has rank exactly 8+dim(F_2(N_1)+F_3(N_1)): its last two components cover S² and its residual first component is those two images. The quotient of H(0,0,c) outside S² in those last components is (−F̄_3 c,F̄_2 c), where bars indicate quotient by S. It has rank≥1 since the two images span L/S (dimension2). Thus H=9 forces F_2(N_1)=F_3(N_1)=0 (hence common N=N_1) and the latter combined quotient map has exactly rank 1.

Identify V=U/N with S via F_1; choose complementary independent a,b in L representing the quotient directions. Then F_2(v)=A v+aλ(v), F_3(v)=B v+bλ(v) for a single nonzero linear functional λ. For c∈ker λ, H(0,0,c) has zero quotient outside S² and must belong to H(a',b',0) since that latter space has codimension one in im H. Reading the last two components fixes a',b' up to signs, giving by the first-component equality
λ(Ac)=λ(Bc)=0, and (AB−BA)c=0.
Thus on K_λ=ker λ (dimension3) A,B preserve and commute.

For n∈N nonzero, the projected lift X_n from D90 has rank3 (four independent original vectors n,σ_i(n) and just one quotient direction removed). The symmetry F_i X_n e_j=F_j X_n e_i, projected to the quotient L/S, forces all X_n coefficient vectors into K_λ, using independence of a,b. If x=X_n e_1 in K_λ, the other two lift vectors are A x and B x. Hence x,A x,B x are a basis. Because A,B commute and x is cyclic, the span of I,A,B in End(K_λ) is a 3-dimensional unital commutative algebra: any polynomial in A,B is determined by its value on x, and every such value has a representative in span(I,A,B). K_λ is its regular module. In particular this is a precise equality structure, not a generic bounded-rank argument.

The polynomial toy model C=span(1,t,t²,t³), E=span(1,t,t²,t³,t⁷) on 11 distinct evaluation points realizes the entire first-column rank profile, with anchor t³ for F_1. The quotient basis exponents are t^4,t^5,t^6,t^8,t^9,t^10; F_1 uses 4,5,6,10; on ker λ the two other endomorphisms are the shift B and B², and H has rank9. It has strong pointwise independence by ordinary polynomial multiplication to degree≤10. It does not satisfy the additional second-column identities of a full 31-product factorization; those must be used.

## Support improvement when ρ=3

D93 supplies a subspace M⊂U with f_0(U)=J contained in the minimal product span C·f_0(M), where C is the first-column diagonal coefficient space. Since f_0(M)⊂J and C contains 1, all three support sets supp f_0(M), supp J, supp(C·f_0(M)) are equal, say S. This **is the support of the whole B_1 family**, not just the compression subset. On S the correct-color C_1·B_1 products span the full output of dimension20. The zero-color C·J product span is in the kernel, supported on S and has dimension5+dim L. Thus |S|≥25+dim L. In the two D93 cases L has dimension 5 or6, giving S of size at least 30 or31, respectively. In particular the support-complement term loss in D92's style of output quotient is at most one.

This support bound is useful without a code classification. The more restricted promising question is how the correct-color output identities interact with these large-support (3→1)/(4→2) critical growth pairs; there is no completed lower bound for these branches.
