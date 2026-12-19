# New rank-31 equality compression for the remaining ρ=3 cases

Work in Yang v3 strong normalization for scalar ⟨2,4,5⟩ at hypothetical rank31. Let F_i:U→L be the three quotient maps, ρ=max rank F_γ, N their common kernel, and H the skew augmentation. D92 rules out dim N=2, so if ρ=3, necessarily dim N≤1.

Choose F_1 of rank3. Write U=S_0⊕N_1 with dim N_1=2, and L=S⊕Z with dim S=3, identifying S_0 with S via F_1. In blocks,
F_1=[I 0;0 0],   F_i=[A_i B_i; C_i 0] (i=2,3).
Indeed, expand all maximal minors of F_1+t F for F in span(F_2,F_3); the infinitesimal lower-right block vanishes. For generic t the Schur complement gives C(I+tA)^{-1}B=0, so C A^j B=0 for every j≥0 and every linear combination F with blocks A,B,C. Put b_0=dim(im B_2+im B_3), c_0=rank [C_2;C_3], and l_0=dim Z=dim(im C_2+im C_3).

**Rank-31 compression proposition.** Under these conditions b_0=1 and either (l_0,c_0)=(2,1) or (3,2). Furthermore there is a domain M and output L₀, with (dim M,dim L₀) either (3,1) or (4,2), such that all F_i(M)⊂L₀ and the original diagonal product code satisfies
dim(C_code·f_0(M))=dim M+3,
with J=f_0(U) contained in that product span. This locates an exact minimal Schur-product-growth pair (4,3) or (4,4).

**Proof.** The part H(a,b,0) projects onto S×S in its last two component rows and has a first-row kernel image of dimension b_0. The contribution H(0,0,w) projects outside S×S to the stacked quotient map (−C_3 w,C_2 w), hence rank H≥6+b_0+c_0. Since rank31 gives H−dim L≤3, b_0+c_0≤l_0. The inequality c_0≥ceil(l_0/2), the bound l_0≤3, and b_0≥1 (otherwise common kernel N would contain N_1 and have dimension at least 2, excluded by D92) force the above two cases.

Let b be the unique one-dimensional nonzero image span for the B_i. For generic F∈span(F_2,F_3) the B block is nonzero and has image b, so C A^j kills b; thus C_2,C_3 both annihilate b.

- For (l_0,c_0)=(3,2), a generic C block has rank2. Indeed, otherwise two independent rank-one C blocks in an all-rank≤1 pencil share image or kernel, contradicting respectively l_0=3 or c_0=2. Thus for generic F, ker C=b and A b⊂b, hence both A_i preserve b. Take M=N_1⊕b (with b lifted to S_0) and L₀=b in the target.
- For (l_0,c_0)=(2,1), the common kernel K_0=ker C_2∩ker C_3 has dimension2. If both A_i preserve b, take the preceding M,L₀. Otherwise a generic A sends b outside b and span(b, A b)=K_0. The identity C A^j b=0 then forces A(K_0)⊂K_0, so both fixed A_i preserve K_0. Take M=N_1⊕K_0 and L₀=K_0 in the target.

In either case, f_0(M)+Σ f_i(M) lies in the preimage J+L₀ and has dimension at most 5+dim L₀=dim M+3. By Yang Lemma 8 it has dimension at least dim M+3. Equality forces inclusion of all J in this span. This proves the proposition.

## Remaining work

This reduction is not the final rank32 proof. A classification of minimal componentwise product pairs (4,3)/(4,4), with the exact no-zero-divisor hypothesis of Yang’s normalization and without assuming independently MDS codes, could turn the compression into a new Hankel obstruction. The cyclic shift lemma for a two-dimensional factor (D91) does not by itself establish the analogous statement for these larger factor dimensions.
