# A characteristic-zero geometric proof of rank 32 for ⟨4,2,5⟩: private audit dossier

**Status:** independent candidate derivation, not a first proof or rank record. Justus Jeserigk's public code already provides the stronger lower bound over every field and exact rank 32 when 2 is invertible. This dossier collects our different derivation for mathematical audit only. Nothing here was published or sent externally. The rational upper bound has been independently verified coefficient by coefficient.

## 1. Statement, notation, and primary inputs

For four-by-two times two-by-five scalar matrix multiplication over a characteristic-zero field F, each term of an exact bilinear algorithm is one product of an A-linear form and a B-linear form times an output vector. Its tensor rank is the minimum term count. Supposing a rational rank-31 algorithm exists, extend scalars to an algebraic closure, where the same 31 products still give the tensor. We rule it out over the closure, not by using a particular arithmetic model or finite-field specialization. Transposing/permuting the tensor legs identifies the same rank for ⟨2,4,5⟩.

Fix a physical inner basis. A₀,A₁ denote the two 4D A input families, B₀,B₁ the two 5D B input families, now viewed as linear maps into the rank-coordinate space F^31; W goes from that coordinate space onto the 20D output. For physical a∈F⁴, b∈F⁵ and coordinatewise product, the exact tensor identity is
W(A₀(a)B₁(b))=W(A₁(a)B₀(b))=0,
W(A₀(a)B₀(b))=W(A₁(a)B₁(b))=a⊗b.
Let K=ker W, dim K=11. Normalize a first-color A anchor to 1 by scaling its coordinates and compensating W. Let C=A₀(F⁴) (dimension4 and contains 1), U=F⁵, E=B₁(U) (dimension5, taken as J in Yang), and choose c_i (i=1,2,3) completing 1 to a basis of C. Write f₀(b)=B₁(b), f_i(b)=c_i B₁(b), F_i=f_i mod E, L=Σ im F_i, ℓ=dim L, ρ=max rank F_γ, N=∩ ker F_i. In Yang's original unscaled coordinates f_i is the product of a diagonal A_i with B₁, so simultaneous per-coordinate scaling turns it into this notation without changing dimensions. H is the 3-row skew augmentation of (F_1,F_2,F_3) on the three independent skew entries from U. Its signs may be fixed, for example, as H(a,b,c)=(F₂a+F₃b,−F₁a+F₃c,−F₁b−F₂c).

The only matrix-multiplication lower-bound inputs imported in the independent derivation are from [Yang, arXiv:2609.14393v3](https://arxiv.org/html/2609.14393v3).
- §3, Lemma 6 and Corollary 7: strong normalization at generic first physical A color and anchor. In the present notation for nonzero c∈C, b∈U, the vector cB₁(b) is nonzero. The source establishes genericity simultaneously for all b by checking finitely many possible supports using polynomial minors.
- Lemma 8: dim(C B₁(V))≥dim V+3 for nonzero physical subspaces V of U. Lemma 9 (or the same eigenvector proof) forbids a nontrivial diagonal c in a nonconstant direction from preserving any nonzero subspace of E.
- §4, Lemma 10 and Eq. (2): rank H−ℓ≤3 at r=31, since (n−1)(r−(n+2)m)=3 for (n,m)=(4,5). Lemma 13 gives rank H≥(3ρ+ℓ)/2. Lemma 14 gives ρ≥3. And ℓ≤dim(K/E)=6. Hence ρ∈{3,4}; ρ=4 forces ℓ=6 and rank H=9. Lemma 8 applied to N gives dim N≤2 because C B₁(N)⊂E.
- Theorem 2 gives the prior lower bounds 31 for ⟨4,2,5⟩ and 25 for ⟨4,2,4⟩. The former makes any hypothetical 31-product decomposition minimal (no zero or mergeable terms), and the latter is used for one physical restriction in §5. No dependence on Jeserigk's newer 26 bound for ⟨4,2,4⟩ is necessary.

For fixed U, all coordinate families and quotient witnesses used below are finite-dimensional. For the varying physical inner line t in §§5–6, take B₁ inputs along t and choose the A₀ covector p(t) annihilating t; choose dual complements to maintain the four exact identities. Both selected original factors are then homogeneous linear pencils in t. Keep a fixed generic outer anchor a_*. Intersect the open sets for its nonzero diagonal, strong normalization, Gaussian-elimination pivots and any stated generic rank or support. All are complements of finitely many exceptional t in P¹, excluding only conditions not identically zero. Over the infinite algebraic closure this allows a common line. The proof never requires a property of all nongeneric t, or a rational global choice of compression M.

## 2. Proof map

1. **Any two-dimensional common kernel** is impossible by one-step growth forcing a common univariate model, then exact correct-color Hankel relations on a physical 4×5 output (Appendix A).
2. **ρ=3, one common kernel dimension** is impossible by equality compression, a symmetric skew/Koszul count and a quadratic net, then a rational normal cubic classification and the analogous 4×4 Hankel rows (Appendices B–D).
3. **Generic ρ=4** has a cyclic commuting three-space. Fixed-line geometry and correct-color constraints give support s≤26, with s=25/26 requiring exactly eight varying types. A rank-one outside B pencil forces s≥25. The rank-one A pencils inside the eight types cannot supply six alternating output directions (Appendices E–H).
4. **Generic ρ=3, N=0** has a critical 4×3 or 4×4 physical componentwise product. A positive-dimensional paired Segre component forces an impossible univariate model. The residual finite 4×4 case has incompatible cardinality requirements: ≥18 by the original inner trace, ≤17 by the finite Segre section spanning argument (Appendices I–J).
5. The known upper bound 32 finishes equality over characteristic zero. It is not a new algorithm.

## 3. Exact upper bound and public priority

Primary AlphaEvolve notebook at [Google DeepMind commit c4269490](https://github.com/google-deepmind/alphaevolve/blob/c42694909d50f92cb01c2d50916f022b1c7e74d1/matmul_tensor_decompositions/verification_rank.ipynb), read as static numeric data, and the [Lille tensor archive](https://fmm.univ-lille.fr/2x4x5.html) independently decode to the exact same 32 ordered nonzero terms. Script `audit_D107_public_M425_upper32.py` parses both without executing downloaded code. It scales each coefficient by two, contracts integers, and compares with the 40 unit target entries multiplied by eight. It checks all 1,600 coefficients separately in the source orientation and the 4×2×5 transposed permutation, four checks total with zero failures. Factor palette {0,±1/2,±1,±2}; the upper identity holds over any field in which 2 is invertible. `audit_D107_public_M425_upper32_result.json` records precise file digests and complete counts.

The public historical Yang-v3 baseline 31≤R≤32 is no longer the strongest *publicly inspectable* evidence. The [Jeserigk project README](https://github.com/Justus42/matmul-rank-n2m) explicitly lists equality 32 with 2 invertible and lower 32 over every field. The [primary status ledger](https://raw.githubusercontent.com/Justus42/matmul-rank-n2m/main/STATUS.md) reports Dec 17 stage17 checked status while still not submitted for that package. At pinned public [stage17 commit 8b2ee028](https://github.com/Justus42/matmul-rank-n2m/tree/8b2ee0288343be4470f21c7d3177c7a513337194), `lean/MatMulRank/SolutionPlusOne.lean` proves equality via `YangBounds.C425.n425_rank_ge_final`; the latter in `lean/YangBounds/C425End.lean` combines the end theorem of A425 with C425Satz. This dossier inspected the sources, not an independent rerun of their complete Lean build. The project's 4×4 bound 26, unlike the 4×5 bundle at this point, is also registered in Palomar.

The public finite-format proof uses a three-plane multiplier/linking argument for the zero-common-multiplier branch, and generic rebasing plus a Koszul rank≥10 argument for the last common-multiplier profile. Our varying physical inner-line argument and complementary finite Segre-section/trace comparison are different techniques, but they prove a weaker scope (characteristic zero), so this is not a priority claim. No implication about the asymptotic matrix-multiplication exponent follows.

## 4. Audit obligations

- Verify Appendix B block dimensions, including common 1D image and separate use of `rank H−ℓ≤3`.
- Check Appendix C the symmetric lift's basis identification, exact Koszul rank and ternary net argument; check Appendix D all reducible/nonreduced cases and the projective no-cover use.
- Check Appendix F genus-one argument with scheme support rather than a smoothness shortcut, and Appendix G that local quotients are individually reached by both correct-color representations.
- Check Appendix H rank-one pencil classification holds on a Zariski open and only row/column direction properties are transported; rank-one physical correction has exactly four possible products.
- Check Appendix I positive-dimensional paired locus minimal dimension and scalar normalization after finite restriction. Appendix J gives both the proper P⁹ existence and the scheme-theoretic degree-one restriction argument, which must not be replaced by an unsupported distinct-points Bézout estimate.


## Appendix A1. Common kernel dimension two: progression

Original local audit checkpoint: `FMM-D91-M245-critical-pair-normal-form.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This strengthens D90's L≤4 to **L=3 with an explicit univariate normal form**. It still does not settle rank31 versus32 for scalar ⟨2,4,5⟩.

Use Yang v3, [§3–§4](https://arxiv.org/html/2609.14393v3), notation over an algebraic closure, and write E=f_0(U)=J (dimension 5), C=span(1,P_1,P_2,P_3) as a four-dimensional code of diagonal coordinate vectors, N=⋂ ker(F_i)⊂U, and E_0=f_0(N). Products below mean componentwise coordinate products. If dim N=2, all C E_0 products lie in E, and Yang Lemma 8 says dim(C E_0)≥dim N+3=5. Thus C E_0=E, and the supports of E and E_0 coincide, say S.

Choose u∈E_0 nonzero on every coordinate of S (possible over an infinite field), and v completing its basis. Set t=v/u coordinatewise on S. Denote C restricted to S by C_S, still dimension4 by strong normalization applied to u. If a nonzero c∈C_S were a t-diagonal eigenvector, then c·(v−λu)=0 for two nonzero factors, violating strong normalization. After dividing E by u, we now know
E/u = C_S + t C_S, of dimension 5,
and the diagonal t operator has no eigenvector in C_S.

**Elementary cyclic-space lemma.** Let V be d-dimensional and suppose dim(V+T V)=d+1 and no nonzero T-eigenvector lies in V over an algebraically closed field. Define V_0=V and V_i=V_{i−1}∩T^{-1}(V_{i−1}). Then dim V_1=d−1. For i≥2, T(V_{i−1})⊂V_{i−2}; passage to V_{i−2}/V_{i−1} costs at most one dimension by induction. Equality of V_i and a nonzero V_{i−1} would give a T-invariant subspace and an eigenvector. Thus dim V_i=d−i until zero. A nonzero x∈V_{d−1} has x,Tx,…,T^(d−1)x in V and independent: any first dependence would make the span of earlier powers T-invariant. Consequently V is exactly the degree<d cyclic progression generated by x.

Apply the lemma with V=C_S and T=diag(t), so C_S=x·polynomials of degree≤3 evaluated at the coordinate t-values. The vector 1∈C_S makes x coordinatewise nonzero on S. Then E=u x·polynomials of degree≤4, and C E=u x²·polynomials of degree≤7, so dim CE≤8. Strong normalization (or Yang Lemma 8 with U) supplies dim CE≥5+3=8. Consequently dim L=dim CE−dim E=3.

This also gives a normalization of the *unquotiented* subproblem: after invertible changes of bases in C and E and diagonal normalizations, the first-product family is exactly multiplication of degree≤3 and degree≤4 polynomials evaluated at ≥8 distinct t-values. Completeness of this representation is not inferred from a single polynomial example; it follows from the one-dimensional growth. The ≥8 distinct values are necessary because u x² has full support S and the eight polynomial evaluations independent.

For hypothetical rank31, this closes every equality candidate with dim N=2 except the scalar-code branch ρ=3, dim L=3, rank H=6. For ρ=4, Yang’s skew-augmentation inequalities force L=6,H=9. Equality implies the rank-4 member's one-dimensional kernel is common, and the next two operators, compressed to a 3-space, commute; see D92 notes. The explicit diagonal toy model C=polynomials span{1,t,t²,t³}, E=span{1,t,t²,t³,t⁷}, evaluated on 11 distinct points, realizes ρ=4,L=6,H=9 and strong normalization of the first column. It shows an additional input/second-column condition is needed for that branch; the toy model is not a rank31 matrix-multiplication identity.


## Appendix A2. Common kernel dimension two: physical Hankel annihilator

Original local audit checkpoint: `FMM-D92-M245-second-column-Hankel-obstruction.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This is a new conditional lower bound for scalar ⟨2,4,5⟩ in Yang's strong normalization. It eliminates the entire dim N=2 branch at hypothetical rank31 (also 32 and 33), but not the remaining small-common-kernel cases.

### Setup

Let R be the number of products, W:F^R→F^20 their output map, and C_0(a),C_1(a), B_0(v),B_1(v) the two physical inner-coordinate code families, with a∈F^4 and v∈F^5 labeling the same outer row/column coordinates for both colors. The componentwise product identities are

W(C_0(a)B_1(v))=W(C_1(a)B_0(v))=0,
W(C_0(a)B_0(v))=W(C_1(a)B_1(v))=a⊗v.

Work over an algebraic closure, after Yang's diagonal and strong normalization. By D91, if dim N=2 then on S=supp B_1 the first-color A code and second-color B code have the univariate normal form x·degree≤3 and ux·degree≤4 respectively, with pointwise x,u nonzero on S and at least eight distinct t-values; B_1 is zero off S. Rescale the whole pair of A families on S by x^{-1} and whole pair of B families by (ux)^{-1}, and compensate by rescaling W columns on S by ux². Thus we can assume

C_0(a_i)|_S=t^i, B_1(v_j)|_S=t^j, 0≤i≤3, 0≤j≤4

for genuine bases (a_i) and (v_j) of the physical outer coordinates; use these same bases in both diagonal identities.

### Dimension argument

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

### Scope

Yang's normalized dim N cannot exceed 2 by Lemma 8 (otherwise C E_0⊂E of dimension5 has required dimension ≥dim N+3). D92 therefore leaves only dim N=0,1. For ρ=4, rank31 equality in Yang's bound forces dim N=1 and a commuting, cyclic three-dimensional quotient algebra (provisional next note); the low-common-kernel cases are not claimed solved.


## Appendix B. Rank-three equality compression

Original local audit checkpoint: `FMM-D93-M245-rho3-compression-equality.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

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


## Appendix C1. One-common-kernel rank-three case: symmetric Koszul image

Original local audit checkpoint: `FMM-D95-M245-one-kernel-symmetric-Koszul.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

Consider hypothetical rank31 scalar ⟨2,4,5⟩ in Yang v3, with ρ=3 and common kernel dim N=1. Write ℓ=dim L=5 or6 as in D93, so rank H≤ℓ+3. This note proves that a certain natural projected symmetric product has image dimension **h≤3**. It does not exclude h=2 or3.

### Symmetric product on a three-dimensional subspace

Let n span N. D90's projected lift X_n:C→U/N, with C the three-dimensional coefficient space for F_1,F_2,F_3, has rank3 because n,σ_1(n),σ_2(n),σ_3(n) are four independent vectors (strong normalization). Thus its image V is a three-space. Identify V with C via X_n. Lift symmetry from diagonal commutativity says F_i(X_n e_j)=F_j(X_n e_i), so the restriction is a surjection
S:Sym² V→L₀⊂L.
Put h=dim L₀, I=ker S⊂Sym² V. The slice tensors can be described by multiplication of linear forms modulo I. Let e∈U/N be a fourth vector outside V and write β_i=F_i(e).

### Exact restricted skew image

Before taking quotient by I, the skew augmentation on V⊗Λ²V maps into Sym²V⊗V by sending a basis wedge and a vector to their signed two placements. Its image is exactly the kernel of multiplication Sym²V⊗V→Sym³V: the elementary differences identify all placements of each cubic monomial. It has dimension 18−10=8. After replacing Sym²V by Sym²V/I, the image of the restricted augmentation is the kernel of induced multiplication
(Sym²V/I)⊗V → Sym³V/(V I).
Indeed the full preimage of V I adds just I⊗V to the full kernel. Therefore its rank H₀ equals 3h−10+dim(V I).

The extension e produces three skew columns. Projected outside L₀ in each of the three outputs, they have rank 2 if the three β̄_i span one dimension, and rank 3 if they span at least two (the scalar skew coefficient kernel is zero in the latter case). Since L is spanned by L₀ plus these β_i, this contribution depends on ℓ−h. These projected dimensions add to the rank H₀ already counted.

- h=5: V I has dimension3 (one nonzero quadric); H₀=8. If ℓ=6, the extension contributes at least2, contradicting H≤9.
- h=4: two independent quadrics yield dim(V I)≥5. Their three-dimensional multiples spaces intersect in dimension at most1: an equality l f=m g of nonzero linear multiples determines the ratio l/m up to scalar because f,g are independent. Hence H₀≥7. If ℓ=5, add2 >8; if ℓ=6, add3 >9.
- h=6: I=0 and H₀=8, with ℓ=6. Addition of the β_i columns modulo restricted image is the span of cubic minors Δ_ij=x_jβ_i−x_iβ_j. If all vanish, the β_i=x_i v for a common linear v by coprimality of the variables, so F_i(e)=F_i(v) for every i, contradicting that U/N has trivial common kernel. If their span had dimension 1, use the polynomial identity x₁Δ₂₃−x₂Δ₁₃+x₃Δ₁₂=0; all would be scalar multiples of one nonzero polynomial, forcing zero coefficients by linear independence of x₁,x₂,x₃. Thus they span at least2, and H≥10 >9.

### The remaining h=5, ℓ=5 is also impossible

Here H₀=8 and Yang gives H≤8, so every cubic minor vanishes modulo V I, i.e. all x_iβ_j=x_jβ_i in the graded algebra R=F[x₁,x₂,x₃]/(q), q a nonzero quadric generating I. Choose independent linear forms x,y whose common projective zero point is outside q=0. After extending x,y to a basis, x is a nonzerodivisor in R (q is not divisible by x), and y is a nonzerodivisor modulo x (q restricted to x=0 has nonzero square term in the third coordinate, hence no factor y). Relations on all linear forms are invariant under this basis change. Reducing x β_y=y β_x modulo x gives β_x=x v for some degree-one v. Since x is a nonzerodivisor, the relations with x then give β_i=x_i v for every i. As above, this gives a nonzero common kernel vector e−v in U/N, contradiction.

This proves h≤3. Moreover the D93 support inequality says ℓ5 implies joint support ≥30, and ℓ6 implies support 31. Subsequent work should exploit the h=2,3 symmetry on a physical tensor and should not call this a proof of rank32.


## Appendix C2. One-common-kernel rank-three case: quadratic net

Original local audit checkpoint: `FMM-D96-M245-quadratic-net-last-one-kernel.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

Under D95's hypotheses, h≤3. We can further exclude h=3 without assuming an inverse theorem for coordinatewise product spaces.

If h=3, S:Sym²V→L₀ is a surjection between V (dimension3) and L₀ (dimension3) in the sense that it defines three linearly independent homogeneous quadratic coordinate forms. It is also concise: a nonzero v with S(−,v)=0 would be killed by every F_i in U/N, contrary to the definition of N. Since ℓ=5 or6>h, a generic combination β(γ)=F_γ(e) contributes one dimension outside L₀. Therefore ρ=3 would force rank of S(γ,−)≤2 for generic γ and hence every γ. In characteristic zero this says the Jacobian determinant of the three independent ternary quadratic forms is identically zero.

**Elementary net lemma.** Three independent homogeneous quadratics in three variables whose Jacobian determinant vanishes identically must, after a linear coordinate change over the algebraic closure, depend on only two variables. Indeed, if they have a common factor, their residual linear forms are independent and the projective map is dominant, a contradiction. Otherwise their base locus is finite. A general projective line misses that base locus and maps nonconstantly; the image of the whole plane, being non-dominant and not contained in a line by independence, is a curve of degree≥2. The restriction to that source line has degree2 (pullback of a line); hence the image curve must have degree2 and the restricted map degree1. The curve is an irreducible conic. Over the algebraic closure put its equation into the form y₁ y₃=y₂². Unique factorization of the three degree-two forms and their gcd=1 then gives (l₁²,l₁l₂,l₂²) up to nonzero scalars, with linear forms l₁,l₂. This net is not concise on a three-space. The standard Jacobian algebraic-independence criterion in characteristic zero converts vanishing affine Jacobian into non-dominance of the homogeneous projective map.

Thus h≠3. D93's minimal growth applied to N plus the three-dimensional projected lift gives h≥2. Since there are only three β_i, ℓ−h≤3, so h=2 forces ℓ=5. In this last case C·E has dimension10, |support B₁|≥30, and C² on the support of a generator of N has dimension exactly7 and contains E after the natural diagonal scaling whenever that support is all of E; more generally the conclusion is the equality dim(u C²+E)=7 and dim(u C²)≥7, hence E⊂u C² and support equality follows.

A further narrow necessary condition is easy to extract. The pencil S*(L₀*) of quadrics is concise. Let I be its four-dimensional orthogonal space in Sym²V. The cubic inverse system (V I)⊥ consists of cubics all of whose partial derivatives belong to that pencil. A cubic with two independent derivatives would make both pencil quadrics depend on the same two variables, contradicting concision; hence each such cubic is a pure cube (or zero). A linear space consisting of pure cubes and zero has dimension at most1. In D95 notation this gives H₀≥5 and the β contribution is exactly 3, so equality Yang H=8 forces the cubic inverse system to be one-dimensional and the pencil to contain that pure cube's square. Thus the remaining ν=1,ρ=3 case has ℓ=5, h=2, H=8, and a concise two-dimensional quadratic pencil containing a square. No contradiction is claimed for this last case or for ν=0/ρ=4.

If the resulting C-square evaluation geometry has a common degree≤3 univariate model (e.g. its support lies on a rational normal cubic with the natural normalization), the already proved D92 coefficient argument rules it out as well: B₁ then contains the four monomials of degrees0–3, so output forms in the annihilator of K+tK are Hankel on their 4×4 subtable (dimension 7+4=11), whereas support at least30 and polynomial degrees0–6 in K give annihilator dimension at least30−22+6=14. The non-univariate possibilities are not classified here.


## Appendix D. One-common-kernel rank-three case: projective geometry and Hankel

Original local audit checkpoint: `FMM-D97-M245-rho3-one-kernel-eliminated.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This closes another branch, not the overall scalar ⟨2,4,5⟩ rank question. Use D96: ρ=3, dim N=1 in a hypothetical 31-product decomposition implies dim L=5, h=2, equality dim(u C²+E)=7, where u is the nonzero common-kernel vector, C the normalized first-color A code (dim4, contains 1), and E=J the second-color B code (dim5). Strong normalization and E⊃uC give dim(u C²)≥7 (apply Yang Lemma 8 to the 4D physical subspace corresponding to uC). Therefore E⊂u C² and equality dim(u C²)=7; its support S is exactly supp u and supp E. D94 gives |S|≥30.

### The physical coordinate points lie on a rational normal cubic

On S, C is a four-dimensional evaluation space with constant coordinate 1. Its distinct projective coordinate points X lie in P³ and all lie in the affine chart corresponding to this 1. After dividing by u, E/u is in the restrictions of homogeneous quadratics on X, using the affine chart. The product C·E has dimension 5+dim L=10 and, after division by u, is a space of functions on the distinct points. Consequently |X|≥10. The homogeneous quadrics through X make a three-dimensional space I₂ because dim C²=7.

There can be no cover of X by the union of two planes: otherwise the corresponding two nonzero elements c,c′ of C have c·(u c′)=0 with u c′∈E, contradicting strong normalization. More generally, if some plane contains all but at most four distinct points of X, choose a nonzero element of the five-dimensional E/u vanishing at those remaining points and multiply by the linear plane equation in C. This again contradicts strong normalization. Repeated physical coordinates cost no extra equations here because E⊂u C².

The three independent quadrics have no common factor: a common linear factor would leave only a plane plus the common zero locus of three independent linear forms (a point), covered by two planes. A common quadratic factor would make all the quadrics proportional. If their projective common zero locus were zero dimensional, Bézout for three quadrics (a proper complete intersection in P³) gives length eight, impossible for |X|≥10. Thus it has a curve component.

The following possibilities for components of the common zero locus are excluded:

1. **A plane conic (including two intersecting distinct lines).** Restrictions of the three quadrics to its plane are all multiples of its single defining quadric, so at least two independent combinations are divisible by the plane equation. Their residual independent linear forms cut out a line. Thus all common points lie in the plane plus that line, hence in two planes. An irreducible planar curve of degree≥3 would instead force a common plane factor, already excluded.
2. **Two skew lines.** Split coordinates into two pairs x,y with the lines x=0 and y=0. All the quadrics are pure bilinear xᵀAᵢy. The annihilator of the three independent 2×2 forms is one-dimensional, so among pairs [x],[y] with x,y≠0 there is at most one whose rank-one tensor annihilates the forms. Its common-zero points lie on the joining line through the original two lines. The whole base locus is covered by two planes (one containing the joining line and the first skew line; one containing the second skew line).
3. **A single line as the only curve.** Write the line x=y=0 and each quadric x Aᵢ+y Bᵢ with Aᵢ,Bᵢ linear. In a pencil plane [x:y]=[a:b], set x=as,y=bs and divide by s off the line. The three equations then form a 3×3 coefficient matrix on (s,z,w). Its first column has degree2 in (a,b), the other two degree1, and its determinant has degree4. If the determinant is nonzero as a polynomial, off-line isolated solutions occur in at most four pencil planes, one point each: rank≤1 and any off-line solution would give a further line. If the determinant is identically zero, generic rank-two kernels must lie on s=0 (else infinitely many off-line points imply another curve); hence the last two columns are always dependent. At any special plane, rank two then still gives only points on the line, while rank≤1 with an off-line solution again produces another curve. The generic-rank≤1 case likewise cannot have any off-line points without another curve. Therefore at most four distinct common points lie off the sole line, and a plane through it contradicts the preceding E argument.

Thus there is an irreducible nonplanar curve component D. Choose two independent quadrics in I₂ with no common factor (fix one nonzero quadric, then avoid the finitely many proper subspaces of I₂ sharing one of its irreducible factors). Their complete intersection has degree4, so D has degree3 or4. If degree4, it is the entire complete intersection and occurs with multiplicity one. The complete intersection is unmixed and generically reduced, hence reduced, and its saturated ideal is generated by the two quadrics. There would be only two independent quadrics through D, contradiction. A nondegenerate irreducible cubic in P³ is a twisted cubic: on its normalization the degree-three hyperplane line bundle has at least four independent sections. Adding an effective hyperplane divisor one point at a time grows the section space by at most one each time, so dimension four at degree three forces a degree-one divisor with two sections. Its nonconstant function with a single simple pole identifies the normalization with P¹. The four hyperplane coordinates then give the complete embedding by O(3). Hence the quadrics through it have dimension3 and their common zero locus is exactly the cubic, as seen directly from the three 2×2 minors in the parametrization (s³,s²t,st²,t³). Therefore every point of X lies on this rational normal cubic.

### Hankel conclusion

Change parameter coordinates to put all finitely many X into one affine parametrization chart. On S the first-color A code becomes x·Polys≤3 for a pointwise nonzero scaling x; the B_1 code contains u times that whole code, and is zero off S. Rescale the coordinates and choose the common physical bases so that C₀(a_i)=t^i on S for i=0,…,3 and B₁(v_j)=t^j on S for j=0,…,3, for the four-dimensional v-subspace thus chosen; extend the v basis by v₄. Divide the corresponding A and B family coefficients only on S and compensate by the inverse product scaling in W, exactly as in D92.

Quotient the output by W(F^{Sᶜ}) and let K be the kernel on F^S. Then dim K≤31−20=11, and K contains evaluated degrees0–6 because the off-color products of those two four-dimensional polynomial portions vanish. Those seven evaluations are independent, since there are at least ten distinct parameter values. K∩tK contains the six independent evaluations of degrees1–6. Consequently dim ann(K+tK)≥|S|−22+6≥14.

Every such output functional is Hankel on the 4×4 output subtable indexed by a_i,v_j with i,j≤3, by the identical second-color identity comparison in D92; the remaining fifth column is free. This subspace has dimension 7+4=11. Injectivity of the association from the annihilator to output forms gives a contradiction.

Thus rank31 cannot have ρ=3 and dim N=1. Together with D92, Yang's rank31 case can still be ρ=3, dim N=0, or ρ=4, dim N=1 (the cyclic compression in D94). Verify the above branches independently before treating this as a theorem; there is no rank32 conclusion here.


## Appendix E. Rank-four cyclic equality structure

Original local audit checkpoint: `FMM-D94-M245-rho4-normal-form-and-support.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

Partial structural reductions only, not a proof of rank32.

### Rank31 with ρ=4

Yang v3 forces dim L=6 and rank H=9. Choose F_1 of rank4; S=im F_1 and N_1=ker F_1 (dimension1). The contribution H(a,b,0) has rank exactly 8+dim(F_2(N_1)+F_3(N_1)): its last two components cover S² and its residual first component is those two images. The quotient of H(0,0,c) outside S² in those last components is (−F̄_3 c,F̄_2 c), where bars indicate quotient by S. It has rank≥1 since the two images span L/S (dimension2). Thus H=9 forces F_2(N_1)=F_3(N_1)=0 (hence common N=N_1) and the latter combined quotient map has exactly rank 1.

Identify V=U/N with S via F_1; choose complementary independent a,b in L representing the quotient directions. Then F_2(v)=A v+aλ(v), F_3(v)=B v+bλ(v) for a single nonzero linear functional λ. For c∈ker λ, H(0,0,c) has zero quotient outside S² and must belong to H(a',b',0) since that latter space has codimension one in im H. Reading the last two components fixes a',b' up to signs, giving by the first-component equality
λ(Ac)=λ(Bc)=0, and (AB−BA)c=0.
Thus on K_λ=ker λ (dimension3) A,B preserve and commute.

For n∈N nonzero, the projected lift X_n from D90 has rank3 (four independent original vectors n,σ_i(n) and just one quotient direction removed). The symmetry F_i X_n e_j=F_j X_n e_i, projected to the quotient L/S, forces all X_n coefficient vectors into K_λ, using independence of a,b. If x=X_n e_1 in K_λ, the other two lift vectors are A x and B x. Hence x,A x,B x are a basis. Because A,B commute and x is cyclic, the span of I,A,B in End(K_λ) is a 3-dimensional unital commutative algebra: any polynomial in A,B is determined by its value on x, and every such value has a representative in span(I,A,B). K_λ is its regular module. In particular this is a precise equality structure, not a generic bounded-rank argument.

The polynomial toy model C=span(1,t,t²,t³), E=span(1,t,t²,t³,t⁷) on 11 distinct evaluation points realizes the entire first-column rank profile, with anchor t³ for F_1. The quotient basis exponents are t^4,t^5,t^6,t^8,t^9,t^10; F_1 uses 4,5,6,10; on ker λ the two other endomorphisms are the shift B and B², and H has rank9. It has strong pointwise independence by ordinary polynomial multiplication to degree≤10. It does not satisfy the additional second-column identities of a full 31-product factorization; those must be used.

### Support improvement when ρ=3

D93 supplies a subspace M⊂U with f_0(U)=J contained in the minimal product span C·f_0(M), where C is the first-column diagonal coefficient space. Since f_0(M)⊂J and C contains 1, all three support sets supp f_0(M), supp J, supp(C·f_0(M)) are equal, say S. This **is the support of the whole B_1 family**, not just the compression subset. On S the correct-color C_1·B_1 products span the full output of dimension20. The zero-color C·J product span is in the kernel, supported on S and has dimension5+dim L. Thus |S|≥25+dim L. In the two D93 cases L has dimension 5 or6, giving S of size at least 30 or31, respectively. In particular the support-complement term loss in D92's style of output quotient is at most one.

This support bound is useful without a code classification. The more restricted promising question is how the correct-color output identities interact with these large-support (3→1)/(4→2) critical growth pairs; there is no completed lower bound for these branches.


## Appendix F1. Rank-four square-eight case: genus-one shifts

Original local audit checkpoint: `FMM-D98-M245-genus-one-quotient-Hankel.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This is a further branch exclusion, not a rank32 result. In D94's remaining ρ=4 case let u span the one-dimensional common kernel (viewed in J). Suppose A-coordinate support S of u is all 31 positions, dim C²=8, and the two independent quadrics through the distinct A-coordinate points cut out an **integral complete-intersection quartic curve** D in P³. Under these assumptions rank31 is impossible.

### Reduction to sections on the quartic

D94's cyclic 3-space shows dim(u C²+E)=5+3=8 (products u c_i c_j have quotient image exactly the 3-dimensional commuting space F₁(K_λ)). Hence E⊂u C² because dim(u C²)=8 on full support. After dividing the B code by u and compensating W on coordinates, E is a subspace of evaluated degree-two sections, and C·E (dimension 11 in the ρ4, rank31 case) consists of evaluated cubic sections. Choose the affine chart corresponding to the normalized constant A function. At least eleven coordinate points are distinct because C·E has dimension11 and its coordinates depend only on these points.

The integral quartic complete intersection has arithmetic genus one and trivial dualizing bundle by adjunction, so any line bundle of positive degree d has d sections by Riemann–Roch and duality. In particular C is the entire evaluated section space of O_D(1) (degree4), and the ambient evaluated cubic space has dimension at most 12. This reasoning also applies to an integral singular complete intersection, not just a smooth elliptic curve.

Choose two distinct smooth curve points P,Q away from the finite coordinate support. Choose independent hyperplane sections a₀,a₁ through their joining line, with the denominator a₀ avoiding every coordinate point (and with remaining intersections smooth). A line meeting the complete intersection in at least three points counted scheme-theoretically would lie in both defining quadrics, impossible for an integral quartic. Thus the pencil has exactly P,Q as base divisor, and t=a₁/a₀ has at most two poles counted with multiplicity, at a smooth divisor T. In particular t is a nonconstant rational function of degree at most two.

### A twisted Hankel-type relation

W is surjective, K=ker W has dimension11, and K=C·E because the off-color products vanish and have dimension11. The space K+tK is evaluated from sections of O_D(3)(T), degree at most14, so dim(K+tK)≤14. Thus its annihilator has dimension at least 31−14=17.

Let A_t be the physical A inputs a for which t C₀(a) is again in C. These contain the evaluated sections of O_D(1)(−T), dimension at least2. Define T_A:A_t→A by that shift; include B_t of dimension at least2 in the B inputs for which the second-color B₁ undergoes the same shift, since (after scaling) E contains C. Define T_B similarly. For λ annihilating K+tK the correct-color representations C₀(a)B₀(v), C₁(a)B₁(v) of the same output differ in K, as in D92. After multiplication by t, their λ-evaluations still agree. Therefore the output form h associated to λ satisfies
h(T_A a ⊗ v − a ⊗ T_B v)=0 for a∈A_t,v∈B_t.

These relations span at least four independent output tensors. In detail the displayed linear map on A_t⊗B_t is injective: if Y is in its kernel, view it as a map B_t^*→A_t. The first term has image T_A(im Y) (because the dual of the inclusion of B_t is surjective), and the second has image contained in im Y. Thus a nonzero Y would give a nonzero T_A-invariant subspace in A_t and an eigenvector over the algebraic closure. Such an eigenvector section would vanish on every coordinate point except on a single level set t=c of size at most two. There are at least eleven distinct coordinate points, but a nonzero hyperplane section vanishes at only four distinct curve points at most. Thus no eigenvector.

The 17-dimensional annihilator injects into a space of output forms of dimension at most 20−4=16, contradiction.


## Appendix F2. Rank-four square-eight case: all relevant quartic schemes

Original local audit checkpoint: `FMM-D99-M245-quartic-complete-intersection-branch.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This extends D98 from integral quartics to every relevant complete-intersection quartic. It remains a conditional branch of the scalar ⟨2,4,5⟩ rank question.

Assume rank31, ρ4, and the generator u of the one-dimensional common kernel has full 31-coordinate support. Suppose dim C²=8. By D94, dim(u C²+E)=8, so E⊂u C². After scaling out u, the B-code E consists of evaluated quadratic sections in the coordinate points X⊂P³ of the four-dimensional first-color A code C, and off-color product K=C·E has dimension11 and is the full output kernel. Consequently |X|≥11 distinct points. The two independent quadrics through X have no common factor: a common plane factor would place X in a plane plus the line cut by their two residual linear forms. This is impossible since C⊂E and a union of two planes gives two nonzero vectors c,c′∈C with componentwise product zero. Thus their common scheme D is a degree-four complete-intersection curve (a local complete intersection), with trivial dualizing bundle and arithmetic genus1.

### The relevant curve is reduced and has a useful secant

If D is nonreduced, its support has degree at most3 by unmixedness. A twisted cubic component of degree3 already has multiplicity1 and cannot accompany a multiplicity≥2 component in degree4. A planar irreducible cubic component would force both quadrics to contain its plane, contradiction. A conic plus at most one line is covered by two planes. At most three lines, unless all three are skew, are also so covered; three mutually skew lines cannot lie on two independent quadrics. For that last fact put the first two as x=0 and y=0, so quadrics containing them are mixed xᵀAy, and the third skew line is y=Bx with B invertible. Vanishing on it forces A B skew-symmetric, a one-dimensional possibility. Thus a nonreduced D would have support covered by two planes, contradiction.

If reduced D consists entirely of lines, a pair of meeting lines lies in a plane, so two disjoint meeting pairs cover the four lines by two planes. In the absence of such a pairing their finite intersection graph either has three mutually disjoint lines (the skew obstruction just given) or is a triangle plus an isolated line, impossible because a projective complete intersection of two quadrics is connected. For example connectedness follows from H⁰(D,O_D)=F via the Koszul sequence and vanishing intermediate cohomology of line bundles on P³. This excludes the all-line case.

### Conic and two external skew lines are impossible

After excluding two-plane covers, a reducible nonline curve would be a twisted cubic plus one line, or a plane conic plus two external skew lines. The latter is not a degree-four complete intersection: each external line meets the conic plane in exactly one reduced point, so its scheme intersection with the conic is either empty or that one reduced point. Connectedness forces both attachments. The two attachment points are distinct because the external lines are skew. The normalization (or consecutive union exact sequences) then gives χ(O_D)=1+1+1−1−1=1, arithmetic genus zero, contrary to arithmetic genus one for a (2,2) complete intersection. This also deals with the potential secant degeneracy in the remaining conic case, without needing any support count on a line.

For an irreducible nonline curve choose a generic secant of two smooth points P,Q off X. For the twisted cubic plus line, choose P outside the line and Q outside the plane spanned by P and that line. In either case the secant is not contained in D and intersects D in precisely the two simple distinct points P,Q: at least one of the two quadrics has nonzero quadratic restriction to it. Choose independent a₀,a₁ in the pencil of hyperplanes through the secant, with denominator avoiding X and remaining zeros smooth. The fixed divisor P+Q cancels in t=a₁/a₀. This rational function is nonconstant per component: the nonlinear nonplanar component cannot be in a hyperplane of the pencil, and the line component is skew to the secant so likewise cannot be in such a hyperplane.

### Twisted-cubic-plus-line and irreducible cases

Here t is nonconstant on every component and has a pole divisor T of degree2 at smooth points. No field extension or divisibility claim about coordinate codes is needed. Riemann–Roch and the trivial dualizing line bundle give h⁰(O_D(3)(T))=14: the inverse bundle has strictly negative degree on each irreducible component, so has no section. Thus K+tK lies in an evaluated space of dimension14. Similarly h⁰(O_D(1)(−T))≥2, giving A_t,B_t of dimension≥2 as in D98 (C⊂E). No t-shift eigenvector can occur: its support is contained in a single finite level set t=c of at most two nonbase points, and the five-dimensional E can be chosen to vanish at those distinct coordinate points while still nonzero, contradicting no zero divisors. Applying D98's relation map with these four independent output relations gives 17≤16, contradiction.


## Appendix G1. Rank-four square-seven case: block quotient

Original local audit checkpoint: `FMM-D100-M245-coordinate-type-quotient.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This excludes the full-support dimension-seven-square branch and the nearly full-support versions. It does not settle rank31 overall.

Use D94 ρ4 equality (dim L=6, E=J has dimension5, dim CE=11), write E=uC⊕⟨v⟩ with u generating the one-dimensional common kernel, and let S=supp u, s=|S|. Suppose the evaluated square C_S² has dimension7. If S is proper, this dimension is automatic: dim(u C²+E)=8 by the cyclic equality structure in D94, and E∩F^S=uC (the extra v is nonzero off S because E has full support at rank31), so dim u C²=7. For the proof of E full support: W from the correct-color products C₁ E supported there has output rank20, and CE is an 11-dimensional subspace of its kernel there, forcing support ≥31.

Divide the B families by u on S and compensate by W, making E|S=C_S plus the extra vector v/u. Outside S do not rescale. The first four physical B₁ input directions now induce the same coordinate labels as the four first-color A directions, because they are uC.

Partition S by distinct affine first-color A coordinate tuples p_i (normalized C contains 1), with n types. For each type i, the restrictions of B₁(v) lie in the two-dimensional span of the block-constant vector and the extra template (v/u)|i. The number of independent extra templates beyond constants is z≤n. Partition Sᶜ by its own first-color A tuple; let n_out be the number of these types, at most 31−s. There only the single extra physical B₁ direction η (the fifth coordinate) contributes, as uC vanishes off S. The fixed extra vector cannot vanish identically on any nonempty block, since E has full support.

Let T be the direct sum of the above block-local B₁ spans, dimension n+z+n_out. The off-color kernel K=CE is contained in T because each first-color A functional is constant on its own type. Also K=ker W because both dimensions are 11. Thus the quotient output by W(T) is naturally
F^31/T = ⊕_blocks (physical block)/(local B₁ span),
of dimension 31−n−z−n_out.

For each summand, its projection from the original output tensor A⊗B can be read using either correct-color identity. The first-color version factors through p_i(a) times a B-linear map (C₀ is constant on the type). The second-color version factors through the corresponding B₁ span, spanned by p_i on the first four directions plus η for i in S, and just η outside. Thus its dual embeds in
span(p_i⊗p_i, p_i⊗η) for i in S, or span(p_i⊗η) outside;
for a type where the two B₁ templates are proportional the actual subspace can be smaller. The sum of **all** these dual spaces lies in the sum of the 7-dimensional span of p_i⊗p_i on S (dual to C_S² evaluation) and the at-most-four-dimensional A*⊗η. Consequently
31−n−z−n_out ≤ 11, i.e. n+z+n_out≥20.

If s≥28, then n_out≤3 and z≤n imply n≥9. The 7-dimensional square gives three quadrics through those n distinct A-coordinate points. D97's geometric reasoning applies already for n≥9, strictly more than the eight-point proper complete-intersection bound. Two-plane covers are excluded by C_S×C_S no zero divisors (uC is in the physical E), and in the sole-line case with at most four residual points choose a plane containing the line and one residual point; a second plane can contain the remaining at most three points, again a forbidden cover. Thus X lies on a twisted cubic, giving a degree≤3 polynomial A code on S and the matching four physical B₁ polynomial inputs supported on S.

Now quotient output by W(F^{Sᶜ}) exactly as in D92. The kernel K_S has dimension at most11, contains polynomial degrees0–6, and K_S∩tK_S contains degrees1–6, six independent evaluations. Its sum with tK_S has annihilator dimension at least s−22+6≥12. The second-color identities make every associated output form Hankel on the matching 4×4 subtable, permitting at most 7+4=11 dimensions. Contradiction.

Hence this rank31 branch has s≤27 (necessarily dim C_S²=7). If s=27 and the complement's output image has dimension≤3 rather than its maximal 4, the same count gives an additional margin: when n≥9 it rules out that case too. The full-support branch with dim C²=8 is addressed separately by D98/D99. This analysis proves no general rank32 lower bound; low-support ρ4 and ρ3/N=0 remain open here.


## Appendix G2. Rank-four square-seven case: alternating output

Original local audit checkpoint: `FMM-D101-M245-antisymmetric-coordinate-obstruction.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

In D100's dimension-seven A-square branch, assume a hypothetical rank31 scalar MM factorization. Let S be the support of u, s=|S|, E=u C⊕⟨v⟩, n the number of first-color A coordinate types on S, and z the number on which v/u varies. Continue with the same block quotient F^31/T, where K=CE⊂T, and where an S-block's local T_i is spanned by constant 1 and w_i=(v/u)|i. Extend the fourth-dimensional physical B input subspace W₀ for uC by the fifth input η. On S scale by u as in D100 so that first A color = p_i(a)·1 and B₁|block = p_i(b₀)·1+η(b)w_i.

### Coordinate-level antisymmetry

A necessary condition is
6 ≤ 2(n+z)−s.
To prove it, inspect each type block and any a in ker p_i. The two correct-color representations have the same image in the block quotient Q_i=F^(r_i)/T_i. The C₀(a)B₀ term is zero there, so C₁_i(a)∈T_i and, if w_i varies, w_i C₁_i(a)∈T_i as well (the B input directions p_i|W₀ and η are independent). The off-color C₁_i(a)B₀_i(b) is zero in Q_i for every b. The B₀_i map surjects onto Q_i, because the first correct-color representation projects surjectively onto the block and the A factor is the fixed scalar p_i.

- On a constant block, C₁_i(a) must be a constant vector, and vanishes if Q_i is nonzero (r_i≥2) by the off-color relation. Any first-color input deviation from p_i can occur only in a physical singleton block. Quotient surjectivity from the other color gives r_i≤2, since its B₁ direction is single.
- On a varying block with ≥3 distinct w_i values, T_i and its w_i-multiplicative preimage intersect just in the constants (because 1,w_i,w_i² independent). The same off-color condition forces C₁_i(a)=0 since Q_i is nonzero. Moreover dim Q_i≤2 by the two B₁ directions, so r_i≤4.
- If exactly two w_i values, T_i is the span of their two level-set indicators; Q_i is the direct sum of those two coordinate subblocks modulo their constants. Deviations C₁_i(a) are constant within each level, and the off-color relation forces the constant zero on every level of multiplicity≥2. Each level has multiplicity≤2, because on that level B₁ is a single fixed linear functional, whereas its quotient has dimension multiplicity minus one and is reached by the second-color output too. Therefore possible deviations live only at singleton levels.

In all cases, possible deviation positions number at most 2 dim(T_i)−r_i. Sum them over i to get 2(n+z)−s. Evaluate matrix multiplication on A inputs and B₁ inputs in W₀ identified by the same four-dimensional coefficient label. At each position outside these deviations, the A₁ coefficient and B₁ coefficient are both proportional to its fixed p_i, so that position contributes nothing to the antisymmetric part. Off S the B₁ input from W₀ vanishes by construction. The correct output maps Λ²F⁴ injectively into the 16-dimensional A⊗W₀ output subspace (characteristic zero), so its image has dimension six and requires at least six deviation positions. This proves the inequality.

In particular n≥8, because s≥23 from the 16-dimensional correct product on W₀ plus the 7-dimensional off-color kernel on S, and n≤7 would give 2(n+z)−s ≤28−23=5.

### Nine or more types tighten the earlier geometric obstruction

If n≥9, the three quadric equations on the coordinate points give the D97 twisted-cubic conclusion, using the no-cover-by-two-planes condition for C_S×C_S. After normalizing on S write C=P≤3(t), E|_S=P≤3(t)+⟨g⟩ with g arbitrary as a coordinate vector (it need not be a polynomial or constant across repeated types). Quotient the output by contributions from Sᶜ. The kernel K_S on S is **the projection of the full K** onto S (a vector is in this kernel exactly if a complement vector can cancel its output). Therefore
K_S = P≤6(t) + g·P≤3(t).
It follows K_S+tK_S⊂P≤7(t)+g·P≤4(t), of dimension at most 8+5=13, irrespective of how g varies inside types. The second-color argument of D92 forces each annihilating output form to be Hankel across the 4×4 block of the matching polynomial A and B₁ roots, giving at most 7+4=11 dimensions. Since the annihilator has dimension at least s−13, this forces s≤24.

Thus **if s≥25, the only possible first-color coordinate count is n=8**, and the antisymmetric inequality gives s≤26 (because n+z≤16). More explicitly s=25 or26 forces z=8, all eight blocks varying. At s=26 all six upper-bounded deviation positions must be used. The rank31 ρ4 dimension-seven-square branch is reduced to s=23,24,25,26 with these restrictions. This is still not a rank32 result.


## Appendix H. Varying physical inner line: final rank-four obstruction

Original local audit checkpoint: `FMM-D105-M245-varying-inner-line-excludes-rho4.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This is a new conditional branch elimination, not a rank32 result. It uses D94, D98–D101 and Yang's established lower bounds; in particular independent audit of those prior conditional steps remains appropriate.

Work over an algebraic closure of characteristic zero. Assume an actual 31-product decomposition, and write A_r and B_r for its fixed original scalar input forms (respectively linear forms on 4×2 and 2×5 matrices). Vary a line t in the two-dimensional inner space. On the B leg use input matrices supported on the varying inner vector t, with freely varying five-dimensional outer coefficients. On the A leg choose the first color as the annihilating row p(t), so that the first-color × second-color product is off-diagonal; p(t) depends linearly on t in fixed homogeneous coordinates. Use a complementary first/second color basis as needed.

For a fixed generic outer vector a_* the diagonal normalization D(a_*p(t)) is invertible on a nonempty Zariski open. By Yang Lemma 6, the stronger property holds on a nonempty open independent of particular nonzero physical input v: only finitely many physical supports occur and each gives a finite polynomial minor condition. Intersect with the open where generic ranks of the finite quotient matrices are attained. Assume the resulting generic ρ is four. D94 then gives common kernel dimension one, E_t equal to the B one-color input space (after the harmless diagonal normalization), E_t = u_t C_t + ⟨v_t⟩ with dim(u_t C_t)=4, and C_t E_t = ker W of dimension 11. One can choose u_t as a nonzero rational generator by Gaussian elimination on a fixed pivot chart; after deleting finitely many points its support S is constant. The same applies to the equality/non-equality of projective coordinate types, since their pairwise 2×2 minors are polynomials in t.

First, the previous fixed-line bounds imply 23≤s=|S|≤26 (D98/D99 treat the square-dimension-eight case, D100/D101 the dimension-seven case). Set O = complement of S. At every generic t the original restricted B_t on O has rank one: the 4D physical preimage of u_t C_t vanishes there, and rank is not zero since E_t has full support (its twenty correct products and its 11D off-color kernel force support ≥31). The diagonal normalization does not change the rank of the restriction to O.

### Rank-one pencil classification and the outside terms

An elementary fact: if a homogeneous matrix pencil M_0 t_0+M_1 t_1 has rank ≤1 on a nonempty open, all its 2×2 minors vanish identically. Either its two generator matrices have the same column factor or they have the same row factor. Indeed, write the generators as x_0 y_0ᵀ and x_1 y_1ᵀ; if both pairs of directions were independent, their sum would have rank two. A zero generator is included automatically.

Apply this to the O×5 original B restriction. If the two generators have a common column factor, all full B_r for r∈O are outright proportional to one linear form β on 2×5 matrices. Choose a rank-one B matrix X with β(X)=1 (the coordinate rank-one matrices span), and decompose B=(B−β(B)X)+β(B)X. The first term uses at most s products of the putative algorithm, because all O vanish; the correction A X·β(B) costs at most four products because X has rank one. This produces rank ≤s+4≤30, contradicting Yang's rank≥31 for M(4,2,5). So the O pencil must have a common **row factor**, an outer B direction b*. All full B_r for r∈O then vanish simultaneously whenever both inner rows lie in ker b*. This four-dimensional outer restriction is physically M(4,2,4), and Yang's lower bound 25 gives s≥25. Together s∈{25,26}.

### The stable A blocks cannot supply enough antisymmetric directions

By D101, for s≥25 the number of first-color A projective types on S is n=8, and at s=25 or26 all eight types vary in w_i=v_t/u_t (z=8). After removing finitely many t, the partition into types is fixed: for each pair of slots, projective equality of their A first-color directions is identically true or holds at only finitely many t. Within a type block, the **original** first-color A restrictions therefore give a rank-one pencil of size block-length ×4. (Diagonal scaling used to normalize each row does not affect its projective type.)

Again classify the two pencil generators:
- If they have a common row factor, the full A_r for that block all share one fixed outer A direction. No slot deviates: all complementary-color A coefficients also remain proportional to that direction.
- If they have a common column factor, the full original A_r in the block are proportional to a single full A form. If that form, seen as a 2×4 array, has rank one, the same no-deviation conclusion holds. If it has rank two, its two contractions in independent inner colors are independent in the outer space. Then **every** slot in this block deviates from its first-color A direction. Such a block contributes at most one independent alternating input direction: on the matching 4D B subspace identified with the A outer coordinates (from u_t C_t), every B_1 coefficient in this block is proportional to the block direction p_i; the A_1 coefficient is proportional to the fixed second direction p'_i of its common full A form. Its antisymmetric contribution factors through the single wedge p'_i∧p_i, regardless of the W coefficients.

All blocks here vary (z=8). D101's local off-color argument allows all-slot deviation in a varying block only when there are exactly two w-levels, each a singleton. Indeed, ≥3 levels allow no deviation, and any repeated of two levels forbids deviation on that level. Hence every block which contributes to the antisymmetric input space has length exactly two and carries at most one wedge direction. There must be at least six such blocks, because the exact correct-color output restricts injectively to the six-dimensional alternating physical input subspace. The other at most two blocks have length at most four by D101. This forces s≤6·2+2·4=20, contradiction.

This excludes **generic ρ=4** for a hypothetical rank31 algorithm. There is no need to assert that a nongeneric t with a different normalization has the same ρ. A rank31 algorithm would have to survive the generic ρ=3, dim N=0, finite 4→2 case of D102/D103. The established lower bounds used above are Theorem 2 of Yang v3, https://arxiv.org/html/2609.14393v3. No new exact rank follows yet.


## Appendix I1. Rank-three zero-kernel case: paired types and quotient difference

Original local audit checkpoint: `FMM-D102-M245-rho3-zero-kernel-paired-types.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This is an output-identity reduction for yet another rank31 scalar MM case, not a rank32 result. Use D93: a critical product P=C·M of dimension dim M+3 contains E, with M of dimension 3 or4. Let S be its support (=support of E), size ≥30. Choose m₀∈M nonzero on all S and normalize its coordinate values to 1 (scale both B families and compensate output). Since C also contains 1, each paired projective type (first-color A evaluation p, M evaluation μ) has unique affine normalization. Partition S by its n distinct paired types. Every vector of P is constant on each type, since P is spanned by pair products. Hence B₁=E is constant on each type too; denote its linear functional there by β_i, and the A₀ one by p_i. Terms outside S have B₁=0.

Let T be the block-constant vectors on S, extended by zero off S, and H=⊕_types (F^(block)/constants), with the outside coordinate blocks also present (their T is zero). The output quotient by W(T) is H modulo a residual kernel of dimension ≤1, because CE⊂T and dim CE=5+dim L≥10 while dim ker W=11. On the dual H*, the subspace Y coming from output forms vanishing on W(T) therefore has codimension ≤1.

For each type i, the two correct-color formulas give two linear maps of its block-quotient dual U_i* into A*⊗B*; their images lie respectively in p_i⊗B* and A*⊗β_i, since A₀ and B₁ are constant on that type. On Y their sum by blocks agrees. Thus for the subspace Y∩U_i*, the resulting output forms lie in the at-most-one-dimensional intersection span(p_i⊗β_i) and are injected (output map onto). Since Y has codimension at most one, dim U_i*≤2. This means each interior paired-type block has multiplicity ≤3. When dim L=6, CE is the entire kernel and Y=H*, so every multiplicity is ≤2 and n≥16 (outside support empty).

For dim L=5, S≥30, so n≥10. If n=10 then S must have size30 and every interior block multiplicity3. Every U_i* then has dimension2, and the residual codim-one functional restricting Y must be nonzero on each interior block. Since the difference Δ of the two global dual maps vanishes on Y, it has rank at most one. It cannot be zero in this n=10 scenario: if it were, the two maps on each 2D U_i* would coincide into a line, hence each would have a nonzero local kernel, producing at least ten independent kernel directions for the first dual map. The first map is injective on Y (because it agrees there with the actual inclusion of output forms into input duals), and Y has codimension one, so its kernel is at most one dimension. Let B_*≠0 span im Δ. Each interior block therefore satisfies
B_* ∈ p_i⊗B* + A*⊗β_i.
In particular rank B_*≤2. If rank is two, column space must contain each p_i (otherwise projecting to A*/p_i would retain rank2 whereas only one rank-one summand survives); then the first-color A forms on S span at most2, contradicting their rank4 on S (strong normalization with any nonzero supported B₁ input). If B_* has rank1, say p_*⊗β_*, the sum-space membership implies p_i is proportional to p_* or β_i is proportional to β_* for every i (quotient both factors). Choose nonzero a∈ker p_* and v∈ker β_*; A₀(a)B₁(v) vanishes on every interior type and outside S as well, contradicting strong normalization. Thus n≥11 in all these cases.

For M dimension3, the paired projective types are rank-one points in the linear P⁵ of the dual of the 6D product P, inside Segre P³×P² (degree10). At least eleven distinct types imply a positive-dimensional linear intersection: if intersection were finite, enlarge the P⁵ to a generic complementary P⁶ through it, avoiding positive-dimensional added intersection, and Bézout bounds length by degree 10. This alone does **not** locate all types on the same component, nor show a nondegenerate parametric normal form. It is an output-based narrowing; the rank31 case is still open.


## Appendix I2. Positive-dimensional paired section is impossible

Original local audit checkpoint: `FMM-D103-M245-positive-paired-component-obstruction.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

This eliminates an additional equality branch; the zero-dimensional 4→2 branch and low-support ρ4 are still open.

Use D93 and D102 with C the 4D A evaluation space, M the d-dimensional compressed B subspace (d=3 or4), E⊂P=C M (dim P=d+3), and X the physical paired types in Segre P(C*)×P(M*) lying in P(P*) embedded by product evaluation. Strong normalization implies the product map C×M has no zero divisors on the actual physical support. Let X′=Segre∩P(P*).

### Any positive-dimensional component has full projections

Suppose an integral positive-dimensional subvariety Γ⊂X′ projects to spans of dimensions a≤4 and b≤d. Its rank-one span dimension e satisfies e≥a+b−1: at the generic point of Γ, normalize the two coordinate vector families by nonzero coordinates into the function field F(Γ), where they have dimensions a and b. The span of their products is of dimension e, and the elementary Hopf lemma applies over an algebraically closed base. Equivalently, the bilinear product of the two restricted families is nonsingular; a kernel linear space must avoid the Segre, which gives the same dimension bound by projective dimension.

If a<4, the A forms annihilating the first Γ-projection have dimension 4−a. Their products with the whole M still form a nonsingular multiplication on the actual physical support (strong normalization), giving dimension at least (4−a)+d−1=d+3−a. All those products are zero on Γ, hence e≤a, forcing b=1. Symmetrically, b<d forces a=1. These implications show any positive-dimensional Γ has full projections: if one were deficient, both would have dimension one and Γ would be a point.

### A full-projection component is precisely a common rational progression

On Γ the two normalized function spaces C_Γ,M_Γ have dimensions 4,d, and their product has dimension exactly d+3 (Hopf lower bound and ambient P). The argument works directly in the function field of Γ, of any positive dimension: only evaluations of finitely many regular functions at two general points are needed, not a choice of curve. When d=3 the vanishing space at one regular evaluation point has dimension d−1=2; when d=4 it has dimension3, so we use the nested product step described next.

Pick a generic regular evaluation point, avoid poles of all functions, and let M_1=ker evaluation (dimension d−1). Then C_Γ M_1 is contained in the codimension-one part of the full product vanishing there and has dimension (4+(d−1)−1)=d+2 by Hopf. If d=3 this is exactly 5 and M_1 is two-dimensional. If d=4, repeat within M_1 with a second generic evaluation point whose evaluations remain independent on M_1 and on C_Γ M_1 (choose a point where a nonzero element of M_1 and a nonzero element of C_Γ M_1 do not vanish). The two-point vanishing part of M has dimension2, and its product with C again has dimension5 by the same upper and lower argument. Thus in either case two functions m₀,m₁ give dim(C_Γ+t C_Γ)=5 for t=m₁/m₀ nonconstant.

The cyclic-space lemma of D91 applies directly in this function field: a finite-dimensional invariant subspace under nonconstant multiplication would have an eigenvector over the algebraically closed base, which is impossible in a field. Therefore C_Γ is a scalar times span(1,t,t²,t³). Then dim(M_Γ+t M_Γ+t² M_Γ+t³ M_Γ)=d+3. Each of those three successive growth increments is at least one (again no finite-dimensional invariant subspace), so M_Γ+t M_Γ has dimension d+1, and the same cyclic lemma puts M_Γ in span(1,t,…,t^(d−1)) up to a scalar.

In matching linear bases, Γ therefore has rank-one matrices with each entry proportional to t^(i+j), embedded in the full Hankel matrix linear span of dimension d+3. Since its projection spans the whole P rank and its t values are nonconstant, P(P*) is exactly this Hankel linear space. Its only nonzero rank-one matrices are the common geometric progression plus its two endpoint limits: writing x_i y_j with x_i y_{j+1}=x_{i+1}y_j, the all-first-nonzero case forces a common ratio; if the first nonzero entry is not (0,0), the preceding adjacent-degree equality forces all products zero except the last corner. This verifies that **all** physical types, not only Γ, have the same polynomial parameter. Change its projective coordinate to avoid infinity on the finite physical support.

On S, before coordinate scaling, write C=x·Polys≤3 and M=y·Polys≤d−1 with pointwise x,y nonzero. E⊂C M means E⊂xy·Polys≤d+2, so the off-color C·E lies in x²y·Polys≤d+5, of dimension at most d+6. If d=3 this gives ≤9, contradicting dim CE≥10 from D93. If d=4 the only relevant branch is dim CE=10. Scale both A families by 1/x, both B families by 1/y and compensate W, making C and M the matching polynomial families. The off-color C·E is now exactly x·Polys≤9 (the common nonzero vector factor x does not affect the dimension or its t-shift intersections). The quotient output kernel on S is the projection of the full ker W; it is either this 10D space or an 11D space containing it. In this branch dim L=5, so S≥30. The annihilator of K_S+tK_S has dimension at least 30−22+9=17, using x times degrees1–9 in the intersection. Since M⊂E contains degrees0–3, the correct-color comparison of D92 makes its output forms Hankel on the matching 4×4 block (dimension≤11 including the remaining free column), contradiction.

### Apply to the finite alternatives

For d=3, D102 gives at least eleven distinct physical paired types, more than the degree 10 of Segre P³×P²; by a complementary general linear enlargement of P(P*) this forces a positive-dimensional component of X′. The above contradiction thus eliminates the entire 3→1 compression branch.

For d=4, the same analysis eliminates any positive-dimensional X′, but the cardinal threshold is degree20, not10. Thus a surviving ρ3/N=0 rank31 candidate has the 4→2 compression, dim L=5, and the linear Segre intersection is zero-dimensional with between 11 and 20 distinct physical pairs. This is progress, still not a rank32 result.


## Appendix J. Finite paired section: trace count and degree-one restriction

Original local audit checkpoint: `FMM-D106-M245-finite-paired-trace-obstruction.md`. Historical “remaining work” statements refer to that checkpoint only and are superseded by later appendices.

With D92–D105 this gives a **candidate complete proof** that matrix multiplication ⟨4,2,5⟩ has rank 32 over Q, using the existing AlphaEvolve rank-32 witness. The new lower argument works in characteristic zero and passes to an algebraic closure. All dependent reductions should receive independent proof audit before claiming the result.

Assume a 31-term factorization, over an algebraically closed characteristic-zero field. As in D105 vary a physical inner line t generically, using the B inner direction t and A annihilator p(t). The generic ρ=4 case is excluded by D105, dim N=2 by D92, and ρ=3 with dim N=1 by D97. D93 and D103 then leave generic ρ=3,N=0 and the 4→2 compression: a four-dimensional B physical subspace M lies in the five-dimensional one-color input space E, C M=P has dimension 7 and contains E, dim C E=10, and the support S of the B one-color input E has size s≥30. The projective span of paired coordinate forms from C and M is contained in the finite section of Segre P³×P³ by the linear P⁶=P(P*) established in D103.

### Stable paired types and the quotient difference

Fix generic t and let p_i, μ_i, β_i respectively denote the C, M, E evaluation directions on a paired type block i. Equivalently a paired type is specified by the projective pair (p_i,β_i): equality of (p_i,β_i) implies equality of (p_i,μ_i) by restricting to M; conversely equality of (p_i,μ_i) implies equality of E evaluations projectively because E⊂C M. For an explicit normalization choose fixed first A anchor and an M vector nonzero on all of S, then divide both colors' per-term forms by their respective anchor values, compensating W. C and M normalized evaluations are constant within each paired type, and so is E. The characterization by (p_i,β_i) makes the partition independent of how M is chosen. Both first C and E direction fields arise from original linear pencils in t. Thus, after deleting finitely many t, S and the projective equality pattern of the pairs are constant by polynomial minors. No continuity of a preferred compression M is needed.

Write T for the block-constant vectors on S, extended by zero off S, and H for F^31/T. By off-color C E⊂ker W∩T and dim C E=10, the quotient output F^20/W(T) is H modulo a residual kernel of dimension at most one. For every physical a,b both correct-color coefficient vectors produce a⊗b, so their difference in H is in this 0- or 1-dimensional residual kernel. Dually, their difference defines a linear map Δ:H*→A*⊗B* of rank at most one. A component of H* on a type block is the space of linear combinations of its slots with coefficient sum zero. Its image under either correct-color map is obtained by taking the corresponding weighted differences of complementary input forms, multiplied by the constant normalized first-color p_i or second-color β_i.

### At most one multi-slot block lacks a common outer input on either side

For each paired block, the two pencils of original input restrictions on that block (A on its annihilating direction p(t), B on its direction t) both have rank at most one at every generic t. This is simply the definition of the now stable paired directions. The elementary rank-one-pencil classification in D105 applies independently on each side.

Say a block is regular if all its original A forms share one outer A direction and all its original B forms share one outer B direction, allowing arbitrary individual inner directions. If a nonsingleton block is not regular, then one side, say A, lacks a common outer direction. The pencil classification forces its full A forms to be projectively identical; necessarily the common full A form has rank two as a 2×4 array (the rank-one case shares its outer direction). The other side cannot also have identical full forms: if both full A and full B forms were proportional on that block, the block would merge to a single term, giving <31 in contradiction to Yang's known bound. By pencil classification, B therefore has a common *outer* factor with at least two distinct inner slopes. After the anchor normalization all the A forms coincide, so their complementary differences vanish. On the B side, two nonproportional inner linear forms have distinct complementary/selected coefficient ratios in any independent inner basis with selected coefficient nonzero. The local Δ image is therefore nonzero and is precisely the line p_i⊗β_i, coming from the constant selected A direction and the complementary B differences. The argument for the swapped failure is identical. Two distinct paired types have different such rank-one lines (restriction from β_i to M preserves distinction of the pairs), while rank Δ≤1. Thus there is at most one nonregular nonsingleton block. A singleton, regular or not, needs no special treatment.

### Inner trace forces at least eighteen paired types

Contract the two factor slots corresponding to the two-dimensional inner index by the trace pairing in the bilinear tensor identity. The target becomes twice the canonical identity tensor of the 20-dimensional outer A⊗B space, and hence its outer/output flattening has rank 20. The trace of the input dyad of any term is a single matrix in A*⊗B* (of rank possibly two), multiplied by that term's output form. On a regular block all these matrices are in the single outer line p_i⊗β_i. A singleton always contributes at most one dimension. The one exceptional nonsingleton block, if present, contributes at most two: one of its full forms is fixed up to scale, so its two outer coefficient directions span at most a plane, and the other leg has one fixed outer direction. At most one term is outside S. If there are n distinct paired types, the total possible rank in this flattening is at most n+1+(31−s)≤n+2. Therefore n≥18.

### The finite paired section has at most seventeen such points

Let X=Segre(P³×P³)⊂P¹⁵, and L=P⁶ be the fixed paired plane. Since X∩L is finite by D103, choose six linear equations from the linear ideal of L cutting X properly down to a zero-dimensional scheme Z; their common linear zero locus is a P⁹ containing L. For existence, choose generic successive hyperplanes through L; whenever there is a positive-dimensional component none can be contained in L, so the possible hyperplanes containing that component are a proper linear subspace. At each step choose independent equations also avoiding those subspaces. This yields a regular sequence in the Segre homogeneous coordinate ring and a degree-20 scheme (degree of Segre P³×P³ is binomial(6,3)=20). The scheme spans its P⁹ linearly: the Segre is arithmetically Cohen–Macaulay (Künneth and line-bundle cohomology on P³ give H^i(O(k,k))=0 for all integers k and 0<i<6; projective normality follows from the bidegree-(1,1) monomials). Its quotient by the six linear regular equations has depth one and no homogeneous maximal-ideal torsion, so the projective zero scheme imposes no extra degree-one equations. Equivalently the degree-one Hilbert function of Z is exactly 16−6=10.

The three linearly independent hyperplanes of this P⁹ vanishing on L restrict to independent global sections of O_Z(1). Since the n distinct physical points are a reduced subscheme of Z and lie on L, all three sections belong to the kernel of restriction to those points. On the finite scheme Z, a line bundle has section dimension equal to its length 20; restriction to a reduced subscheme of n points is surjective because Z is affine (or by its product of local Artin factors). The kernel therefore has dimension 20−n. Thus 3≤20−n, i.e. n≤17. This contradicts the trace requirement n≥18, and rules out the final generic rank-31 branch.

Known lower baseline: Yang v3, Theorem 2, https://arxiv.org/html/2609.14393v3. Known rank-32 upper witness: AlphaEvolve's exact 2×4×5 construction (permutation-equivalent to 4×2×5), cited as the upper in Yang and archived locally in the project. The claimed new contribution is a one-unit exact **lower** rank improvement, if the full chain D92–D106 passes independent audit; no implication about a generic asymptotic exponent follows.
