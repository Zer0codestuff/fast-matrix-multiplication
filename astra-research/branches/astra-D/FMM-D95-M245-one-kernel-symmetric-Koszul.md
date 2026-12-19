# New one-common-kernel exclusions from the symmetric Koszul image

Consider hypothetical rank31 scalar ⟨2,4,5⟩ in Yang v3, with ρ=3 and common kernel dim N=1. Write ℓ=dim L=5 or6 as in D93, so rank H≤ℓ+3. This note proves that a certain natural projected symmetric product has image dimension **h≤3**. It does not exclude h=2 or3.

## Symmetric product on a three-dimensional subspace

Let n span N. D90's projected lift X_n:C→U/N, with C the three-dimensional coefficient space for F_1,F_2,F_3, has rank3 because n,σ_1(n),σ_2(n),σ_3(n) are four independent vectors (strong normalization). Thus its image V is a three-space. Identify V with C via X_n. Lift symmetry from diagonal commutativity says F_i(X_n e_j)=F_j(X_n e_i), so the restriction is a surjection
S:Sym² V→L₀⊂L.
Put h=dim L₀, I=ker S⊂Sym² V. The slice tensors can be described by multiplication of linear forms modulo I. Let e∈U/N be a fourth vector outside V and write β_i=F_i(e).

## Exact restricted skew image

Before taking quotient by I, the skew augmentation on V⊗Λ²V maps into Sym²V⊗V by sending a basis wedge and a vector to their signed two placements. Its image is exactly the kernel of multiplication Sym²V⊗V→Sym³V: the elementary differences identify all placements of each cubic monomial. It has dimension 18−10=8. After replacing Sym²V by Sym²V/I, the image of the restricted augmentation is the kernel of induced multiplication
(Sym²V/I)⊗V → Sym³V/(V I).
Indeed the full preimage of V I adds just I⊗V to the full kernel. Therefore its rank H₀ equals 3h−10+dim(V I).

The extension e produces three skew columns. Projected outside L₀ in each of the three outputs, they have rank 2 if the three β̄_i span one dimension, and rank 3 if they span at least two (the scalar skew coefficient kernel is zero in the latter case). Since L is spanned by L₀ plus these β_i, this contribution depends on ℓ−h. These projected dimensions add to the rank H₀ already counted.

- h=5: V I has dimension3 (one nonzero quadric); H₀=8. If ℓ=6, the extension contributes at least2, contradicting H≤9.
- h=4: two independent quadrics yield dim(V I)≥5. Their three-dimensional multiples spaces intersect in dimension at most1: an equality l f=m g of nonzero linear multiples determines the ratio l/m up to scalar because f,g are independent. Hence H₀≥7. If ℓ=5, add2 >8; if ℓ=6, add3 >9.
- h=6: I=0 and H₀=8, with ℓ=6. Addition of the β_i columns modulo restricted image is the span of cubic minors Δ_ij=x_jβ_i−x_iβ_j. If all vanish, the β_i=x_i v for a common linear v by coprimality of the variables, so F_i(e)=F_i(v) for every i, contradicting that U/N has trivial common kernel. If their span had dimension 1, use the polynomial identity x₁Δ₂₃−x₂Δ₁₃+x₃Δ₁₂=0; all would be scalar multiples of one nonzero polynomial, forcing zero coefficients by linear independence of x₁,x₂,x₃. Thus they span at least2, and H≥10 >9.

## The remaining h=5, ℓ=5 is also impossible

Here H₀=8 and Yang gives H≤8, so every cubic minor vanishes modulo V I, i.e. all x_iβ_j=x_jβ_i in the graded algebra R=F[x₁,x₂,x₃]/(q), q a nonzero quadric generating I. Choose independent linear forms x,y whose common projective zero point is outside q=0. After extending x,y to a basis, x is a nonzerodivisor in R (q is not divisible by x), and y is a nonzerodivisor modulo x (q restricted to x=0 has nonzero square term in the third coordinate, hence no factor y). Relations on all linear forms are invariant under this basis change. Reducing x β_y=y β_x modulo x gives β_x=x v for some degree-one v. Since x is a nonzerodivisor, the relations with x then give β_i=x_i v for every i. As above, this gives a nonzero common kernel vector e−v in U/N, contradiction.

This proves h≤3. Moreover the D93 support inequality says ℓ5 implies joint support ≥30, and ℓ6 implies support 31. Subsequent work should exploit the h=2,3 symmetry on a physical tensor and should not call this a proof of rank32.
