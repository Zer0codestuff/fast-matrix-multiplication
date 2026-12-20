# Two further rank-68 Cartan profiles are impossible

Characteristic zero. Conditional elimination for 6×2×8, not a proof of rank≥69. With R≤68 and generic Yang chart, exclude ρ=5 and generic increments (5,1,1,1,0) or (5,1,1,1,1), i.e. l=8 or9 with e₂=1. These were residual F340 cases.

## Uniqueness of a maximal fibre

Let the pointwise product map D×U→P be the original (unnormalized) first column times bottom right input for a fixed generic contracted direction t. Fixing another invertible reference first direction D0 only changes the representative J=D0·U, not P, the physical U, or the image P* in D*⊗U*. Put p=dim P=13+s. For a right ray β use f(β)=dim(P*∩(D*⊗β)). For independent β₁,β₂, their two spaces give independent pieces of the annihilator of D·(ker β₁∩ker β₂) in P*. Nonsingular growth says the latter product has dimension at least 6+6−1=11. So f(β₁)+f(β₂)≤p−11=s+2. If s>0, at most one β can have f(β)=s+1. If it exists it is **independent of the choice of generic reference D0** at fixed t.

## Refined bound on the projected skew operator

Let F_i (i=1,…,5) be the quotient maps U→W0=P/J for a generic D0 and generic remaining left directions. Take F₁ of rank5, S=im F₁ and K=ker F₁ (dim3). From e₂=1, the quotient linear family ̄F_i:U→W0/S has maximum rank1, with image span dimension k=l−5≥3. Every nonzero member therefore has a common row covector φ, and ̄F_i=v_i⊗φ. Their span of output directions has dimension k.

Bounded rank5 also gives F_i(K)⊂S for every i (the coefficient of t of an extended 6×6 minor of F₁+t F_i proves this). Some v_i is nonzero, forcing φ|K=0. Restrict U'=ker φ, dim7. On U' all maps land in S and have maximum rank4: a generic combination outside the zero ̄F locus gains an independent row-output dimension on moving from U' to U, so its restricted rank is ≤4, and closedness gives the same on the whole family. F₁|U' has rank exactly4 and kernel K.

Project the skew map H modulo S in every output row. The rank there is q=10−binom(5−k,2), since a scalar skew array acts on the tuple (v_i), and it vanishes precisely when it kills the k-dimensional rowspace of that tuple. All scalar arrays arise by choosing inputs along a fixed vector with φ(u)=1. Meanwhile the skew map H' for U' already lands in S⁵, so rank H≥q+rank H'. With l=8, k=3 and q=9; with l=9, k=4 and q=10. Yang rank H≤l+20 gives rank H'≤19 in both cases.

## The restricted family cannot still span all five columns of S

Suppose im L'=S (dimension5). Let S₁=im F₁|U' (dimension4); project F_i|U' modulo this image to scalar row covectors θ_i. The skew annihilator in (S*)⁵ has dimension at least 25−19=6; its equations are λ_i F_j|U'=λ_j F_i|U'. Its projection to λ₁ has kernel described by λ_i=c_i θ where θ spans ann(S₁), and c_i θ_j=c_j θ_i for all i,j. Because some θ_j is nonzero, this kernel has dimension 0 if the θ_i span ≥2 and dimension1 otherwise. In the first case dimension≥6 contradicts dim S*=5. In the second case the projection is onto S*. Then all F_i|U' vanish on K by taking λ₁ arbitrary in λ₁ F_i=λ_i F₁. Thus common kernel has dimension≥3 in the original chart, contrary to F339. This leaves dim im L'=4, since F₁|U' has rank4.

## Return to P, varying the reference pivot

The unnormalized P'=D·U' has image of dimension4 in P/J, and consequently dimension≤8+4=12. Nonsingular growth forces dim P'≥6+7−1=12. Equality implies J⊂P', and the physical right ray φ defining U' has maximal fibre dim(P/P')=l−4=s+1. By the first section it is the unique such ray at this t, so its hyperplane U' and its product P' do not depend on the generic reference D0.

The rank/profile hypotheses hold for a dense open set of reference choices at the fixed generic contracted direction t (ranks for tuples of remaining columns can be maximized on an open set). The same P' therefore contains J=D0·U for **every** D0 in that open set. These J span D·U=P because an open set of D0 spans the six-dimensional D. This contradicts dim P'=12<dim P.

The proof uses generic pivots, not a single special chart. It does not exclude other ρ=5 Cartan profiles, or ρ=l=6. One residual ρ=5,e₂=1,l=7 case has weaker bound rank H'≤20 and needs a different argument for im L'=5.
