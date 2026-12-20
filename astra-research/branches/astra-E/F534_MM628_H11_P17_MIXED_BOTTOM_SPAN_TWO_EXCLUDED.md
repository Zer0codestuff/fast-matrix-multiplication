# The mixed span-two bottom at h=11,p_Z=17 is impossible at rank 69

Conditional exact rational ⟨6,2,8⟩ at hypothetical R69. This closes the last bottom-span-two type left in F530/F533; the other h11,p_Z17 charts with bottom span≥3 remain. No global rank70 claim.

Take the mixed F530 form
    F(y) = [ φ(y) I + q(y) vv^T + c(v θ(y)^T+θ(y) v^T) ; θ(y)^T ],
with c≠0 and bottom span Θ dim2 not containing v. The top on ker θ is nonscalar, so φ,q and the two components of θ are four independent controls. Consequently the common extended kernel N of F has dimension h−4=7, and N∩J has dimension at least four.

For n∈N, multiplication by any tangent diagonal d sends n into Z. Write A_n(d)=F(d n) and its coefficients as α(d), b(d), τ(d)∈Θ. Actual diagonal commutation gives A_n(d)d'=A_n(d')d. The bottom row says τ(d)·d'=τ(d')·d. Subtracting the top rows using this identity gives
    α(d)d'−α(d')d
      + v( b(d)(v·d')−b(d')(v·d) )
      + c( τ(d)(v·d')−τ(d')(v·d) ) = 0.
Here the dot product is the same normalized nondegenerate pairing on the five tangent directions, and no division by v·v is taken.

On d,d'∈v^⊥, the last two brackets vanish, forcing α=0 on the 4-space v^⊥. Write α(d)=k(v·d). Comparing d∈v^⊥ with a d' for which v·d'≠0 gives k d∈span(v,Θ) for all such d. Its dimension is three, so k=0. Now the two last brackets separately vanish because v∉Θ. Therefore τ(d)=(v·d)τ0 and b(d)=b0(v·d). Bottom symmetry forces τ0 proportional to v, so τ0=0. Thus A_n vanishes on all v^⊥ for each n, including any isotropic choice of v.

Consequently N is preserved by the five left directions spanned by the pivot and v^⊥. Their physical product with N∩J must have dimension≥5+4−1=8, contradicting dim N=7. This removes the only remaining span-two bottom case. For larger bottom dimensions the indicated linear proof still yields a useful necessary condition: if v∉Θ and span(v,Θ) does not contain v^⊥, it gives the same invariance, but physical growth is weaker since dim N decreases. No such larger case is excluded here.
