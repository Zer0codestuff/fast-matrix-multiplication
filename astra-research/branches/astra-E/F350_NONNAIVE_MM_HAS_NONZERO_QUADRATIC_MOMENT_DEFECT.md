# Non-naive two-column multiplication cannot have vanishing generic quadratic moments

Exact field of characteristic zero (the generic pole argument itself is not restricted to characteristic zero after extension to an infinite algebraic closure). Scope: a new candidate *necessary chart condition*, not a global new rank number.

Let an exact minimal rank-R decomposition of n×2 times 2×m have coefficient columns (u_r,v_r)∈k^n×k^n on the left, right coefficient rows (b_{r,0},b_{r,1})∈(k^m)^*×(k^m)^*, and output vectors W_r. For generic p=(1,t), put λ_r(t)=u_r+t v_r and β_r^⊥(t)=b_{r,1}−t b_{r,0}. For a generic output-row pivot a∈k^n, let D_a(t) be the invertible diagonal with entries a·λ_r(t). In the normalized chart, quadratic moments are the vector-valued maps
```
M_{a,t}(x,y)=Σ_r W_r⊗β_r^⊥(t)
                     (x·λ_r(t))(y·λ_r(t))/(a·λ_r(t)).
```
These are the W-images of pairwise products of normalized diagonal first-column operators on the normalized bottom-input space J (including the fixed D_a factor in J). Those involving the reference coordinate a vanish already by correctness: multiplication of a rank-one left-column input by the perpendicular right-row input is zero.

If the Yang skew map H in a generic chart is surjective onto W0^d (W0=im L), then all these moment maps vanish generically. Indeed, define h_i:W0→out by choosing representatives of W0 in D J/J and applying W times the ith normalized diagonal. This is well-defined because W D J0=0 for representatives differing by J. The operators h_i F_j agree with h_j F_i by commutation of diagonals. Thus for any output covector the tuple of covectors on W0 induced by the h_i is in the left kernel of H. Surjectivity makes them all zero. More generally the dimension of the combined span of the moment images is at most d·dim W0−rank H.

## If all generic moments vanish, R≥2nm

Fix generic t and group coordinates having proportional λ_r(t). Write λ_r=s_r λ_G in each group. As a rational function of the free pivot a, M vanishes. Taking the residue along the distinct hyperplane a·λ_G=0 yields
```
Σ_(r∈G) s_r(t) W_r ⊗ β_r^⊥(t) = 0 .
```
Indeed the other group denominators do not vanish at a generic point of that hyperplane, and choose x,y with nonzero λ_G values. For generic t the group relation is exactly proportionality for all t: the failed proportionality minors in t exclude only finitely many t. Two rank-two pencils u+t v proportional for every t are constant scalar multiples (compare the coefficients of their wedge polynomial, using independence of u,v). A rank-two pencil cannot be grouped with a rank-one constant ray.

Thus, for any group with rank-two left factors, the s_r can be taken constant. The residue identity for all t says Σ s_r W_r ⊗ b_{r,0}=Σ s_r W_r ⊗ b_{r,1}=0, so that entire contribution is zero. Such a group cannot occur in a minimal decomposition.

All remaining groups have rank-one left factors and a common left row direction u_G, with λ_r(t)=(a_r+t c_r)u_G up to the chosen constant normalization. Comparing coefficients in the residue identity gives
```
Σ a_r W_r⊗b_{r,1}=0,   Σ c_r W_r⊗b_{r,0}=0,
M_G=Σ a_r W_r⊗b_{r,0}=Σ c_r W_r⊗b_{r,1}.
```
Therefore the contribution of the group to matrix multiplication is precisely the bilinear map (x_0,x_1),(y_0,y_1) ↦ x_0 M_G(y_0)+x_1 M_G(y_1) after applying its left row direction u_G. Its right-input flattening has rank 2 rank M_G, so at least that many products are spent in the group. When restricting to the first contracted index, the full linear map from k^n⊗k^m to the output is the identity; as a sum of the maps u_G⊗M_G its rank is at most Σ rank M_G. Thus R≥ 2Σ rank M_G ≥ 2nm.

Conclusion: an exact minimal decomposition of rank strictly less than 2nm cannot have H surjective for a generic strongly normalized chart. In the 6×2×8 rank-68 analysis this removes the extreme l=5, rank H=25 case. It does not exclude smaller ranks of H or close a global case beyond the known 68.
