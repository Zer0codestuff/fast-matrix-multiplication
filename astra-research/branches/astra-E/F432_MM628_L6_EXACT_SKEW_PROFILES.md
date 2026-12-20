# The last l=6 cases and generic growth at dim P=14

6×2×8 exact, characteristic zero. Assumes the previous elimination of all other l at hypothetical R≤68. Scope: a further restriction on the remaining branch, not yet a rank≥69 proof.

## Generic-pivot growth for four-dimensional V even at P dimension14

Keep fixed the physical U of dimension8 and a generic contracted direction t. For no-zero-divisor D×U→P, a minimal V has dim(DV)=dim V+5. As in F427, nontrivially intersecting minimal spaces have minimal sum. If any minimal dimension≥5 exists it lies in a unique maximal minimal space that also contains every minimal 4-space, and the argument of F427 works. Otherwise maximal minimal 4-spaces are pairwise complementary. If there is only one, its product cannot contain D₀U for a generic D₀. If at least two exist, for each such V choose any complementary minimal 4-space V₂. The products DV,DV₂ sum to P because V and V₂ span U. Since each has dimension9 and dim P=14, their intersection is a 4-space. The subspace D^V={D₀:D₀U⊂DV} satisfies D^V·V₂⊂DV∩DV₂. Nonzero-divisor growth gives dim D^V+4−1≤4 when D^V≠0, so dim D^V≤1.

The algebraic family of these minimal 4-spaces has dimension at most4: choose one such space Vref, and a complement Wref, then all others are graphs of maps Wref→Vref. Two distinct graphs are complementary, so the difference of the maps is invertible. Evaluating at a fixed nonzero vector of Wref gives an injective morphism of this constructible family into Vref, hence dimension at most4. Thus the incidence union of D^V dimensions is at most4+1=5, smaller than dim D=6. Generic reference D₀ avoids it. Consequently the algebraic inequality dim(Σ_i F_i(V))≥dim V−2 holds for all V of dimension≥4 at the generic pivot, even when p=14.

## rho=5 implies exact skew rank 26 and saturation

If l=6, ρ=5 and rank H≤25, use V=U, r=5, dim U=r+3 in the rank-descent lemma of F429. The only needed generic growth at dimension4 is now available from the preceding section, and the same proof excludes the branch (rank threshold 4r+5=25). Yang's upper rank H≤26 at R≤68 thus gives **rank H=26** necessarily for ρ=5. The same saturation can of course occur at ρ=6; ρ=6 with rank H=24 is impossible because surjective F₁ makes the skew annihilator projection to λ₁ injective, and dimension then6 forces all F_i to vanish on the original K=ker F₁ dim2, contrary to F339.

When H=26 the Yang map Φ is onto, since its certified rank d·m+rank H=40+26 equals target dimension l+d·dim(ker W/J)=6+5·12=66. In particular with E=ker(G mod W0), E dim2, its induced restricted map E^5→W0⊕(W0^5/im H) is an isomorphism: the first component is Σ F_i(u_i), the second is [(G(u_i))], up to an irrelevant sign. Thus F(E) spans W0 and couples bijectively to the four-dimensional skew annihilator side.

The remaining chart alternatives are (ρ,rank H)=(5,26), (6,25), (6,26), l=6. This is not a new unconditional lower number. The role of the extra two-column saturation in excluding these cases is still open.
