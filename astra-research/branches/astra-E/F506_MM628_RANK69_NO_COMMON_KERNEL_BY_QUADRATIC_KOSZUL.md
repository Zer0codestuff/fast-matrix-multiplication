# No generic common quotient kernel at hypothetical exact rank 69

This excludes one class of rank-69 schemes for ⟨6,2,8⟩ over characteristic zero. It does **not** exclude a general rank-69 scheme or prove rank70. The argument uses F500/F505 equality and the elementary skew augmentation (Yang §4).

Let `K=ker W`, `P=D·B_perp`, with physical left six-space D and physical right eight-space U. A nonzero generic common quotient-kernel vector gives the injection ν:D→U of F500 with β_i(ν(x))=κ_i λ_i(x). The derivative rank is 21, so for `R=69` the quadratic evaluation `q ↦ (κ_i q(λ_i))_i` identifies `Sym² D` with `K=P`. All κ_i are nonzero: otherwise coordinate i vanishes on K, leaving a nonzero output covector with scalar slice of rank at most one, impossible. Even this last fact is not needed for the restricted skew calculation; only the full dimension 21 of the weighted quadratic evaluation is needed.

Choose a generic pivot `a∈D` with all λ_i(a) nonzero and split `D=ka⊕V`, `dim V=5`. The physical reference J=f_a(U)⊂P has dimension 8, since a has invertible diagonal and B_perp is injective. For each x∈D, `f_a(ν(x))` corresponds exactly to the formal product `a x`, so J contains `aD`. Write `E` for the image of J in `Sym²D/aD=Sym²V`. Then `dim E=8−6=2`, and `P/J=Sym²V/E`.

For b,x∈V the quotient map F_b taken on the right input ν(x) is `[b x]`. Consequently the image of the Yang skew map H contains the projection to `V⊗(Sym²V/E)` of

    H_V : Λ² V ⊗ V → V ⊗ Sym² V,
    (b ∧ c) ⊗ x ↦ b ⊗ (c x) − c ⊗ (b x).

The image is exactly the kernel of ordinary multiplication to Sym³ V: in any degree-three monomial fibre the terms are the possible designated first letters and the displayed differences span the zero-sum subspace. Thus its dimension is `5·15−35=40`. Its kernel under the stated projection is `(V⊗E) ∩ ker(multiply)`. For a basis p,q of E this is the space of linear syzygies `L p + M q=0`. With `g=gcd(p,q)`, the independent quadrics have `deg g≤1`. If `deg g=0`, there is no nonzero linear syzygy by coprimality. If `deg g=1`, every such pair is a scalar multiple of `(q/g,−p/g)`. Therefore `rank H≥39`.

For clarity the comparison at R69 increases by five (not by one) from R68: at h=8, the Yang comparison has lower rank `40+rank H` and target dimension `l+5(dim K−8)`. This is the same proof as F444 with no extended inputs and the actual `dim K` used in the target. Here l=13 and dim K=21, so `rank H≤13+5·13−40=38`. Contradiction.

Thus any exact rank-69 scheme must have **zero generic common quotient kernel**. This criterion applies equally with rational or other characteristic-zero coefficients. It puts a hard restriction on the next rank-69 search but does not close its zero-common-kernel charts. By working over the generic inner-direction function field no claim is needed at isolated nongeneric inner slices.
