# Local normal-matrix restrictions when the output moment rank is 3 or 4

6×2×8 exact over Q, hypothetical R≤68. Use F415/F416 (vector output rank≥3, generic scalar Hessian rank exactly5 on the five projective pivot directions). In h=26,l=6 the output moment rank e is at most4. This note gives a structural restriction on the Grassmannian-normal maps, not an exclusion of e=3 or4.

Fix generic t and a, use projective pivot tangent X of dimension5, moment output V of dimension e, and the Hessian H:V*→Sym²X*⊗U*. H is injective by definition of the output span. For a normal covector η in (W/V)* let Nη:X→V* be the test differential of V (as in F410). Third-derivative symmetry gives

  Nη(x) H(z,u,y) = Nη(z) H(x,u,y).

For any one N with image J⊂V*, the joint left support R of the Hessians H(J) equals the rowspace of N. One inclusion follows by taking x in ker N in the displayed equation. Conversely if all H(J) vanish whenever x is outside their common support (x in its annihilator), then N(x) pairs to zero against all moment values by symmetry; these span V, so N(x)=0. Thus the normal support is intrinsic to its image. A normal of rank e would force every scalar Hessian to have rank≤e≤4, impossible.

## e=3

Two rank-two normals with distinct image planes have together images spanning V*, and their two left row spaces span dimension at most four, contradiction. Thus if rank-two normals exist, all share one image plane J and its intrinsic row support R (dim2). Lower-rank normals lie in the same image and row support by taking a generic linear combination with a fixed rank-two one, then subtracting. Hence the Grassmannian differential has rank at most two and a common internal kernel line.

## e=4: two distinct rank-three images are impossible

Suppose two rank-three normals have different image hyperplanes J₁,J₂. Their intrinsic row supports R₁,R₂ must span X*, since the H(J_i) together give every scalar Hessian and full rank5 occurs. Thus their row supports meet in dimension1. The two matrices form a 4×5 pencil of normal rank3, with combined image all four and no common right kernel (since combined rowspace all five). The Kronecker canonical form of a rectangular pencil (e.g. [De Terán–Dopico, normal rank and minimal indices](https://epubs.siam.org/doi/abs/10.1137/060662538)) has two right and one left minimal index and no zero minimal indices. Their sum cannot exceed the normal rank three. So all three are index1 and there is no regular block. In bases, for generic s the test takes the form

  N(s)=j(s)⊗α + λ₁⊗r₁(s) + λ₂⊗r₂(s),

where j(s) sweeps a two-dimensional space complementary to span(λ₁,λ₂), the intrinsic row supports are span(α,r₁(s),r₂(s)), and the two varying r_i each sweep an independent two-dimensional block modulo α. Thus H(λ_i)=α² b_i(y) by intersecting the intrinsic row supports across s. Taking x∈ker α and z with α(z)=1 in the symmetry relation gives

  H(j(s))(x,u,y)=α(u)·[r₁(s)(x)b₁(y)+r₂(s)(x)b₂(y)].

For each s and each y, the Hessian H(j(s)) is therefore divisible by the covector α as a quadratic form, since it vanishes on (ker α)×(ker α). The j(s) span their complementary two-space, and H(λ_i) also have this same factor. All scalar Hessians are now divisible by α and have rank≤2, contradiction.

Therefore if any rank-three normal exists at e=4, all such normals share one image 3-space J and the same intrinsic rowspace of dimension3. Lower-rank normals again share their containment by a generic linear combination/subtraction. The Grassmannian differential then has rank at most three and a common internal kernel line. The case of upper rank at most two and the higher geometry of a moving common kernel are not treated here.
