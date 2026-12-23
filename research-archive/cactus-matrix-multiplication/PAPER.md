# Cactus and smoothable ranks of rectangular matrix multiplication

This note concerns **actual** finite Segre scheme spans. Cactus rank is the minimum length of a finite scheme in the Segre variety whose scheme-theoretic linear span contains the tensor. Smoothable rank further requires the scheme to be smoothable. We do not study border cactus rank, the closure of the cactus-rank locus. Ordinary tensor rank and geometric border rank are separate.

## 1. Results

For the full tensor M(a,b,t) of an a×b matrix times a b×t matrix, with a,b≥2, t≥1, over every characteristic, the cactus rank satisfies

| Short dimensions {a,b} | Cactus lower bound |
| --- | ---: |
| {2,2} | ceil(7t/2) |
| {2,3} | ceil(24t/5) |
| all other pairs | (a+b)t |

One may maximize over permuting the physical dimensions with the usual cyclic/transpose equivalences and also apply flattening bounds. This gives cactus rank at least 2n² for square matrix multiplication with n≥3. The lower bounds are for arbitrary actual finite Segre schemes, without a smoothability or Gorenstein hypothesis.

The cactus rank, smoothable rank and ordinary rank are all equal to **ceil(7t/2)** for full M(2,2,t), **15** for M(3,2,3), and **20** for M(3,2,4). The matching ordinary upper bounds are classical. We use algebraic-closure ranks by default, but the lower also applies to any base-field scheme and the matching upper uses reduced points over the base field.

Known geometric border upper 13 for full width4, applied blockwise, gives border rank ≤13 floor(t/4)+4(t mod 4). Thus the width-two family has a linear cactus-versus-border gap over every characteristic. Over characteristic zero a known width7/22 upper yields a gap at least (5/14)t−O(1). For width8, actual cactus/smoothable rank is exactly 28 while geometric border rank is already ≤26, not determined here. These are differences between rank notions, not new geometric border bounds.

The proof uses the public rank-two defect argument of Shitov and the skew augmentation of Yang, with two extensions: exact actual-scheme spans admit their required commuting unit lift, and one can impose Yang's skew defects simultaneously for all physical input rows. The stated bounds do not rely on recent stronger ordinary or geometric border-rank claims.

## 2. Finite schemes give commuting lifts with an invertible rank-one physical slice

Work over an algebraically closed K. Put A=Mat_(a×b), V=Mat_(b×t), W=Mat_(a×t) and write M(A0,v)=A0v. A finite Segre subscheme Z⊂P(A*)×P(V*)×P(W) of length r has commutative coordinate algebra R=H⁰(Z,O_Z), dim R=r. In each factor choose one hyperplane avoiding all support points. The resulting product affine chart contains Z, nilpotents included, and trivializes the three restricted O(1) bundles. Section restriction gives linear maps f:A→R, B:V→R, and c:W*→R, with f evaluating to 1 on its chosen trivializing section. Membership of M in the linear span of Z means its functional on ambient O(1,1,1) sections annihilates the kernel of restriction. Hence on the image it is a linear functional which extends to ℓ:R→K, with
    h(A0v) = ℓ(f(A0)B(v)c(h))
for every A0,v,h. This is equivalent to Π D(A0) B(v)=A0v, where D(A0) is multiplication by f(A0), and h(Π(r0))=ℓ(r0 c(h)). The lifts D commute. Conciseness makes B injective and Π surjective: if B(v)=0 all A0v=0; row pickers imply v=0, and the values A0v span W. Neither a nondegenerate ℓ pairing nor smoothability is required.

Each closed residue of f is a nonzero linear functional because of its trivializing section. Rank-one matrices span A, so the finite product of these residue functionals evaluated at pq^T is a nonzero polynomial in p and q. An infinite field supplies a point where it is nonzero. Its rank-one E has unit f(E), since no maximal ideal contains f(E). Transport E to E11 by independent physical basis changes. Specifically if E=L E11 R0^(-1), set D_new(A0)=D(L A0 R0^(-1)), B_new(v)=B(R0 v), Π_new=L^(-1)Π. Equation Π_new D_new(A0)B_new(v)=A0v remains exact, commutation unchanged, and D_new(E11) invertible. No division by 2, no diagonalization, no supposition that A0↦D(A0) is an algebra homomorphism, and no need to normalize an identity slice. Over a finite original field all generic choices occur only after base extension, which preserves scheme length and incidence in the span.

## 3. A simultaneous quotient map for all input rows

Let U⊂V be the matrices with row1 zero, dim U=(b−1)t, and V1 be the first physical input row. Fix E=E11 with invertible D(E) as in §2. Put J=D(E)B(U)⊂ker Π, dim J=(b−1)t, and Q=ker Π/J, q=dim Q=r−(a+b−1)t. Write d=a−1, s=b−1. For i=1,…,d and j=1,…,s, put Y_i=E_{i+1,1}, X_j=E_{1,j+1}. Let φ_j:U→V1 copy input row j+1 into row1. Use the raw defects

    f_i(u)=D(Y_i)B(u),
    g_j(u)=D(X_j)B(u)−D(E)B(φ_j(u)).

They lie in ker Π. Define L:U^d→Q by L(u)=Σ_i f_i(u_i) mod J. Write Alt_d(U) for U-valued matrices with zero diagonal and C_ij=−C_ji, *including in characteristic 2*. Define h_i(C)=Σ_k f_k(C_ik), and H:Alt_d(U)→Q^d with components h_i(C) mod J. Commutativity and zero diagonal give Σ_i D(Y_i) h_i(C)=0 by pair cancellation.

Define a linear map on U^d ⊕ Alt_d(U)^s with values in im L ⊕ (Q^d)^s:

    Φ(u,C_1,…,C_s) = ( L(u), (−g_j(u_i)+h_i(C_j) mod J)_{i,j} ).

We claim ker Φ={0}⊕(ker H)^s. Suppose Φ=0. For a fixed j, multiply the first raw representative by D(X_j), each of the i-th raw representatives for that j by D(Y_i), and sum. The skew terms cancel; the commuting terms D(X_j)D(Y_i)B(u_i) cancel their negatives. Therefore

    D(E) Σ_i D(Y_i) B(φ_j(u_i)) ∈ D(X_j)J + Σ_i D(Y_i)J.

Substitute J=D(E)B(U), commute and cancel the invertible D(E), then apply Π. This gives Σ_i Y_iφ_j(u_i)∈ X_jU because each Y_iU=0. Left summands live in distinct physical output rows i+1, while X_jU is confined to row1. Every summand is zero. Since Y_i is injective on V1, φ_j(u_i)=0 for all i,j, and all u_i=0. The remaining conditions are exactly H(C_j)=0 for each j. The converse is immediate. The proof multiplies raw representatives, not classes in Q; it needs no endomorphism D on Q.

Hence dimension comparison gives

    d s t + s rank H ≤ rank L + d s q.                          (1)

### Skew rank inequality

The estimate 2 rank H ≥ (d−1) rank L used by Yang is characteristic-free with the zero diagonal convention. To see it, for d≥2 consider the map Alt_d(U)^2→(U^d)^{d−1} with i-th row C_{i,:}+C'_{i+1,:}. If these are all zero, then C_{i,i+1}=0 by the zero diagonal of C'. Moving through the equality, skew on C', the corresponding row equality, and skew on C identifies C_ij=C_{i+1,j−1} for i<j−1. Iteration hits adjacent or zero diagonals, giving C=0 and then C'=0 by skew and its rows2..d. The source and target both have dimension d(d−1) dim U; the map is bijective. Apply L to each row to obtain a surjection onto (im L)^{d−1} through two copies of H, proving the estimate. For d=1 the estimate is vacuous. No divide-by-two in the field is used.

Combining with (1), we get d s t ≤ d s q+(1−s(d−1)/2) rank L, as an inequality of integer dimensions. If s(d−1)≥2 this implies q≥t. Up to physical transpose this covers all a,b≥2 except {2,2},{2,3}. For (a,b)=(2,2), d=s=1, rank L≤q gives t≤2q; for (3,2), d=2,s=1 gives 2t≤(5/2)q. Substituting r=(a+b−1)t+q yields exactly the table. At (2,2) there is one input defect and one output defect; the skew pieces vanish, so this is precisely Shitov's quotient injection. There is no assumption of exact multiplication compatibility for lifts of products of physical matrices, only their commutation and one invertible lift.

## 4. Matching upper bounds, illustration, and limits

Ordinary upper ceil(7t/2) follows by decomposing each disjoint pair of width positions with Strassen's seven products and using four products for a last singleton. Hopcroft–Kerr's classical division-free constructions give 15 and 20 for M(3,2,3) and M(3,2,4); equivalently use the known upper for the permuted M(2,3,t). The public Lille triad transcriptions replay all 324 and 576 ordered coefficients, respectively, over the integers using coefficients in {−1,0,+1}. Any literal rank-one decomposition spans an actual reduced scheme, which is already smoothable, so these ordinary upper witnesses give all equalities in §1 in every characteristic. We do not claim new ordinary-rank lower bounds beyond those previously known for these cases.

Alekseev–Smirnov Theorem 1 supplies the all-characteristic width4 geometric border upper13, and the known width7/22 construction in characteristic zero improves the slope. Summing independent physical width chunks gives the geometric border upper bounds asserted in §1. A direct integer illustration: the 13 primitive Segre heads of that first width4 Laurent tape are pairwise distinct, but their leading span has dimension10; appending the target gives dimension11. The corresponding nonzero Smith invariant factors are all units in both matrices. Thus the literal scheme span misses target even though the limit of spans includes it, in every characteristic. The main theorem rules out **every** actual length-13 scheme span at width4, not merely this stencil. For t divisible by four this gives a standard full-MM family with a cactus gap and hence a smoothable-rank gap (wild in the customary smoothable-vs-border sense). It does not show that the target stays outside the closure of the cactus locus, nor that ordinary rank survives closure.

## 5. Primary credit and novelty guard

- Y. Shitov, author-uploaded *Determining the tensor rank of (2,2,m) matrix multiplication with GPT-5.6 Sol*, August 2026, [DOI 10.13140/RG.2.2.29432.61441](https://www.researchgate.net/publication/413758894_Determining_the_tensor_rank_of_2_2_m_matrix_multiplication_with_GPT-56_Sol), §§3–4. His Theorem 2 is the ordinary-rank equality; his Lemma 4 gives exactly the b=2,a=2 defect argument. The new width-two claim is the extension to actual cactus and smoothable ranks, not ordinary rank.
- Yang, *New lower bounds on tensor rank of (n,2,m) matrix multiplication with GPT-6*, [arXiv:2609.14393v3](https://arxiv.org/html/2609.14393v3) §§2,4 Lemmas10–11, has the single-input-row skew construction and its ordinary leading bounds. We apply the same algebraic inequality to actual schemes and use a separate skew matrix for each input row, with the same u tuple in each. We do not transfer the stronger ordinary additive or strict bounds of Yang or [Tsyganov–Parkina–Samsonov–Rakhuba](https://arxiv.org/html/2609.22054v1), which use diagonal support normalization not automatic for nilpotent Artin lifts.
- J.E. Hopcroft and L.R. Kerr, [10.1137/0120004](https://doi.org/10.1137/0120004), ordinary upper bounds; public integer witnesses at [Lille 2×3×3](https://fmm.univ-lille.fr/2x3x3.html) and [Lille 2×3×4](https://fmm.univ-lille.fr/2x3x4.html). Alekseev–Smirnov, [10.4213/spm47](https://www.mathnet.ru/eng/spm47), Theorem 1, width4 Laurent upper. See also [Conner–Harper–Landsberg](https://arxiv.org/abs/1911.07981) for known small-width geometric border bounds and their separate open spectrum.
- Koiran's [commuting extensions](https://arxiv.org/abs/2006.02374) characterize ordinary rank with *diagonalizable* extensions and establish the neighboring framework. General Hankel/Artin interpretations of cactus rank already exist, e.g. [arXiv:2606.30600](https://arxiv.org/abs/2606.30600) in a symmetric setting. [Landsberg–Michałek](https://arxiv.org/abs/1601.08229) separates open areoles/actual smoothable-scheme spans from limiting spans; general wild tensors are not new here. [Landsberg–Teitler](https://arxiv.org/abs/0901.0487) and [Derksen–Teitler](https://arxiv.org/abs/1409.0061) give symmetric rank or invariant-form bounds, not an actual trilinear Segre cactus computation for these MM formats.
- Square comparison: the classical Landsberg–Michałek geometric border bound 2n²−ceil(log₂ n)−1 gives a comparable lower bound for smoothable rank, **not** for arbitrary actual cactus rank. Actual cactus rank and geometric border rank are incomparable in general; smoothable rank is at least both. Closing the cactus-rank locus gives border cactus rank, which is at most geometric border rank. The recent [November 24 2026 nine-fourths preprint](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026) claims geometric border rank ≥n^(9/4). If accepted, this implies a stronger **smoothable-rank** lower bound for n>16 than the 2n² bound here, but does not by itself imply an actual cactus-rank lower bound. Our elementary actual-scheme bound is unconditional and does not rely on that preprint. Its stated rectangular geometric-border consequence max(ab,bt,ta,(abt)^(3/4)) is only 2t for sufficiently large t in the width-two family and does not determine the exact actual scheme rank. A bounded targeted primary search found no matching exact actual-scheme cactus/smoothable theorem for the family above; this is not an absolute priority assertion.
