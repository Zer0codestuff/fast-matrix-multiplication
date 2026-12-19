# Sharp joint fault-protection cost for recursive Strassen

Let n=2^h and R=7^h. Keep the original R products of the ordinary recursive Strassen formula. Additional products may multiply any two linear forms of the original inputs, and all old and new results may be used jointly. They need not be separately evaluated output projections. Any f measured products can return arbitrary wrong values.

In the fixed bilinear measurement model over characteristic zero, the minimum worst-case number is exactly

    R + 2fn                     for 1 ≤ f ≤ n/2.

The lower bound holds over every field. The same number is attainable over all sufficiently large finite fields. On the all-zero clean transcript, even an adaptive protector needs at least R+fn products when f≤n. A fixed sequence with a certified early exit attains R+fn clean and R+2fn worst in the stated exact range. No lower bound on adaptive worst cases or on a different base multiplication formula is asserted.

For example, the sharp fixed worst case is 65 for 4×4 with two faults, 391 for 8×8 with three faults, and 831,735 for 128×128 with 32 faults. These are counts of bilinear products. None is a new rank record.

## 1. Model and erasures

A product is a rank-one linear measurement P=u⊗v on the abstract bilinear input X, and the intended output is a collection of linear functionals C on X. A decoder sees the possibly corrupted measurement values. For fixed measurements, correction of f errors is equivalent to requiring that every list left by erasing up to 2f measurements still spans every output functional. Necessity follows by choosing an X in the kernel of the surviving measurements with nonzero output, then splitting the at-most-2f differing measurement values between two transcripts. Sufficiency follows because two compatible explanations must differ only on at most 2f measurements.

The abstract model is relevant to ordinary matrix products with noncommuting blocks: any array of bilinear coordinates X_ij can be realized as A_i B_j=X_ij E_00 by taking A_i=E_0,i+1 and B_j=Σ_i X_ij E_i+1,0 in a matrix algebra. This realization does not give a lower bound for a controller allowed extra feedback from raw inputs or additional nonlinear operations not counted as measurements. The claim covers controllers whose corrective feedback comprises the product values. It includes arbitrary joint linear relations among products.

## 2. A selector that survives all tensor powers

Use the order specified in strassen.py. A matrix entry of B is considered here as a test vector in its coefficient space, not an actual scalar multiplication.

- Testing the B12 column of the aggregate bilinear matrix selects products 3 and 6.
- Testing B21 selects products 4 and 7.
- The four corresponding left factors A11, A21−A11, A22, and A12−A22 form a basis.
- Within either selected pair, the two output factors are independent. The pairs are (C12+C22, C22) and (C11+C21, C11), interpreting Cij as output coordinate vectors. The basis determinant and the relevant output minors are units, so these assertions hold over every field.

Take h tensor powers. The n test vectors that choose B12 or B21 at each digit now have disjoint support sets J₁,…,Jₙ, each consisting of n old products. The corresponding n² left factors together form a basis. For every J_j its n output vectors are linearly independent: they are products of independent two-element output families. The original R dyads are independent too, from a unit 7×7 minor in the base and tensor powering.

## 3. Bound arbitrary additional dyads

Suppose a fixed augmentation of t rank-one products has the erasure property for k erased measurements. Choose s=min(n,k) and g=k−s. If fewer than g augmentation products exist, erasing all of them and one old product already violates the property. Otherwise delete any fixed g augmentation products.

Let T be the span of the surviving augmentation dyads and let S be the span of all R original dyads. Write K for the coordinate vectors of T∩S in the independent original dyad basis. From each J_j choose exactly s old products J'_j. Erasing this set in addition to the g augmentation products is allowed. The restriction of K to J'_j must span all s coordinates: reconstructing each output functional from surviving products gives a vector in T∩S with the prescribed missing output coefficients, and those columns of the original output factor are independent.

Now quotient the left coefficient space by all n²−ns left basis vectors selected in the preceding section that were not retained in the J'_j. Test the B column for a fixed J_j. After the quotient, the only nonzero terms in that column of an aggregate from T∩S are the retained s left basis vectors with their freely variable K coordinates. They therefore span all s retained directions for that group. The groups' retained directions together span ns dimensions.

Every column of every matrix in T lies in the span of the left factors of the surviving augmentation dyads, even after this quotient. Hence t−g≥ns, or

    t ≥ (n−1) min(n,k) + k.

For error correction put k=2f. If 2f≤n, this is t≥2fn, without assuming independent checksum recomputation, any particular syndrome code, or any lack of algebraic reuse. More generally the same expression lower-bounds the fixed augmentation.

For the adaptive clean lower bound, fix the all-zero measurement path. It must have the erasure property for k=f, because one X invisible on the surviving measurements could otherwise follow the all-zero path after at most f faults. Applying the same argument gives the clean lower bound; no assumption on which checks the controller would choose off that path is needed.

## Transfer criterion for other formulas

The lower proof applies to any linearly independent old dyad list with the following selector certificate. Choose right coefficient tests whose active old-product sets J_j are pairwise disjoint. The left factors in their union must be linearly independent, and the output factors within each individual J_j must be linearly independent. Then every k-erasure-tolerant augmentation obeys

    t ≥ max over 1≤s≤k of [ k−s + Σ_j min(s, |J_j|) ].

To prove it, erase k−s new products and use the same quotient on the unretained left factors. The maximum is over actual integer s, and unequal group sizes are permitted. These selector certificates compose under tensor products: pair each right test from one formula with each from the other, tensor the left bases and use the product of the output-independent families. The argument can instead start with left tests and lower-bound the span of the surviving right factors.

For an m×n times n×p classical formula, use any one fixed output column and the n B entry tests in that column. The n groups each have m old products, with independent left factors globally and independent output factors inside each group. This proves sharp 2fn augmentation through 2f≤m in the same fixed model, or through 2f≤p after transposition. It also proves sharpness for mixed tensor products of classical formulas and recursive Strassen through 2f≤max(m,p), where m and p now denote the full rectangular outer dimensions. Thus the lower bound is not limited to square powers of two.

## 4. Matching upper construction

Use 2f scalar rank-one output contractions. Each costs n fresh bilinear products. Choose them so every r independent original output columns, for r≤2f, remain independent in any r observed rows. One explicit characteristic-zero construction associates each output direction W to p_W(t)=Σ W_ik t^(i+nk), and chooses check e to evaluate it at t=K^e. Its row weights are K^(ei) and its column weights K^(enk).

For independent p_W's, put them by constant column operations into a basis with distinct leading degrees. In the determinant for distinct evaluation labels e, the increasing pairing between exponents and leading degrees is the unique maximal one. Its coefficient is nonzero. Taking integer K larger than the maximum coefficient 1-norm of the finitely many original determinant polynomials ensures that each required minor remains nonzero. For example K=1+(2f)! B^(2f) suffices for primitive coefficient norm B≥1. Over a finite field the same polynomial argument gives simultaneous existence whenever the field has more elements than the sum of the degrees of the nonzero minors.

A fault in a checked product contributes an auxiliary direction supported on its own check coordinate. On any set of at most 2f augmented fault directions, discard the rows corresponding to its auxiliary directions. The remaining rows determine the main output correction by the rank property. Thus two compatible explanations with at most f faults cannot disagree. The same argument for the first f checks implies that a zero prefix returns the correct answer, including faulty-check cases. This upper bound uses n products per check but is compared against the stronger joint model in the lower bound. Coefficient sizes and searching error supports are not counted.

For arbitrarily large f, a different upper bound preserves the originals using R−1+2f additional measurements over a sufficiently large field. Interpolate the original left and right vectors as polynomial vectors of degree at most R−1 at R distinct nodes, separately. Their product is a polynomial of degree at most 2R−2. Measure it also at R−1+2f fresh nodes, reusing the given R measurements at the old nodes. Two possible degree-bounded polynomials with the same corrupted transcript would agree at at least 2R−1 nodes, so interpolation gives the original data. The fixed worst-case count is consequently bounded above by R+min(2fn,R−1+2f) even when 2f>n.

## 5. Entirely in-span sharing cannot help

In fact the only rank-one matrices in the original dyad span of any recursive Strassen formula are the original dyads up to scaling. This is stronger than independence. It rules out a repair by extra joint parity products lying entirely inside that span: every such product is just a repeat. To correct f errors with only in-span redundancies, each old product requires 2f+1 total copies, so the exact count in that class is (2f+1)R.

For the base span let x_i be the coefficient of product i in an aggregate 4×4 bilinear matrix. If a rank-one aggregate has nonzero B12 coordinate in its right factor, its A12 and A22 rows are zero, forcing every coefficient except x₃ and x₆ to vanish. Their left and right factors are each independent, so at most one remains. If the right B21 coordinate is nonzero, the analogous condition gives only x₄ or x₇. If both right coordinates are zero, x₃=x₄=x₆=x₇=0, leaving x₁,x₂,x₅. In the two remaining columns B11 and B22, the A12 row is (0,x₅) and the A21 row is (x₂,0). Rank one requires at least one of x₂ and x₅ to vanish. A surviving nonzero x₂ or x₅ then forces x₁=0; otherwise only x₁ survives.

For tensor products, if u⊗v belongs to the tensor product of two matrix subspaces, contracting the second pair of input factors shows that the first space contains every product of a left slice of u with a right slice of v. If either slice space has dimension more than one, this gives a projective line of rank-one points over the algebraic closure. The base rank-one locus has no such line. Both left and right first-mode slice spaces must therefore be one dimensional, each factor splits, and the same argument iterates. This proves the claimed locus in every tensor power, even over finite fields by extension to their algebraic closures.

## Reproduce

    python3 -B verify_joint.py
    python3 -B joint_upper_online.py

The symbolic selector uses unit-minor base witnesses. Exact independent coefficient expansion checks n=2,4,8 and the tensor support structure is replayed through n=64. The online upper witness uses noncommuting rational 2×2 blocks, preserves the 49 original 4×4 Strassen products, and actually reaches 65 products while correcting mixed main/check faults. The proof, not sampling, establishes the general bounds.
