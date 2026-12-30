# Five tensor constructions in Lean 4

This project formalizes five results from [fast-matrix-multiplication at b0c90cade](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/b0c90cade92b72e3e6dcbb4400928115bd5d7e65/results). The two minimum theorems below hold over every field.

* [`Tapes.Laurent.exactTensor`](Tapes/Literal.lean) gives both geometric and Laurent border ranks of rectangular matrix multiplication. They equal **3n + 1** for widths 1 through 7 and **3n − 1** for widths 1 through 4 with the first left entry deleted.
* [`Tapes.Cycle.minimum`](Tapes/Minimality.lean) gives **4** as the least tensor rank of a nonzero catalyst for the exact binary crossing, allowing arbitrary finite register sizes.

## Verify

Use elan with the included Lean 4.38.0-rc2 toolchain and the locked mathlib revision. From this directory run

```sh
lake exe cache get
bash verify.sh
```

With a populated dependency cache, only the second command is needed. The proofs use no external certificate files, Python scripts or network access once dependencies are available. [Audit.lean](Audit.lean) checks the public signatures, rejects three corrupted certificates and instantiates the lower bounds at widths 4, 6 and 7. [verify.sh](verify.sh) treats build warnings as errors and checks 90 named declarations against the allowed set of `propext`, `Classical.choice` and `Quot.sound`. The finite computations use kernel reduction.

For a fresh kernel replay, run `bash verify.sh --replay`. This also exports the audited declarations and their dependencies with `leanexport`, then runs `leanchecker` and `leanchecker-paranoid` on that export. The temporary export is removed on exit.

## Statements and scope

### Two disjoint W tensors

[Source](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/b0c90cade92b72e3e6dcbb4400928115bd5d7e65/results/nonspectral-w-direct-sum-border-subrank/README.md) · [Three legs](Tapes/Triangles.lean) · [All orders](Tapes/Higher.lean)

`Tapes.Triangles.allOrders` proves that the ordinary subrank and complex Euclidean border subrank of two disjoint copies of the W tensor both equal two at every order at least three. The index type J labels the legs after the first two. Every leg has arbitrary separate base and excited images for the two summands.

For three output labels, choose a unit annihilator for each pair of base images. Pairwise contractions vanish. The three remaining matrices obey the division-free determinant identity `strip`, proved by polynomial expansion. The locus of tensors and unit annihilators satisfying these constraints is closed. Compactness of the three spheres makes its projection closed. On the size-three diagonal the annihilator supports must be disjoint, and the determinant identity then forces a product of three nonzero entries to vanish. Truncation excludes every larger diagonal. Testing the remaining legs on a common label reduces higher orders to the three-leg case.

This proves the two-copy case. The general upper bound for arbitrary numbers of summands and the equivalence of Euclidean and Zariski closures are outside this statement.

### Signed crossing

[Source](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/b0c90cade92b72e3e6dcbb4400928115bd5d7e65/results/crossed-ternary-exact-all-ring/README.md) · [Proof](Tapes/Crossing.lean)

`Tapes.Crossing.family` constructs four local coefficient arrays on the cycle that produce the opposite pairings exactly over every commutative ring for widths 3^k s². The proof checks the signed ternary tape, constructs square-width routing and proves closure under products and relabeling. It does not formalize the separate cactus routing theorem or nonnegativity obstruction.

### Returned tensor

[Source](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/b0c90cade92b72e3e6dcbb4400928115bd5d7e65/results/crossed-binary-sharp-catalyst-rank/README.md) · [Proof](Tapes/Return.lean)

`Tapes.Return.exchange` proves the site-local identity over any commutative ring. The same tagged tensor appears before and after the crossing. An adjacent flattening contains an identity minor indexed by the two tags and the chosen alphabet. `rankLower` and `rankUpper` give rank twice the alphabet size for this particular tensor over any field. `binary` specializes to rank four. [Minimality.lean](Tapes/Minimality.lean) proves `Tapes.Cycle.minimum`. Among all nonzero finite four-register tensors returned exactly by the binary crossing, the least scalar tensor rank is four over every field. The independent index types can have different cardinalities. [Coordinates.lean](Tapes/Coordinates.lean) defines the four unrestricted local charts and contracts the same input tensor back to the same output tensor. [Registers.lean](Tapes/Registers.lean) embeds the four coordinate spaces into a single space, and the proof extends a hypothetical smaller return to the algebraic closure.

* [Path.lean](Tapes/Path.lean) and [Scalar.lean](Tapes/Scalar.lean) exclude any one-dimensional site. A singular member of a binary matrix pencil splits the path. Rank-nullity removes the null spaces of the two remaining boundary maps. This also excludes an unassisted crossing.
* [Cut.lean](Tapes/Cut.lean) proves reconstruction from the inverse of each saturated adjacent cut. [Distinct.lean](Tapes/Distinct.lean) moves the exchange of two projected labels through three adjacent swaps. The middle products span the entire two-by-two matrix space, so two projections isolate one source term.
* [Propagation.lean](Tapes/Propagation.lean) and [Small.lean](Tapes/Small.lean) treat two terms and singleton labels. [Quota.lean](Tapes/Quota.lean), [Halves.lean](Tapes/Halves.lean) and [Opposite.lean](Tapes/Opposite.lean) bound the contribution of each raw term by factoring matrices on exposed edges. [Replace.lean](Tapes/Replace.lean), [Shear.lean](Tapes/Shear.lean) and [Doubles.lean](Tapes/Doubles.lean) change the presentation of a repeated singleton by two elementary operations that preserve every return coefficient. [Classification.lean](Tapes/Classification.lean) exhausts all presentations with at most three terms.

[Marginals.lean](Tapes/Marginals.lean) proves `Tapes.Cycle.allMarginals` over every field. Each of the four matrices obtained by separating one site from the other three has rank at least two, regardless of the total tensor rank. A rank-one matrix would factor out a single vector at that site. Cyclic rotation lets the same argument cover all four sites.

The minimum concerns exact site-local linear maps with an uncorrelated returned tensor. It gives no obstruction to approximate or correlated returns.

### Gram product tape

[Source](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/b0c90cade92b72e3e6dcbb4400928115bd5d7e65/results/signed-complex-gram-sixteen/README.md) · [Proof](Tapes/Gram.lean)

`Tapes.Gram.blocks` verifies the split metric in characteristic zero. `ordinaryBlocks` gives the ordinary transpose Gram identity whenever the field contains a square root of minus one. For each matrix entry the two row variables are independent and the common inner dimension is any finite type. The reversed packet reads the transposed entries of the same products. The diagonal and the six unordered edges cover all output entries by transpose. `budget` checks the 16 general and 40 Gram product indices. The integral Walsh formulas scale the input forms by four and the final edge decoder by 3072. No positive real or conjugate-transpose identity is claimed.

### Rectangular multiplication through width seven

[Source](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/b0c90cade92b72e3e6dcbb4400928115bd5d7e65/results/short-rectangular-all-fields/README.md) · [Data](Tapes/Widths.lean) · [Checker](Tapes/Laurent.lean) · [Joins](Tapes/Joins.lean) · [Curve](Tapes/Curve.lean) · [Border bound](Tapes/Border.lean)

The product takes a 2 × n matrix and an n × 2 matrix. [Literal.lean](Tapes/Literal.lean) defines `tensor` directly by its row, shared-index and column equalities. With the mask enabled the left input type excludes coordinate (0,0). The theorem `exactTensor` proves both minima in this representation. [Exact.lean](Tapes/Exact.lean) gives `exactRanks` for the same tensor with a zero slice at the deleted coordinate.

**Upper bounds.** `certified` supplies signed tapes with 3n + 1 or 3n − 1 products. The checker counts every signed contribution, checks that the raw degrees are at least −4 and verifies a permutation of the expanded coordinate words through degree zero. [LaurentRank.lean](Tapes/LaurentRank.lean) converts this permutation into an identity in the Laurent polynomial ring over the base field. In the definition of `laurentLE` every coefficient function may be an arbitrary Laurent polynomial. Its product sum must equal an ordinary polynomial tensor whose value at zero is the target. No pole or sparsity bound enters the minimum. Scalar extension to an infinite field and evaluation away from zero give the geometric upper bound.

**Lower bounds.** [Lower.lean](Tapes/Lower.lean) excludes a geometric border decomposition with 3n products for the full tensor. Here `borderLE` tests all polynomial equations that vanish on sums of at most the specified number of simple tensors. The geometric statement uses the algebraic closure. Adding two products restores the deleted entry, so the masked lower bound follows. The proof uses finite-dimensional linear algebra and polynomial specialization throughout.

1. [Places.lean](Tapes/Places.lean) turns the vanishing condition into a specialization of the generic product sum over a valuation ring. [Reduction.lean](Tapes/Reduction.lean) preserves dimensions by pivot elimination. [Fixed.lean](Tapes/Fixed.lean) chooses one diagonal scaling for both orientations in every degree up to 64.
2. The quotient has a grid for each width index. In degree d each grid has (d + 4)(d + 1) cells. [Shadows.lean](Tapes/Shadows.lean) and [Fixed.lean](Tapes/Fixed.lean) force at least n(d + 1)(d + 2)/2 marked cells. [Bands.lean](Tapes/Bands.lean) uses orthogonal matrix pencils to separate the two sets of occupied width indices. At degree 64 each side occupies exactly half of them, excluding odd n.
3. [Windows.lean](Tapes/Windows.lean) relates complementary minors. [Primitive.lean](Tapes/Primitive.lean), [MirrorMinor.lean](Tapes/MirrorMinor.lean) and [Common.lean](Tapes/Common.lean) preserve a common polynomial divisor of degree n through reduction. Its four root multiplicities bound the missing boundary strips on both sides. [Areas.lean](Tapes/Areas.lean) and [Exceptional.lean](Tapes/Exceptional.lean) leave only n = 6, with two full grids and a shifted rectangle starting in degree 3.
4. [ExactPiece.lean](Tapes/ExactPiece.lean) rules out extra relations in the limit. [Spanning.lean](Tapes/Spanning.lean) lifts the marked cells to bases in degrees 2, 3 and 4. Generation forces a nonzero coefficient into the shifted rectangle. [OffDiagonal.lean](Tapes/OffDiagonal.lean) normalizes these coefficients together. Commutativity then gives the equations in [Squares.lean](Tapes/Squares.lean). Five successive translates of a four-coordinate row must vanish by [Chain.lean](Tapes/Chain.lean). [Matching.lean](Tapes/Matching.lean) derives the contradiction.

These are border ranks in the stated width ranges. The proof makes no claim about ordinary bilinear rank, larger widths, the matrix multiplication exponent or equivalence to a rational family.

The two alternative width-seven certificates are credited to [@legallydav1dpro on X](https://x.com/legallydav1dpro). `widthsSeven` checks the original 224 coefficients and 804 triples, the sparse 168 and 292, and the alternative 224 and 732. `allJoins` checks all 16 ordered joins in each of the three banks. The audit rejects a wrong offset, a removed product and a sign change preserving both counts.
