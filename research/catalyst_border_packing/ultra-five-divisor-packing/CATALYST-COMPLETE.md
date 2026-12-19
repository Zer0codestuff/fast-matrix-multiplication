# Arbitrary tensor catalysts can be replaced by ordinary matrix-product catalysts

Let S and T each be a finite direct sum of **square-slice packets** `MM(a,b,b)`: rectangular left operands are allowed, but each packet's right matrix is square. Assume saturation of the two outside variable modes, so `sum a b` is the same on both sides. Over any field:

> If an arbitrary nonzero three-way tensor C enables the border restriction `S⊗C → T⊗C`, then there is a direct sum D of ordinary rectangular matrix-product tensors that enables the conversion **exactly over the original field**. Neither outside dimension of D exceeds its corresponding dimension of C.

This includes catalysts with unequal outside dimensions, singular slices, and radical commutants. The new proof uses an elementary canonical subspace flag, the established noncommutative rank min–max theorem (identified below), and the [normalized word-algebra lifting argument](CATALYST-WORDS.md). It is not a statement about the third dimension of D, scalar rank, or computational cost of a catalyst.

As an application, every [order-m example](CATALYST-ORDER.md) has the orbit-sum lower bound on both outside dimensions for **arbitrary** border catalysts, with no remaining assumptions. At m=3, ℓ=7 and c=2, each outside dimension must be at least 7, attained by the explicit widths 1,2,4. For c of full order ℓ−1 the exactly optimal outside dimensions are both ℓ(ℓ−1)/2.

## Canonical extrema of a matrix space

Trim unused outside variables and regard C as a space of arrows `A:U→V`. For λ>0, maximize

    f_λ(X,Y)=λ dim X−dim Y

over pairs of linear subspaces `X⊂U, Y⊂V` with `A X⊂Y` for every arrow. Pairwise sums and intersections remain admissible. The objective is modular under these operations, so maximizers are closed under sums and intersections. They have a unique least pair `(X^−,Y^−)` and greatest pair `(X^+,Y^+)` by inclusion. All maximizing pairs have `Y=span(A X)`; otherwise one could shrink Y and improve.

Only finitely many integer dimension pairs occur. At some positive rational λ the least and greatest pairs differ: for sufficiently small λ, concision makes `(0,0)` the unique maximizer, while sufficiently large λ makes `(U,V)` the unique maximizer. The upper envelope of finitely many lines therefore has a corner at some positive rational λ. At such a value, form the nonzero quotient arrow space `Q:X^+/X^−→Y^+/Y^−`. Denote its outside dimensions by u,v. The tied objective values imply `λu=v`. If a quotient subspace X is mapped into Y, lift both subspaces between their endpoints; maximality implies `dim Y≥λ dim X`. Thus Q is concise and has this balanced dimension property.

## A quotient of an arbitrary border catalyst is still a border catalyst

For a packet `MM(a,b,b)⊗C`, the full arrow space consists of the `b×b` matrices of C arrows, each repeated a times on the multiplicity axis. It is normalized by simultaneous changes of multiplicity basis and independent changes of each b-axis basis. The unique least and greatest maximizing pairs are therefore invariant under these basis changes. Over an infinite algebraically closed field, the invertible matrices span the full matrix algebra, so invariance under the two axes forces each endpoint to be a full `K^a⊗K^b` copy of a C endpoint. Its objective value and both endpoint dimensions are multiplied by ab. For independent packets, the endpoint pair splits by packet: each distinct packet's own scalar change of basis preserves the matrix space. Thus the endpoints for S⊗C and T⊗C have the same dimensions, and their maximum objective values agree, by saturation.

Along a border family, the outside maps are generically invertible. Transport the two **full-source** endpoint flags by these maps. The actual tuple, which can use only a subspace of the full source arrow space, still carries the transported X-flags into their corresponding Y-flags. Pass to the limits of these subspaces in projective flag varieties (over the same completed trait, up to a finite extension if needed). The limiting two pairs are admissible for the special target tuple and have the same, maximal, objective value as its canonical extrema. Because their dimensions agree with the least and the greatest target endpoints respectively, uniqueness and the inclusion property force the two limits to be exactly those target endpoints.

The induced quotient tensor specializes accordingly. One can choose free adapted bases for the nested subspaces over the trait, since these flags are direct summands, so the quotient itself has coefficients over the trait. On the generic fiber this tensor is a restriction of S⊗Q, because it came from the full-source quotient. On the special fiber it is T⊗Q. Therefore Q is a catalyst as claimed. This step does not use a particular choice of tensor basis within C.

## From the quotient to an invertible block slice

Choose positive integers e,f with `e u=f v`; form the space of f-by-e matrices of Q arrows. Its source and target dimensions are equal. By the same endpoint invariance under independent block basis changes, its maximal value of `dim X−dim Y` is the maximal value of `e dim X−f dim Y` on Q, which is zero by the balanced dimension property.

Use the standard square-matrix-space **noncommutative rank min–max theorem**: over an algebraically closed field, a matrix space of square size n with no subspace whose image dimension is smaller than its own has an invertible matrix in some finite square block blow-up. This is the full-rank case of the shrunk-subspace characterization of noncommutative rank and its matrix blow-up characterization. References for this imported theorem: Fortin and Reutenauer, *Commutative/noncommutative rank of linear matrices and subspaces of matrices of low rank* (2004); Ivanyos, Qiao and Subrahmanyam, *Non-commutative Edmonds' problem and matrix semi-invariants* (2017). We use the result only over the algebraic closure, not any finite-field bound on the blow-up size.

Consequently, after increasing e,f by the same finite factor, there is an invertible matrix Z in the f-by-e block space `W` of Q. Equivalently `Q⊗MM(1,e,f)` has an invertible slice. Tensoring both sides with an ordinary fixed product preserves the original border restriction.

## Extract an ordinary catalyst and cancel the auxiliary sizes

Form the unital algebra A generated by `Z^(-1) W` on the now square outside space. The generation argument in [CATALYST-WORDS.md](CATALYST-WORDS.md) applies without the equal-outer-multiplicity simplification of the order example: for a source packet i the normalized generic word algebra lies in `Mat_(b_i)(A)` represented a_i times; for a target packet j the special word algebra is `Mat_(v_j)(A)` represented u_j times. Lift the semisimple special factors into the source by the same DVR construction. Writing the sizes of the simple factors of `A/rad A` as `s_h` and their represented primitive ranks as `d_h`, the integer equations are exactly those for a square-slice replacement catalyst with packets `(d_h,s_h,s_h)`.

The algebra A contains both `Mat_e(K)` under the natural source block action and a conjugate of `Mat_f(K)` from the target block action: W is closed under right and left block matrix multiplication, so `Z^(-1)(Z P)=P` and `Z^(-1)(Q Z)` belong to A. These unital inclusions remain unital into every simple factor of its semisimple quotient. A unital representation of `Mat_e(K)` has dimension divisible by e, and likewise for f. Hence each s_h is divisible by both e and f.

Set D to the sum of packets `(d_h,s_h/e,s_h/f)`, with integer dimensions. Its outside dimensions are u,v because `sum d_h s_h=e u=f v`. The two width equations for the square replacement may now be divided by e and f respectively, yielding the same integer transport on the rectangular catalyst D. The [full arbitrary-aspect transport theorem](FULL-TRANSPORT.md) explicitly gives the exact construction. These maps require no scalar extension. This proves the claimed replacement. The sharp order-example bounds follow by applying [the residue-orbit result](CATALYST-ORDER.md) to D.

## Tests

Run `python3 -B catalyst_complete.py | cmp - catalyst_complete.json` and `shasum -a 256 -c CATALYST-COMPLETE.sha256`. The verifier exhausts subspaces of a small mixed-slope catalyst, repeats the calculation after a nontrivial block amplification, and checks a three-by-three alternating slice space. Every original slice of that last space is singular, but it has a specific invertible six-by-six blow-up over characteristics 2, 3 and 7. The square blow-up has three-by-three blocks of size two with upper entries I, E12, E21; elimination reduces invertibility to the commutator of E12 and E21. The verifier checks the inverse and the generated algebra independently.
