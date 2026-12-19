# One-sided symmetry without any permutation of products

This strengthens the single-generator result in README.md. One need not
transform the second input forms, match the products, or even require the
linear operator to be invertible.

Group the terms of a bilinear algorithm by their projective **output**
line w. Choose an output vector representing w, and let S_w be the span
of the *first-input* linear forms in that group, viewed as coefficient
vectors in E=(K^n)^m. Absorb the scalar weights into the second-input
forms. Let D be any linear endomorphism of the n inner coefficients, acting
on all m rows. Assume only

    D S_w ⊆ S_w for every output line w.

If desired, it suffices to take the intrinsic S_w equal to the column
space of the aggregated bilinear matrix for w, or to take any larger
stable space and charge its dimension. No assertion concerning the
second-input forms or actual permutations of the grouped gates is needed.

**One-sided Jordan bound.** Over an algebraically closed field, let b_ζ,h
count the Jordan blocks of D at ζ of size ≥h. Then

    Σ_w dim S_w  ≥  Σ_ζ Σ_{h : b_ζ,h>0} R(m,b(ζ,h),p).

Here b(ζ,h)=b_ζ,h and R(m,b,p) denotes ordinary three-argument tensor rank. When the displayed stable spaces are the spans of the
actual gates, or the column spaces of the aggregated bilinear matrices,
the left side is no larger than their number of products. For an
unsplit field, work over its algebraic closure for the lower bound.
The analogous assertion for border rank applies to limits of algorithms
satisfying the condition with the given budget.

**Proof.** Each stable S_w splits as a direct sum over ζ, since the
primary projectors are polynomials in D. Work in a single primary
component, with t=D−ζI; represent a Jordan block of length ℓ as K[t]/t^ℓ.
For every h take the projection π_h which reads the constant coefficient
in each block with ℓ≥h and discards the shorter blocks, independently
in each of the m rows. Multiplying by t^{h−1} identifies these constants
with the image of t^{h−1}s in t^{h−1}E / t^h E. Stability gives

    rank(π_h | S) ≤ dim(S∩t^{h−1}E) − dim(S∩t^h E).

Sum over h; the right hand side telescopes to dim S. To apply π_h
as a tensor specialization, on the second input pick one dual vector per
long block pairing to 1 with the first-input specialization in that block
and 0 with the others; set other coordinates to zero. The multiplication
tensor restricts **exactly** to MM(m,b_ζ,h,p). In the bundle with output
w and projected first-input span π_h S_w, combine terms in a basis of that
span. Its contribution uses at most dim π_h S_w products regardless of
the second-input factors. Sum across w, h and ζ to get the claimed result.
The border assertion follows by taking the finite union over allocations
of the dimension budget to closed border-rank loci for the fixed linear
specializations, as in the main theorem. No limiting output-line
partition or limiting stable subspaces have to be chosen.

In particular, for a cyclic D (one Jordan block at each eigenvalue),
mnp is a lower bound. If D is a coordinate rotation this is exact, with
the naive algorithm attaining it provided S_w are grouped by output:
each coordinate output uses first-input forms supported on its whole
input row, stable under rotation.

**No exact-symmetry assumption needed for a defect bound.** For an arbitrary
algorithm take S_w to be its first-input spans and enlarge each to
S'_w=K[D]S_w. These stable spaces still contain every original first-input
form. Therefore Σ_w(dim S'_w−dim S_w) ≥ mnp−r for cyclic D, where r is the
original number of multiplications. This is a linear-subspace symmetry
deficit, not an unrestricted lower bound on r.

## A quick obstruction for any putative 313-product algorithm

The degree d of the minimal polynomial of D equals the number of nonempty
Jordan columns, Σ_ζ max ℓ at ζ, while the sum of b_ζ,h is n. The elementary
bound R(m,b,p)≥mp+b−1 (also for border rank) therefore gives

    r ≥ (mp−1)d + n.

To see the elementary inequality, contract the output of MM(m,b,p) with
any nonzero matrix of coefficients Z. The resulting bilinear matrix is
b copies of Z, so its rank is at least b. In an r-term decomposition,
annihilate mp−1 independent output forms with one nonzero functional.
The other at most r−mp+1 terms must yield matrix rank ≥b. If there are
too few independent outputs the decomposition does not span the output.
For border rank the existence of a nonzero contracting functional with
rank ≤r−mp+1 is a closed incidence condition (project on the proper
space of functional lines); output flattening rank at least mp holds
near the target. Equivalently, if the outputs do not span, a nonzero
functional annihilates all of them.

For (m,n,p)=(7,7,9), any stable first-input/output-bundle operator has
minimal-polynomial degree ≤4; for cyclically reoriented (7,9,7), ≤6.
Thus even a 5-cycle on a seven-dimensional index, or a 7-cycle on the
nine-dimensional one, rules out 313 in every characteristic. This does
not assume the unknown algorithm is related to the current local witness.
Over all coordinate permutations, the degree test alone rules out 2,988
of 5,040 permutations on each 7-axis and 179,856 of 362,880 on the 9-axis.
A permutation not excluded by this test is **not** known to be feasible.

For the actual ternary witness, even this much weaker invariance is
impossible for a nonscalar D (including singular D), over **every** field.
For each axis there are output lines unique even by binary support; its
first-input span is a single matrix line K·U. If it is invariant then
U D=λ U for some λ. Coordinate-unit rows among these U force every row
of D to vanish off diagonal. Rows using two column indices then force
the corresponding diagonal entries equal. In all three axes these links
connect all coordinates. This proof uses neither the second-input forms
nor distinctness of +1 and −1. A direct standard-library verifier supplies
the actual term indices witnessing these constraints.
