# D1213 — the one-pole DPS48 residual splits into two literal (border 8, rank 11) tensors

At either single outer infinity in D887, with the other vertices set to
(0,0), and with u = 0,1,2,−2 on the divergent vertex, each of the two
literal eight-slot polar groups has a finite limit. Each such tensor,
when made concise, is 7×4×8 (in the leg order used below), with ordinary
rank exactly 11 over every characteristic-zero extension of Q and
split Laurent border rank exactly 8 over Q and its extensions.
This is sixteen fixed subtensor results, not rank 22 for their sum
and not a rank or border-rank statement for full 4×4 multiplication.

## Finite part and upper bounds

The leading physical first-factor rays of the 16 polar slots form two
disjoint groups of eight. Each slot has a simple pole. Within one group,
normalize its first factor using a nonzero leading coordinate, absorb
that scalar in the second factor, and remove primitive Laurent contents.
The constant term of the original group is then
`T = sum_h j_h ⊗ q_h + a ⊗ M`,
where `a` is the shared first-factor consequent, `j_h` is the first
jet with zero chosen coordinate, and `q_h = b_h ⊗ c_h` are the
principal dyads. The full pole coefficient in this group is zero:
`sum_h q_h=0`. Thus the displayed eight-term Laurent family is a split
border witness for this exact group, and not only for the full residual.

The principal dyads span a 7-space W₀; eliminate any one using their
all-ones relation. This leaves seven ordinary terms for the jet sum.
M has matrix rank 4, so four more suffice. D1209 re-expands the
finite parts and checks that the two group limits sum exactly to all
4096 coefficients of the full canonical residual. Independent
D1210 checks flat ranks 7,4,8: the last also proves the border lower 8.

## Rank lower by quotient saturation and compound rigidity

Let W be the B⊗C matrix subspace obtained by slicing T in its first
factor. Let C₀ span the c_h (dimension 4), and project on C/C₀ by π.
W meets the kernel of π in a 6-space F; this is precisely the span
of the matrix coefficients of the first-factor jets. The single
remaining slice M has rank 4 and its image still has matrix rank 4.
The independence of the a-coordinate from the jets shows that both
subspaces really are present, without presuming the eight jet vectors
are affinely independent (they are not).

1. F contains no nonzero rank-one matrix, over any characteristic-zero
   extension. In the 7 independent principal dyads, D1210 certifies
   that the 21 cross-coordinates of the second compound map have
   rank 20 and the one-dimensional kernel is all ones. The seven
   diagonal square coordinates evaluate to zero since those generators
   themselves have rank one. Thus for `sum x_i q_i` to have rank at
   most one, all `x_i x_j` with i<j must agree. Either at most one x_i
   is nonzero, or all x_i are equal. The only possible projective
   rays are the eight native q_h (including the dependent eighth).
   Exact rank-7 minors after adjoining each ray to F exclude all eight.
2. Suppose T has at most ten products, and let S be the span of their
   opposite rank-one dyads. Since S contains W, `dim ker(π|S)≥6`.
   The image of S is spanned by rank-ones and contains π(M) of matrix
   rank 4, so it has dimension at least 4. Equality is necessary
   throughout, in particular `ker(π|S)=F` and `dim π(S)=4`.
3. Any four rank-one basis elements of π(S) have independent left
   factors and independently right factors: a linear combination has
   matrix rank 4. After changes of bases, the only nonzero rank-one
   image rays are the four diagonal rays. All rank-one generators of
   S with the same nonzero image ray have the same left ray. Choose
   one per image ray and subtract scaled copies from the other
   generators of that class. These differences are rank-at-most-one
   and belong to the kernel; along with generators projecting to
   zero they span the kernel. But F is nonzero and rank-one-free.
   This contradiction proves rank at least 11.

This uses the standard matrix-space interpretation of tensor rank
(Landsberg, *Geometry and Complexity Theory*, §5.1) and a quotient
saturation refinement special to these two circuits. Rank-versus-border
gap examples predate this work; compare Landsberg–Michałek,
[On the geometry of border rank algorithms](https://arxiv.org/abs/1601.08229),
§6. The claimed novelty here is only the exact classification of these
literal DPS polar packets, not a new general gap bound.

## Exact receipts

* D1207 principal packet and rank-one grouping:
  `953784df06e021728eff164e72d482c940d3e58af026278dd66a5d55d1f053dd`.
* D1209 rational jets and exact full residual replay:
  `37dc19d16558e44d2b37797fb80b9274aaed793e30d7dc6548b19b5e8e4aa100`.
* D1210 independent exact FLINT linear checks, pivot rows/columns and
  nonzero determinant pins: `73a4d2680bcdee9c88aa59cf9d753120815c79fea6fd06285761b9ebb599bcac`.

Replacing the two groups independently with exact arithmetic would cost
22 products, not 16. A genuine contraction of the entire residual must
do something genuinely joint, and the independence of the two B-support
spaces does not imply additivity because the A and C spaces are shared.
