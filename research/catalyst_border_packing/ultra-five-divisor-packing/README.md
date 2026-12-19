# Border obstructions from a common divisor of slice minors

One `MM(6,6,6)` tensor cannot produce two independent `MM(4,4,4)` tensors, even by a **border restriction** over an algebraically closed field of any characteristic. One copy fits by cropping, so the exact and border batch capacities at this pair of sizes are both one. All ordinary slice-rank intervals and both elementary rank-locus dimension comparisons pass here. No rank-one-preserving hypothesis is imposed. The result is about one fixed source tensor. It is not a scalar-product bound, an obstruction after arbitrary tensor powers, or an asymptotic-exponent result. No literature priority is claimed.

The same argument gives a complete answer on one family: when two relevant axes of every target have the same aspect ratio as the source, and the other two variable-space dimensions are saturated, a border packing exists **if and only if** an explicit block-repetition packing exists. The exact divisibility criterion and construction are given below.

## The 6-to-4 example

For a fixed matrix `Y` in one mode of `MM(6,6,6)`, the other two modes are paired by six diagonal copies of `Y`, up to index permutations. In a linear restriction to the space of two four-by-four matrices, the slice becomes

    M(X,Z) = L (I_6 ⊗ Y(X,Z)) R,

where `Y` is a six-by-six matrix of homogeneous linear forms and the other two maps are constant. The target uses 32 rows and 32 columns. Every nonzero 32-minor of the uncompressed 36-by-36 matrix contains at least two copies of the six-by-six determinant: in a block diagonal minor the row and column counts must agree in each block, and six blocks with at most five entries per block cannot reach 32. Cauchy–Binet gives the same divisibility for `det M`. Thus the determinant is either identically zero or divisible by the square of a homogeneous polynomial of degree six.

This condition is closed in the space of all polynomial coefficients, including the zero determinant. For instance, for this example it is the affine cone over the image of the projective multiplication map `([f],[g]) ↦ [f²g]` at degrees 6 and 20. A border restriction therefore inherits it. But the target determinant is `det(X)^4 det(Z)^4`, up to nonzero sign, and the two factors are irreducible quartics in disjoint variables. There is no divisor of degree six. Compare: at three-to-two the same counting gives degree three versus two quadratics.

## General determinant-divisor lemma

Write `MM(a,b,c)` for the cyclic trace tensor on vertex sizes `a,b,c`. A restriction applies independent **linear** maps, without imposing disjointness, rank-one preservation, or a particular basis. A border restriction means membership in the Zariski closure of restrictions in the fixed target tensor space; to rule it out it suffices to work after extending scalars to the algebraic closure.

Take source `MM(a,b,b)` and target a direct sum of independent `MM(u_s,v_s,w_s)`. In the slice mode opposite `a` or `u_s`, define

    T = sum_s u_s min(v_s,w_s),     p = T − a(b−1).

If `T > ab`, maximum slice rank already excludes the target. For `1 ≤ p ≤ a`, a necessary condition, even for a border restriction, is the existence of nonnegative integers `e_s` indexed only by blocks with `v_s=w_s` such that

    sum_(square s) v_s e_s = b,       p e_s ≤ u_s.

**Proof.** In an unrestricted source slice each nonzero `T`-minor of `I_a ⊗ Y` contains at least `p` full blocks. Consequently each `T`-minor after arbitrary constant row and column compression is divisible by `det(Y)^p`. If this determinant is identically zero, all such minors vanish. In either case all `T`-minors possess a common factor of the form `f^p` with homogeneous `f` of degree `b`, or are all zero.

For closedness with any number of minors, let `V_d` be the space of degree-`d` forms in the slice variables. For `[f]∈P(V_b)`, multiplication by `f^p` embeds `V_(T−bp)` into `V_T` at constant rank. Here `T−bp=(a−p)(b−1)≥0`. Membership of each minor coefficient vector in this image is given by the augmented matrix rank conditions (homogeneous in the entries of `f`). This is a closed incidence subset of the product with `P(V_b)`; its projection is closed because projective space is proper. This proof includes the locus of identically zero minors. The coefficients of every slice minor depend polynomially on the candidate tensor.

For the specified target the greatest common divisor of all nonzero `T`-minors is

    product_(v_s=w_s) det(X_s)^u_s.

Indeed a maximum-size nonzero minor must take the full possible rank in each copy of each block. In a square block the determinant is the only maximal minor. In a nonsquare generic matrix, distinct maximal minors are nonassociate irreducibles, hence their common divisor is one. Since the variables of different target blocks are disjoint, this determines the displayed gcd. Unique factorization now gives precisely the necessary conditions. The argument is characteristic-independent. ∎

A nonzero candidate satisfying the integer conditions does **not** by itself give a packing.

### Rectangular sources

For `MM(a,b,c)` with unequal `b,c`, tensor the proposed restriction with `MM(1,c/g,b/g)`, `g=gcd(b,c)`. The source becomes `MM(a,l,l)` with `l=lcm(b,c)`; target block `s` becomes `MM(u_s,v_s c/g,w_s b/g)`. Tensoring by this fixed tensor preserves border restrictions by continuity. The same test applies and only blocks whose two axes share the source aspect ratio can contribute determinant factors. This statement does not assert that a failed restriction before tensoring can never become possible after tensoring; the implication used runs in the other direction.

### Complete matched-aspect saturation criterion

Suppose `v_s/b=w_s/c` for all blocks and `sum_s u_s v_s=ab` (equivalently `sum_s u_s w_s=ac`). Then the proposed border restriction exists **exactly when** every `u_s` is divisible by `a`.

After the rectangular-source reduction, the `s`th square width is `q_s=v_s c/g`; `T=al` and `p=a`. Necessity follows from

    al = a sum q_s e_s ≤ sum q_s u_s = al.

Each term must attain equality. Conversely, put `k_s=u_s/a`. Partition the source `b` and `c` axes simultaneously into `k_s` intervals of length `v_s` and `w_s` for each copy. In the middle factor, put the same `v_s × w_s` target matrix in its `k_s` corresponding diagonal blocks and zero all other blocks. Reshape each outside factor's `u_s` axis into `k_s` groups of length `a`, and place these groups along the respective source axes. Within a diagonal block the trace is the target partial sum on those `a` rows. All blocks together give each target trace term exactly once. This works over any field and even with noncommuting matrix entries interpreted through ordered products. No limiting construction is needed.

For example, one `MM(2,8,8)` packs `MM(2,2,2) ⊕ MM(4,3,3)`; it cannot even border-pack `MM(2,2,2) ⊕ MM(3,4,4)`. Both candidate outputs have maximum slice rank 16. In the latter the unbounded degree semigroup alone would allow degree 8, but the power limits permit only one quadratic and one quartic, at most degree 6.

## Exact-only refinement (not asserted on the boundary)

When all target slice blocks are square, put `d=ab−T`. In an **actual** restriction, each of the two constant slice-mode compressors has a kernel or cokernel of dimension `d` after identifying it with its concise target image. Thus the original slice matrix has rank at most the target slice rank plus `2d`. Setting block `s` to zero (all others invertible) leaves target rank `T−u_s v_s`. If `u_s v_s>d`, the source slice is singular and the degree-`b` divisor arising as the determinant of the actual encoder must vanish there. Only `det(X_s)` can vanish at that point, so `e_s≥1` is mandatory in the exact divisor test. This reasoning assumes `1≤p≤a` and a genuine restriction, not a limit.

## Replay

From this directory, using Python 3.9+ only:

    python3 -B verify.py | cmp - results.json
    python3 -B saturated.py | cmp - saturated.json
    shasum -a 256 -c SHA256SUMS

The first replay enumerates nonzero block-minor patterns, independently checks exact divisibility for 144 dense integer compressions with fraction-free elimination, checks the degree test against 9,216 exhaustive integer allocations, and compares rank-locus formulae against exhaustive rank tuples on 71 small instances. These computations check the arithmetic and examples; the border conclusion uses the projective argument, not random tests. The second replay tests 4,880 matched-aspect cases against the theorem and verifies each positive and zero coefficient via equality of sparse integer trace expansions for 746 explicit placements (35,758 nonzero trace terms).

For the rank-locus controls on `k` equal square targets of side `m`, a rank tuple `(r_s)` in a target slice has contraction rank `m sum r_s`; its stratum has codimension `sum (m−r_s)^2`. Compare with the source determinantal codimension `(n−q)^2` at rank cap `q`. A target slice embedded in the source can lose at most the sum of the two other compression codimensions. The two directions are tested separately. The list consists of elementary necessary checks, not all rank-based invariants. The prior exact-only local branch is [direct-sum packing](../astra-five-direct-sum-20261219/README.md).
