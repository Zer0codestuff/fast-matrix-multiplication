# How many original products must change?

**Strongest results:** [at least nine product parities must change over the integers](EIGHT.md); [at least nine original products must change over any characteristic-zero field](EIGHT-SIGNED.md).

In the ternary A255 313-product algorithm for ordinary 7×7 by 7×9 multiplication, no set of at most five original products can be replaced by fewer products. Each replacement may change all three factors arbitrarily over any characteristic-zero field. The statement also holds over the two-element field. It concerns a single starting decomposition; it says nothing about the rank of the full tensor or a sequence of rank-preserving changes.

This is an exhaustive local result, not a random sample. It covers every choice of original products among the 313. The source hash is 3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef.

## Proof

Choose an inclusion-minimal set S whose tensor can be expressed using fewer than |S| products. Every term in S belongs to a linear dependence in at least two factor families. Indeed, suppose one term has unique directions in two modes: its first factor is outside the span of the other first factors and its second factor lies outside the span of the other second factors. Project a putative replacement to the original factor spans. In the first mode some replacement factor must be outside the span of the other original first factors: projecting onto the quotient leaves the distinguished nonzero rank-one tensor. Map that replacement factor to zero, fixing the other original first factors. In the second mode project away the distinguished original factor, fixing the other original second factors. The resulting decomposition represents S minus the distinguished term and uses one less replacement product. This contradicts inclusion minimality.

For each slot, enumerate unions of two circuits through that slot in different modes. Start with all unions of size at most five. If a current set contains a slot without a supporting union, extend by every union supporting that slot, discarding oversize results. For each label j of any closed support S, begin with a supporting union through j contained in S. Follow extensions contained in S until reaching a closed subset containing j. The union of these completed subsets over j is S. The verifier therefore explicitly closes completed subsets under unions up to the target size; it does not assume closed incidence implies minimal tensor rank. Over F₂ the search closes on 15 sets of four and 41 sets of five. Over characteristic zero it closes on 15 and 35.

The binary circuit generator checks sums of distinct nonzero projective words by a pair/triple join and expands repeated labels. For the rational generator, all subdeterminants of order at most five of the original ternary vectors have magnitude at most 5^(5/2) < 56 by Hadamard. Thus ranks of all such sets agree over Q, characteristic-zero extensions, and F₁₀₀₉. Every rational circuit S contains a binary circuit C by reduction. If C stays dependent then S=C. Otherwise contract the independent C over F₁₀₀₉. The remaining labels form a circuit of size at most three in the contraction. A zero, a pair on one line, or three coplanar directions enumerate all cases. Testing deletion of each member of C distinguishes circuits from nonminimal dependencies. In particular we do not assume a coloop modulo 2 remains a coloop over Q.

For every closed set, an exterior-power flattening proves its tensor has rank |S|. For a tensor in A⊗B⊗C the linear map ΛᵖA⊗B* → Λᵖ⁺¹A⊗C sends a decomposable term to wedge multiplication by its A vector times the rank-one map from B* to C. Its rank is at most binomial(dim A−1,p) per product. The verifier computes the actual rank modulo two after coordinate projection; a nonzero binary minor lifts to an odd integer minor, hence also proves the characteristic-zero bound. All 56 binary cases and all 50 rational cases pass.

## Replay

Run in this directory with standard Python:

    python3 -B rewrite.py 5
    python3 -B rational.py

The JSON contains no unresolved sets on either run. The scripts need no third-party packages, network, or random seed. The [six-product theorem](SIX.md) strengthens this result. The five-product proof does not depend on that extension.
