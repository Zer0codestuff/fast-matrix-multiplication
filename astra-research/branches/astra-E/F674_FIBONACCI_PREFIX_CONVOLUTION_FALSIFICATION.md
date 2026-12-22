# F674. Why the size-optimal Fibonacci prefix-convolution idea fails in its simplest form

For independent bitmasks i⊆k⊆j on an m-vertex path, the following three physical interval-label codes are injective and fit in O(2^m) integers:
  A(i,k)=i+2k;  B(k,j)=2k+3j;  C(i,j)=i−3j.
For A every occupied bit of k uses a disjoint two-bit codeword 10 or 11 (highest bit first), the optional lower bit encoding i; intervening zeros are single 0. No carries and greedy parsing prove injection. C negated is 3j−i=2j+(j−i), the same prefix code using the independent complement of i within j. For B parity reveals j's lowest bit; if absent, i's is zero and divide by two. If present, both next bits are zero by independence and the lowest block contributes 3 or 5, distinct mod 4; subtract this and divide by four. Exact numerical spot check also saw no collisions through m=19 (699051 intervals per leg), but the prefix proof is uniform.

True chains satisfy A(i,k)−B(k,j)=C(i,j). If no spurious triples, ordinary polynomial convolution on O(2^m) labels would give near-optimal masked arithmetic, at the flattening lower base 2. But the following small exact circuit in the support disproves both literal embedding and ANY one-sided monomial weighting of these codes (even weights arbitrary on whole labels).

Use the three true chain triples
  t0=(5,5,5),  encoded (15,25,-10)
  t1=(8,8,9),  encoded (24,43,-19)
  t2=(2,2,10), encoded (6,34,-28).
They and all their interval factors are legal independent sets on path length 4. We also have three spurious encoded triples:
  (A(t1),B(t2),C(t0))=(24,34,-10),
  (A(t2),B(t0),C(t1))=(6,25,-19),
  (A(t0),B(t1),C(t2))=(15,43,-28).
All satisfy the same convolution equality, but none stitches the original physical endpoints. Their three marginals are exactly the marginals of the true three; hence for every additive whole-label weighting w_A(a)+w_B(b)+w_C(c), the three false costs sum to the three true costs. In particular no weighting can keep all true costs at one level and put all false triples strictly on one side of it. Usual leading-term degenerations and unique-lowest-degree filters for this encoding are impossible; two-sided coefficient filters are not excluded by this marginal circuit alone.

A stronger obstruction applies to additive fixed-local-context tags, even used two-sided. Concatenate the three false patterns at disjoint aligned locations with a long block of zeros between them and at boundaries. Every false block individually satisfies the numeric equality, so the concatenation does as well, remains admissible in each input leg, and remains globally false. In each leg the concatenation uses the very same three coded four-bit blocks as the corresponding concatenation of the true triples, merely permuted. Any shift-invariant local-window additive tag on that leg, of window length no greater than the zero separator, now gives identical total tags: windows intersecting a nonzero block see only that block with identical zero flanks; other windows contribute constants. This also handles finitely many local periodic additive tags by aligning all blocks in the same congruence class. Thus popcount, bounded-size block frequencies, and their fixed-period refinements cannot repair the convolution by degree extraction. Location-dependent nonlinear whole-interval tags, other embeddings, and corrections sharing work across false triples remain open. No result forbids actual near-input optimal bilinear algorithms.

This is why the analytic interest shifts to collision compensation or another representation rather than spending more time tuning the obvious prefix code tags. This log does not supersede positive scope F668/F670, or the multiple same-price narrowing caveats F673.
