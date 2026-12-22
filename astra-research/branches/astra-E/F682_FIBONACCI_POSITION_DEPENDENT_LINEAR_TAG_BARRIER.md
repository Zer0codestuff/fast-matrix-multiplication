# F682. Exponential auxiliary tag requirement for the optimal-size prefix code

For the F674 code A=i+2k, B=2k+3j, C=i−3j, consider ANY auxiliary additive tag equality from a finite abelian group H, where the auxiliary label of each physical interval is an arbitrary position-dependent linear combination of each endpoint's bit indicators. Preserving all true chains forces weights to telescope between the two occurrences of each endpoint (test 000,001,011,111 on one isolated bit at each position). They may otherwise vary by position and endpoint, and H can be a product of any chosen finite abelian groups. Suppose code+tag equality is required to admit exactly the true chains. Then |H|≥2^floor(m/6), so no subexponential exact repair by such tags.

## Explicit signed bad blocks

Notation for a candidate is (i_A,k_A; k_B,j_B; i_C,j_C). On five positions the following are individually legal interval variables (internal independent sets, each left included in its right), obey the original integer code equality, yet do not stitch:
  t_plus  = (17,17;21,21;0,18),  codes (51,105,-54)
  t_minus = (0,4;0,18;17,21),   codes (8,54,-46).
At each position their endpoint difference triples
 (`i_A-i_C, k_A-k_B, j_B-j_C`) are pointwise negatives: for t_plus the signed bit patterns, lowest bit first, are
 (1,0,0,0,1), (0,0,-1,0,0), (1,-1,1,0,0).
Thus if placed at an identical set of positions they yield opposite auxiliary tag errors in H, even for completely arbitrary location-dependent endpoint bit weights. (A cyclic sign choice on j in the telescoping convention changes both by its opposite, which does not affect the cancellation.)

Now reserve k=floor(m/6) disjoint 5-bit blocks separated by zero bits. In each block use independently t_plus, t_minus, or the all-zero true chain. The resulting global physical intervals are legal since separators are forced 0. The integer code equality holds by linearity and shift for every such block choice. Let g_s∈H be the tag error of t_plus in block s. If two distinct subsets of the k blocks have equal subset sums in H, subtract their common blocks, place plus on the first difference and minus on the second, zero elsewhere. The resulting chain is false and has zero auxiliary error. Thus ALL 2^k subset sums are distinct.

## Stronger for binary tags
For H=(F_2)^h, already the one-bit false tuple (1,1;0,1;0,0) has codes (3,3,0). Put it optionally at positions 0,2,4,… with the rest zero. Choice of any nonempty subset of positions is false, with zero numeric code error; associated tag sum must be nonzero. The tags of these ceil(m/2) positions are linearly independent in H, giving |H|≥2^ceil(m/2).

Scope: lower cardinality of alphabet for this specific numeric+telescoping linear-bit tag embedding. If one keeps the full O(2^m) numeric convolution grid and tensors it with the tag-group grid, the resulting full-grid algorithm lacks the near-input 2^{m+o(m)} size bound, regardless of how tag digits are weighted. Do not equate group order with sparse convolution running time, or rule out reducing the numeric range jointly, nonlinear global tags, signed corrections, or other bilinear algorithms. No cryptographic or hash-hardness assertion.
