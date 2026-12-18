# D14 — Saturated-residue floor after admitting the next three packets

Take the D13 decomposition, and consider each of the following fixed
packet tensors: [65,117,147,306,287,270,71] enlarged by [10], or by
[10,83,85,159,304], or by these five and [41,168,271]. Each enlarged
packet currently has 7 nonintegral products and 9 total 3-adic deficit.
All satisfy that the tensor itself has at most a simple pole. Their
residual tensor \(X=3T\bmod 3\) in saturated integer factor spaces has
B-flattening rank six. Its B-flattening image \(S\subset A\otimes C\)
has exactly four projective Segre points, spanning four dimensions.
In the tangent to each of those four points, the intersection with S
has dimension at most two (the four dimensions are 1,1,2,1).

**Rank of the full residue.** Residue rank at most seven would give an
extension of S of dimension at most seven spanned by rank-one matrices.
After projecting A,C to their marginal supports (5 and 4), this extension
would be S itself or one of its codimension-one extensions obtained by
adjoining another rank-one matrix. Enumerating all 4,361 distinct
projective quotient directions reached by rank-one matrices gives
rank-one span dimension five for 4,325 extensions and six for 36,
never seven. The original exact packet-seven eight-term all-simple-pole
replacement contributes seven simple terms and one integral term;
admitting term 10 contributes one more simple term. All added other
terms are integral. Thus the residue rank is exactly eight.

**Deficit-budget consequences.** Any representation with at most six
nonintegral terms and total deficit at most nine has exactly six such
terms by the flattening rank. Profiles with just one highest pole order
at least two cannot cancel. If all six terms have simple poles, the
residue would have rank at most six, which was excluded. The only other
profiles in budget are two or three terms of order two, rest order one.

* Two order-two terms must have opposite proportional leading
  rank-one residues. Their first surviving layer is tangent to that
  Segre point. Its B-image has dimension at most two, and if dimension
  two it contains the rank-one base A⊗C point. Rank six with four
  simple atoms forces this whole two-dimensional space and all four
  atom lines to be inside S and independent as spaces. This would give
  rank-one span at least five in S, a contradiction.
* Three order-two terms with cancelling leading residues are either
  proportional (again B-image at most two) or share two factor lines.
  If B is shared, B-image dimension three requires two independent
  rank-one matrices in that image from the two-dimensional span of the
  varying third factor. Adding the three simple atoms would give at
  least five independent rank-one lines in S. If A and C are shared,
  their tangent B-image dimension three must contain the common base
  A⊗C point. But the intersection with the tangent at every base
  A⊗C point of S has dimension at most two. Both alternatives fail.

With exactly seven dirty terms and deficit at most eight, either all
poles are simple (would imply residue rank at most seven) or one
highest pole is unpaired. Thus the currently attained lexicographic
profile (7,9) cannot be improved without exceeding the current deficit
budget in **any of these three enlarged packets**. It does not exclude
deeper/adaptive changes or a profile with fewer dirty and larger
deficit.

Artifacts: `packet_12_residue_result.json`,
`packet_12_residue_tangent_floor_result.json`,
`packet_12_residue_rank7_result.json`.
