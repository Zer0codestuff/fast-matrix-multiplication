# Independent B audit of C892 and C893 dense geometry and parameters

Scope: C892 §§2–3 and C893 §§1–3, not the separate multilane tape
proof in C892 §1. Both candidate dense constructions pass these
parts. No publication or broad priority statement.

## C892

- If fewer than s blocks of t vanish, a nonzero binary codeword
  cannot have its support entirely where t is zero: its weight is
  ≥s. Therefore the map λ↦(λ_i t_i) is injective. For a nonzero
  shift in its image its source λ≠0, and adding the shift to t
  kills every block in the support. If t has ≥s zero blocks,
  choose s to freeze; the free-coordinate dimension D(L−s) is
  enough for the declared dimension d. These are complementary
  cases and all H_t are linear subgroups of size 2^d.
- Output partitions: a desired (row a,column b) determines t=b+a,
  and a fixes its unique coset. Off-diagonals have difference
  t+δ with nonzero δ from that subgroup and hence lie in S; q-style
  incidence restriction not asserted by C892. One bank pair for
  each row and allowed difference suffices before lane monomials
  are counted. The upper bound on the number of such pairs is
  N0 |S|, and w² products bill all ordered channel choices.
- Greedy extension of a binary distance code via avoided radius
  s−1 balls is sound: a word of low weight in the new coset would
  put the selected vector at distance <s from an old codeword.
  The entropy exponent with s=ceil(L/6) has O(1) rounding error,
  and (gamma<1-H_2(1/6)) is a uniform strict margin.
  The coset size k=m² with d even and w≤m+1 eventually follows
  from β<γ/12. For general N, outer-block padding to
  (lceil N/N_0ceil N_0≤N+N_0) solves the same unaltered inner
  width, and (kappa β>alpha) gives the claimed uniformity.
- Independent finite arithmetic-free check using code span(0011,1100),
  L4 D2 s2 d2: N0=256, |S|=67, 16,384 matchings, 65,536
  distinct required outputs, and exactly 17,152 distinct cross
  pairs (equal to N0|S|). The script checked both subgroup branches
  for every type, every coset and every cross-coordinate membership.
  This finite test does not certify the C892 local factor tape.

## C893

- The exact S definition uses zero sets of real support c, not all
  weights up to a threshold. Each nonzero c contributes a coordinate
  subcube of relative size (2^{-wt(c)}); the union bound is sound
  even with arbitrarily overlapping supports. For t not in S, any
  nonzero kernel word of the mask map would contradict precisely the
  defining support contest. For t in S, freeze the support of an
  actual codeword; length L minus its weight is ≥d by the maximum
  weight condition. That same support remains in every shifted zero
  set. Matchings and physical bank pair map then work exactly as C892.
- Uniform random columns make (lambda M) independent Bernoulli
  across positions for any fixed nonzero (lambda), so the moment
  ((3/4)^L) is exact. The strict max-weight violation tail is
  (sum_{j<d}binom L j/2^L) by zero/one symmetry. Linearity of
  conditional expectation does not require independence of different
  words. Conditional on partly fixed matrix entries, distinct column
  parities still use disjoint unset bits, so each non-determined
  column is an independent fair bit. This genuinely makes every
  summand exactly accessible from its conditional binomial law.
- Check entropy inequality:
  (H_2(2/9)<7/9iff9^9<2^9 7^7), numerically 387420489<421654016.
  ((4/3)^9<2^4) gives the target (gamma=c_0/2) strictly below
  2/9. Thus E Z tends to zero, initial potential <1 eventually,
  and end potential implies Z=0 (integer) and W<2 E W<1. The W
  threshold excludes any nonzero word mapping to zero, without
  conditioning on rank or double-counting in the enumerator.
- Uniform width: (2β<gamma<c_0-2β) gives both strict
  negative exponents; even rounding costs constant factors only.
  (N_0asymp N^kappa) with (kappaβ>alpha) ensures every
  requested w fits the grid cap and (N_0=o(N)). Block products
  fill disjoint physical outputs with no inner splitting or
  output summation. The claimed positive eta follows.
- Separate analytic caveat: these are ordinary data product bounds
  only; this audit does not claim fast arithmetic or settle external
  priority. The code construction and verifier require finite exact
  integer/rational counting, not ring division during evaluation.
