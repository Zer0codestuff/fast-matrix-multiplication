# C923/C924 · Exact binary cycle flip and integer interpolation controls

These are negative-scoped controls for C922's unresolved cycle rank
interval, not exact lower certificates. No new cycle rank is claimed.

- `fmm_C923_cycle_random_flip.cpp` uses directly verified F2
  rank-one triples, same-factor flips, occasional rank-one
  split moves and greedy reductions. Run
  `clang++ -O3 -std=c++17 fmm_C923_cycle_random_flip.cpp -o fmm_C923_cycle_random_flip`
  then `for n in 3 4 5 6; do ./fmm_C923_cycle_random_flip "$n" 1000000 923; done`.
  It finds an independent C6/11 witness, and no saving for C8/C10/C12
  in this fixed one-million-step search. The end states and any
  reported improvements are checked on all ordered coefficients.
  This is not a census of the flip graph.
- `fmm_C924_cycle_exponent_search.cpp` exhausts the following
  limited univariate interpolation design at n=3,4,5,6. Assign
  increasing distinct nonnegative exponent sets A and B of
  size n, minima zero after common shifts, and choose positive δ.
  Encode the two lanes as exponents $a_i,a_i+\delta$ and
  $b_j+\delta,b_j$ respectively. A desired dot product occurs
  cleanly at $a_i+b_j+\delta$ if that sum has a unique representation
  and neither shift by ±δ belongs to A+B. With
  $\max A+\max B+2\delta+1\le4n-1$, test all such clean-pair graphs
  for a Hamilton cycle. No eligible graph even reaches minimum
  degree two for the tested sizes. This is not a restriction on
  arbitrary polynomial constructions or exact decompositions.
  It does not rule out cyclic moduli, other lane layouts, extra
  products, or multivariate/approximate interpolation.

The stronger affine selected-output results C910 and C921 are unrelated
to these small finite cycle controls.
