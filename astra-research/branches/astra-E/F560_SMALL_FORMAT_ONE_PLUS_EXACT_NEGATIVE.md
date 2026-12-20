# Small-format constructive one-plus replay (scoped negative)

Independent of theoretical lower bounds: exact current known 2×6×6 rank56 seeds Perminov and Stapleton; 2×6×7 rank65 seeds Perminov and Orly. Source and flattened artifact hashes are in F560-m6/m7-seed-provenance.json. The parser verified all integer tensor coefficients in the chosen row-major orientation before checking the four seeds again in C++.

Exhaust all nontrivial signed ±1 plus splits using another term's projective factor and one signed elementary flip of the distinguished pair, followed by bounded integer cleanup. No hash dedup. Every post-cleanup three pair spans was checked for exact full rational column rank by a full rank GF2 witness (no modular pivot failure here). Therefore no paired-leg-fixed free-row rational completion of any retained one-plus chart can remove a term.

- 2×6×6: 147,744 raw post-cleanup states per seed, 443,232 pair-rank checks per seed, zero failures; remains rank56.
- 2×6×7: 199,648 states per seed, 598,944 pair-rank checks per seed, zero failures; remains rank65.

The chart only covers the signed split/flip/bounded cleanup enumerated, one leg changed after two leg factors fixed. It is not a global lower, a rank55/64 witness, or an exclusion of multi-step rational recombination. Logs `F560-m*-sid*.log` and executable/source remain local. The out-of-scope GF2-only public seed was skipped, not treated as an integer witness.
