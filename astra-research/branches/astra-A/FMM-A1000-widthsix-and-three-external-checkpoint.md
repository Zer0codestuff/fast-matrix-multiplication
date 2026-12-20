# Exact 312 search checkpoint: width six and higher exterior occupancy

**Goal remains exact rank 312 for the 7×7×9 multiplication tensor. No exact rank-312 formula has been found, even over F2 in these experiments.**

Verified older nearby rank restrictions: see A978 all three axes and A995 three separately certified two-exception obstructions. They are scoped to choices of retained physical A675 products and the listed native factor inventories. They are not universal tensor rank lower bounds.

## Constructive width-six expansion

- A993 enlarged three width-five packets by one additional physical helper and checked 25 slices. Two genuinely new rational rank-313 identities resulted, FMM-A993-Q-full-rank313-sixth242-seed4.json and FMM-A993-Q-full-rank313-sixth248-seed5.json. A1000 independently re-expanded both against the expected 441 monomials (all other coefficients zero), checked exactly four projective products changed, and confirmed that the added sixth helper did change projective direction in each. 
- From those two seeds A994 found 12 group exposures apiece and 18/26 exact affine directions respectively, but no finite rank-saving collision. Use only its final repaired3 summary and completed JSON; earlier runs were import errors.
- A995 binary orbit portfolio: 27 compact charts (two derived rational seeds), 6,718,773 visited states after deduplication, 830,484 mixed minimal-state revisits and up to nine altered fixed-axis lines; no rank-19 packet. A996 scanned 648 variants, 1,487 distinct paired spans and 339,601 hyperplanes, no rank saving in those charts.
- A997 joined dyad columns across variants with the full opposite factor free, one exterior direction relative to the pairspan; 3,232,031 distinct support intersections in 15 charts, no candidate within budget. A998 exact two-coset synthesis tested 78 pools in five charts but all SAT calls timed out UNKNOWN, not impossibility. A1001 uses an opposite-factor-free rank cuts oracle instead of the full bit solve.
- Candidate verification is independent: fmm_a996_verify_widthsix_binary_rank312.py, passing --walk-format for A995's walk log. It checks the full matrix multiplication tensor over F2. A binary witness would not by itself be a Q or strict-ternary witness.

## Three-exception branch

- A988's ordinary three-plane bounds reached 33 geometry exclusions before deadline. A999 projects the exterior power into the common full-rank contraction spaces before testing it; 41 rejected, 12 unclassified in the bounded first-chart tranche. Those 12 were all ruled out by *two-dimensional* projected flattenings in A989. No complete three-exception chart follows yet; other capacity profiles remain.
- The four continuous A984 reconstruction pilots on those now-rejected profiles had relative residuals 0.225–0.313; they produced nothing exact. The new A1002 preloads projection flattenings and exterior Koszul ranks from up to five native cocircuits before resuming the three-exception solve. It is the next exact checkpoint to inspect, alongside A1001.
- The global exact 312 target still requires a constructive breakthrough or a new mechanical reduction. Width-six across-chart recombination is a constructive route; the constrained native-line analyses are not a surrogate for it.
