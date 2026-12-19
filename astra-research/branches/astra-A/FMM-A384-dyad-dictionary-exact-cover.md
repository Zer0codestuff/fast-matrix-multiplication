# A383–A384: exact rank-313 barrier for a mixed finite dyad dictionary

For each choice of freely variable mode, take the union of rank-one dyads in the other modes from A255 and 957 listed seed occurrences (26 files, including D's two mixed catalogues). Duplicate dyads and repeated seeds are harmless. Work over F2. Entire output vectors may be assigned afresh; no full-term or per-seed restriction remains. The minimum number of columns spanning all target slices is exactly 313 in every orientation. This is a finite-dictionary result, not a rank lower bound for the full tensor or arbitrary dyads.

| Dyads | Distinct columns | Column-span dimension | Matroid components | Components needing exact subset audit | Subsets audited |
|---|---:|---:|---:|---:|---:|
| U⊗V | 498 | 389 | 264 | 30 | 12,103 |
| V⊗W | 391 | 331 | 264 | 6 | 43,141 |
| W⊗U | 373 | 320 | 264 | 4 | 267 |

**Proof.** Fundamental circuits split the column matroid into components with direct-sum spans: a basis and each nonbasis column meet only their component in their fundamental circuit. Every tensor slice therefore projects uniquely into each component. The componentwise original A255 columns span all projections and give an upper bound t, where t is the number of its original columns. When target dimension is already t, flattening forces t. Else if a smaller cover existed it could be padded to size t−1. The independent enumeration checks every such subset of the component's ambient vectors and finds none spanning its target. Component sums give 313.

An independent solver instead parameterizes every reassignment by the fundamental nullspace. Each coefficient vector equals W_i+K_iG, with all columns of G shared. Output projection onto the span of the local original W_i is safe: composing with a linear retraction cannot promote an originally zero coefficient to nonzero. Solving an exact pseudo-Boolean constraint on the count of nonzero coefficient rows is independent of the ambient subset search. Both counters agree in all three modes; the second run reconstructs columns, target slices, components and pivots from inputs in reverse and different low-pivot orientation. In 39/40 non-flattening components it proved UNSAT via the PB solver; the remaining component was excluded by label multiplicity. There were no time-limited cases.

Primary `fmm_a382_dyad_dictionary_slice_cover.py` with listed inputs from `FMM-A383-dyad-dictionary-complete-{uv,vw,wu}.json`; independent `fmm_a384_dyad_dictionary_bruteforce_audit.py FMM-A383-dyad-dictionary-complete-$pair.json NEW.json`.

Next: augment only those components with nullity and target-rank slack, plus explicit cross-component rank-one connectors and physical transvections. Test complete per subdictionary before adding another direction. A genuine counterexample must introduce a new dyad not in the 957-seed dictionary for each pair orientation.
