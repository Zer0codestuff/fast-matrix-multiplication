# D36 — exact ternary rank 313 with smaller addition DAG

The bilinear rank is unchanged: `⟨7,7,9⟩` still uses exactly **313 active multiplications**, with all factors in {−1,0,1}. This is arithmetic engineering within the exact native scheme, not a rank or exponent change.

## Constructive exact lifts, packing and group frames

- F2 packet #704 from D34 lifts by a six-slot unimodular fixed-W basis change, preserving literal W. Exact shape tensor: all 194,481 integer coefficients zero, strict rank313, 4,693 direct additions. Artifact `binary312_A255_frontier_unimodular_lift_result_lift0_0.json`, SHA 1941710f50baa314cb7247b0a8956219c4e79580ae8a4f95fda219c7d582c4e8. This does **not** by itself improve the matched compiled gate count.
- For each local mixed basis, the uniquely determined F2 coefficients in the original paired span prescribe parity of the exact integer basis columns. Bounded exact coefficient search enforces each dyad still has prescribed literal W direction, then rational inversion and integrality check give the dual factor matrix. This is separate from sign SAT. A 134-mask weighted disjoint strict packing of accepted local lifts gives 4,632 direct additions (A255 4,725). If the selected slot masks are pairwise disjoint, their exact local replacement identities add without interference. The wider mixed objective was not the main source of the eventual *compiled* improvement.
- For each class sharing one projective factor, normalize its common sign into the other matrix pair. If both other factor matrices have full column rank m, any m-term change of basis is U→UL and V→VL^{-T} with L∈GL_m(Q). Choose m coordinate rows of U giving an invertible minor. Every possible ternary column in span(U) is uniquely determined by its values from {−1,0,1} at those m rows, up to harmless canonical sign. Enumerate these 3^m grid values, retain actual ambient ternary columns, then enumerate independent m-subsets; dual factors verified exactly ternary. This establishes finite exhaustive **per-group** support-minima, not unrestricted arithmetic or rank minima. Exact weighted disjoint packing combines noninterfering group candidates and recomputes groups after each round. The plain A255 seed after present group rebase reaches **4,425 direct**; the older mixed packed variant combined with a rebase reaches 4,444, so the exact group optimization accounts for the principal improvement. A specific fixed-W literal packed variant reaches 4,502.

## Independent same-model compiled result

Best verified compiled variant here: **313 multiplications + 1,407 signed binary additions/subtractions** (input prep 371+425, output accumulation 611). Signs, aliases and zero are free; nontrivial integer scalars are represented by explicit adds; there are no hidden scalar operations. Same matched compiler portfolio A255 baseline is **1,467** (398+454+615), so 60 gates saved, **4.1%**. The mixed packed4668 variant compiles to 1,461, and 4444 raw to 1,413; raw literal count and optimized DAG count are not interchangeable. No optimality claim in the circuit model.

Independently expanded every one of **54,775 coefficients** across the 3 signed DAGs, checking each gate references only prior values and maps exactly to the complete prepared U,V and transposed W coefficient matrices (not random testing). Then replayed all **194,481 exact Brent coefficients** independently, zero violations; A also passed 96 exact integer whole-pipeline trials. Scheme SHA 847c19b79f614897c2933312f3723d14c8bf11f753c5eb41c777093dfa4624ef, DAG SHA d764fccf269dea73b37d7d6d5fb6ab49497a3428d965256c9ffef34325b8e515. D audit `audit_D36_ternary313_1407_exact_DAG_result.json`; matched baseline audit `audit_D36_ternary313_portfolio_baselines_exact_DAG_result.json`.

## Matched compiler and later exact circuit postpasses

A354 uses identical per-stage seeds/permutations and four compiler rounds for A255 and D4425. The independently expanded circuits are 1,469 versus **1,389** binary additions/subtractions, still strict rank313. Benchmark paths: `FMM-A354-A255-D4425-matched-permutation-DAGs.json` in A and exact own replay `audit_D36_A354_matched_exact_DAG_result.json`.

A separate exact circuit postoptimizer was applied to **both** matched circuits:
1. Reassign each output to a signed existing node or sum of two signed existing nodes that exactly matches its coefficient vector; use the union of live dependency masks rather than per-output local gate cost.
2. Rewire any internal node to an exactly equal earlier alias or earlier two-node sum; maintain true transitive live-use counts.
3. Allow later references when no DAG cycle is reachable, rebuild in topological order, and expand all coefficient vectors exactly.
4. Introduce a new bridge sum when associative regrouping of three to five old signed operands supplies the same bridge to multiple exact target gates. Keep new gates only if net live gate count falls.

Matched results after these passes: A255 **1,374** (370+396+608), D4425 **1,324** (336+386+602). The proof `audit_D36_DAG_extended1324_exhaustive_basis_result.json` executes the standalone networks on every one of the 3,087 elementary input pairs, comparing all 194,481 output coefficients directly to matrix multiplication; no source factor files are read in this check. Combined with independent all-coefficient stage expansion and strict ternary Brent verification, this excludes coefficient order, sign alias, and circuit-model inconsistencies. Exact addition count is not an optimality claim.

## Later transposed rewrites and verified stage portfolio

A354 matched with the same additional transposed-linear-stage passes: A255 **1,338** and D4425 **1,289**. A separate A373 matched initial stage-topology generator gives A255 1,413/D4425 1,343 before applying the same D postpasses and **1,324/1,270** afterward. These are separate matched comparisons, not independently cherry-picked baselines.

The 4,425-direct scheme admits the standalone total **1,268** (335 input-A, 367 input-B, 566 output) with 313 bilinear multiplications. This is the best per-stage portfolio, not a matched difference: result audit_D36_DAG_absolute1268_portfolio.json, SHA-256 a9c7ae5ce1eea89f502b915f8e2e618544e4014ed99f21d321681852acf0abf8. Before mixing stages the exact three factor maps are checked; the independent DAG-only replay then verifies 3,087 elementary input pairs and all 194,481 integer output coefficients, with no factor file dependency, in audit_D36_DAG_absolute1268_exhaustive_result.json. No certifiable 312-product scheme is supplied.
