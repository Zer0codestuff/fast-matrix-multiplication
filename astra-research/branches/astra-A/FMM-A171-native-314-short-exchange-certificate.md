# Native integral 314: exact short-exchange exclusion (A163, A166, A169–A171)

Input: MerlijnW70 `7x7x9_m314_ZT.json`, SHA-256 `068b58e4d92697167eaa05a81cd19a23053a4a9582f8ea7ccaf6de878ae16996`, in `../../../.local/ref/FastMatrixMultiplication/schemes/known/MerlijnW70_fmm_schemes/`. Independent existing tests confirm all 194,481 Brent coefficients. The new catalog consists of all primitive product directions in fourteen verified integral rank-314 variants and D13 (`57c706269ed978d4f47681bfbbca000dfe5c109e32ddd04b6fb7d76c924cc329`), plus the explicitly inserted priced and paired products from A157/A159, excluding the 314 old product directions. It has 2,630 distinct directions. Signs and gcds are normalized in each of the three integer factors; an integral rank-one product along any catalog direction has an integer scalar because the primitive full tensor has content one.

**Result.** No expression for the same matrix multiplication tensor with at most 313 integral products has at most three new directions from this catalog and all other directions from this old set. Old/new integer scalar freedom is unrestricted. Combine repeated directions first; zero coefficients do not count as terms. This is not a globally quantified integral lower bound.

Let `B` be the native set of primitive full product tensors; the old coefficient row is in `{−1,+1}^314`. These columns are independent modulo 65521, hence over Q. A k-donor exchange must lie in their full triple-product span and cancel at least k+1 old coefficients. Since the selected pivot minor is a unit modulo 65521, the old coefficient update is integral at that prime; if every donor scalar is a multiple of the prime, no old sign can cancel. Therefore every integer exchange capable of shortening is detected by a nonzero modular coefficient vector and the required modular cancellation conditions. This step uses full triple-product span, not a projection onto a pair of factors.

* A163 establishes no rational one-donor bridge and checks all 1,691 exact pair circuits (two independent modular screens before exact rational elimination). Best integral rank is 314.
* A171 proves every projective quotient class computed modulo 65521 is exact over Q, using 482 exact proportionality comparisons, 2,148 classes, zero zero-quotient donor. This excludes the otherwise ambiguous pattern two same class plus one different: that third coefficient must be zero over Q.
* Distinct classes A166 and A169 cover all 7,188 modular projective collinearities. Projective compression is checked injective on the distinct quotient classes; compression can introduce false collinearity, but full quotient catches it. The A166 first batch processed at least 7,101 entries (7,101 rational confirmations), and A169 covers positions from 7,000 to the end of the deterministic list; thus the incomplete first run leaves no gap in the combined cover. Every tested coefficient choice in a lifted class was rejected by the union-of-slots bound or the necessary four old cancellations modulo 65521.
* Same-class A170 separately checks all 6,779 triples by the exact incidence of the old cancellation lines in the 2-D scalar plane over the same field. All 6,779 are rejected; there are no unresolved coincident cancellation families.

Artifacts: `FMM-A163-native314-full-triple-donors.json`, `FMM-A166-native314-fast-integer-triple.json`, `FMM-A169-native314-triples-tail-audit.json`, `FMM-A170-native314-same-class-triples.json`, and `FMM-A171-native314-exact-projective-donor-gauges.json`. Inputs to the associated Python scripts are the native JSON and these arguments (shell expansion determines the list, but direction indices are lexicographically canonical):

```zsh
--donors FMM-A152-native314-pool-*.txt ../astra-D/FMM-D13-313-35-dirty-Paradigma.json \
--inserted FMM-A157-native314-priced-pool.json FMM-A159-native314-paired-closure-pool.json
```

A166/A169 use the same `fmm_a166_native314_fast_integer_triple.py`, with `--start-line 7000` for the tail; `tmp/a165_linehash` is from `fmm_a165_projective_line_hash.cpp`. The prefix/tail split was a resource limit, not a mathematical assumption.

Separate A168: for the smaller catalog of 1,348 native primitive directions plus the exact isolated D13 bridge, the minimum signed l1 cost is 314, certified by the stored rational dual; this alone is not a cardinality lower bound under unbounded integer scalar weights.

A173 extends the exclusion to all four-donor exchanges whose four integer
coefficients have the same absolute value. A pair meet-in-the-middle exhausts
all signs, including both sign-identifications for zero pair syndrome. Of
259,336 full modular quotient circuits, the maximum concurrent old-slot
cancellation multiplicity was four (27,373 circuits), below the five needed.
See `FMM-A173-native314-four-signed-complete.json`. Differently weighted
quadruples are not covered. The independent dual A168 concerns signed l1 cost
and is not used in this proof.
