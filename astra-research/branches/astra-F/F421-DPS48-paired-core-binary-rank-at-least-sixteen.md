# The DPS48 paired core has ordinary binary rank at least sixteen

**Claim.** Take the last 16 atoms of the 48-atom rational D1069 matrix multiplication formula, at the scalar base (-1,-1,-1), with the original first 32 atoms subtracted from the exact target. Their sum R is an integer 16×16×16 tensor, although their separate atoms need not be integer. Its reduction has ordinary tensor rank at least 16 over F₂. The concise binary tensor is *literally* the D961 8×8×8 tensor: both projection lists and all 512 binary coefficients agree, 124 nonzero. Thus this is also an ordinary rank lower of 16 for the whole universal binary residual of the D961 fixed rank-one exterior incidence tori. D973 gave ≥15 for the latter residual. This is not a rank lower over Q, algebraic closure, or border rank, and is not an upper over Z or F₂. The pinned rational 16-term realization shows only Q-rank ≤16. It does not show existence of a 2-integral completion or exclude a 48-product formula.

## Exact source

D1069 pin 312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7. The source verifier evaluates every affine Laurent coefficient over unbounded fractions, constructs 4,096 full coefficients (all integral, 3,274 nonzero), and checks the concise projection against both the local data file and D961 pin 4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d. The latter is a different full gauge but the very same projected binary tensor, as checked on all coordinates rather than inferred from its equal slice-rank distribution. In both cases the full binary ranks per mode are eight (D961 and the D1069 emitter), and the projection preserves all three ranks; in particular each projected mode has rank eight. The bound for the full tensor follows even without upper-rank preservation, since projection cannot increase rank. Any integral decomposition could be reduced termwise and hence has length ≥16 as well.

## Necessary conditions for at most 15 binary terms

Fix the first tensor mode A. For any independent coefficient directions from k distinct slots of a putative decomposition, let W be their span in A. Restrict its dual input to the annihilator of W, producing a tensor on A/W of dimension d=8−k in that mode. Every slot whose first coefficient lies in W disappears. There is no assumption of independence of the *whole* 15 slots, distinctness of the remaining factors, native factor ranks or physical charts.

For d=2p+1, the exterior flattening sends (Λ^p(A/W))⊗C* into (Λ^(p+1)(A/W))⊗B by wedge with the first factor and the matrix of the other two. A surviving rank-one term contributes rank exactly \(\binom{d-1}{p}\): in a basis starting with its nonzero A factor, wedge kills those p-subsets containing that factor and embeds all the others into the p+1-subsets. This works over F₂, where all exterior signs are +. Consequently, if h slots lie in W, the flattening rank is at most \((15-h)\binom{d-1}{p}\). Use the two tests:

| k | d | p | Matrix size | Allowed rank | Tight rank (no additional slot in W) |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 2 | 80×80 | ≤72 | >66 and ≤72 |
| 5 | 3 | 1 | 24×24 | ≤20 | >18 and ≤20 |

The tensor is concise in A, so some eight distinct slots contain a basis of A. There must also be an extra slot: if there were only eight slots, puncturing by any three of their independent coefficients would give flattening rank ≤30, but the minimum across all d=5 flags is 62. Select any one extra coefficient x, which is permitted to coincide with a basis coefficient. For every triple or quintuple of basis slots its span must be allowed, and a tight span may not contain x. For each independent triple or quintuple formed using x and respectively two or four of the basis coefficients, its span must also be allowed. These conditions are only necessary; their inconsistency suffices. No higher rank or field extension is assumed.

## Census and exhaustive basis search

In each chosen mode, the census generates all row-reduced bases of W^⊥ for each dimension d, by pivot support and all free entries: choose pivots, allow a free entry only to the right of that row's pivot in nonpivot columns. Binary-reflected Gray enumeration visits all free configurations. The count equals the Gaussian binomial [8 choose 3]_2=[8 choose 5]_2=97,155. The flattening is assembled from XOR combinations of the eight slices and indexed by wedge subset masks. Gaussian elimination on these binary rows gives the following exact counts, equal in all three modes:

| d | Flags | Allowed | Tight |
|---:|---:|---:|---:|
| 3 | 97,155 | 37,971 | 31,376 |
| 5 | 97,155 | 25,171 | 24,184 |

Convert every W^⊥ back to W by orthogonality using the ordinary dot product. A table for each independent pair of labels holds the union of allowed 3-spaces W containing it. For each 4-space, a second table holds the union of allowed 5-spaces W containing it, formed by listing their 31 hyperplanes. A new basis element must lie in the former union for every earlier pair; an extra element is allowed in those unions *or* in the existing span of the respective pair/four, as it need not give an independent enlarged set. All independent basis quintuples are separately checked against the exact allowed list. All tight triples/quintuples exclude their full span from the extra-element candidate set.

The DFS visits independent basis prefixes in ascending order of label; after fixing a label, future basis candidates remove that label and smaller previously tried labels. The extra set has **no order restriction**. The stored future candidate sets are intersections of conditions that all completions must satisfy; discarding when the future basis set is too small or the extra set is empty cannot remove a completion. Independence is enforced by subtracting the span of the entire prefix (prefix length ≤1 needs no additional work because of sorting and excluding zero). Every basis+extra would therefore reach depth eight. No mode reaches depth eight:

| Mode | Nodes at depth 5 | Nodes at depth 6 | Nodes at depth 7 | Nodes at depth 8 |
|---:|---:|---:|---:|---:|
| 0 | 2,466,205 | 655,167 | 24,623 | 0 |
| 1 | 2,453,296 | 631,243 | 22,503 | 0 |
| 2 | 2,389,272 | 617,914 | 19,892 | 0 |

Mode 0 alone proves the lower bound. The other modes repeat the test independently on cyclic tensor rearrangements. A nonessential scout with a second orthogonal-hyperplane puncture also excludes rank 15, using strictly fewer eligible flags; no part of the proof relies on that scout.

## Reproduce

Run `sh f421-replay/replay_F421.sh` from this branch. Python standard library verifies the native source, the D961 match, and data. A C++20 compiler supporting unsigned 128-bit integers replays both exact enumerations. The branch includes the pinned projected input and the logs. Start from the raw fixed tensor rather than treating cached allowed lists as proof. Exterior flattenings are a standard method; this is a finite-field, fixed-core certificate built from saturation on simultaneous annihilator flags, not a new general exterior-flattening theorem or a dense MM rank/exponent record.
