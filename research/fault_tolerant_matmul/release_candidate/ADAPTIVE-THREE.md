# Three wrong products: 334 clean, at most 352

The 313-product algorithm for 7×7 by 7×9 multiplication tolerates any three wrong bilinear products in **334 products without a fault and at most 352 with faults**. The rule covers failures inside the checking computations themselves. It holds in characteristic zero and modulo the prime 2⁶¹−1, including for blocks in an algebra over those fields. This improves the previously verified 355-product fixed-list bound. Linear combinations, comparisons and decoding must work correctly. The count excludes those operations and is not a running-time claim.

## Three early checks, then two adaptive repeats

Three initial rank-one checksum contractions cost 21 fresh products. A main fault affects one of 283 signed output directions W. A fault in the jth early check contributes only to coordinate j of its measured syndrome. The raw direction list therefore comprises (W,0) and three auxiliary unit vectors. The 3×286 prefix observation matrix preserves the rank of every set of up to three raw columns. In particular, if all three checks agree, the output is correct.

For a nonzero syndrome, consider every output correction that is compatible with at most three prefix faults. Include its smallest number of required prefix fault directions, counting auxiliary directions too. We need at most one explanation per independent support to find the candidates; retaining every compatible minimal support is useful later. A dependent representation can be expressed on an independent subset. Choose one more rank-one checksum that gives each distinct candidate correction a different value. Evaluate this same probe twice, with seven fresh products each time. The test can fail on either repeat.

The adaptive checksum uses λ^i and λ^(7k) on the two physical outer indices. Distinct corrections produce different polynomials of degree at most 62 in λ. At most 3,899,181 candidate corrections occur. The union bound on their pairwise root exclusions is 471,311,865,718,980, below 2⁶¹−1. It is finite in characteristic zero. It applies to vector-valued block errors as well: more than 62 scalar roots would contradict an invertible Vandermonde system on a nonzero coefficient vector.

## Why ambiguity makes the final repeats reliable

A candidate that requires k directions in the prefix is viable only if at most 3−k of the subsequent observations disagree with its predicted value. Two candidates with different output corrections have prefix support sizes summing to at least four, since the prefix is injective on the span of any three raw directions. Their mismatch counts add to at least two, because each observed adaptive value can agree with at most one candidate. Thus if both candidates remain viable, their prefix sizes sum to exactly four, their mismatch counts sum to exactly two, and each explanation has already exhausted the entire fault budget. Every retained explanation for one is disjoint from every retained explanation for the other. A shared direction would make their difference use at most three raw directions.

There cannot be three distinct viable corrections. If there were, every pair would satisfy equality in the mismatch bound. All three would then need exactly one match, which two observations cannot supply.

If only one correction survives, no more products are needed. Otherwise select one side and recompute a set of original physical products that meets every possible main-product support on that side. A detected discrepancy identifies the selected side. No discrepancy identifies the other side. These repetitions cannot fail because both sides have already exhausted the fault budget. For a signed output direction, a repeat must allow for a fault in any physical product carrying that direction.

## At most four physical products distinguish the last pair

The two viable prefix sizes must be (1,3) or (2,2).

- For (1,3), if the single direction is a main direction, recompute its physical products, at most three. If it is auxiliary, the syndrome is a nonzero multiple of one auxiliary axis. All alternative three-direction supports are enumerated by Cramer's rule. Group by a check value of the candidate correction, not the measured syndrome. Grouping by a linear hash over the 61-bit field is safe for the bound: equal candidate corrections must group together; a hash collision merely adds extra supports to a cover requirement. The replay covers all 3,817,464 nonzero-coefficient triples on each axis and bounds every cover by four physical products. A denominator that is invertible modulo the prime also makes the same bucket a conservative cover for exact rational unit-axis corrections. Scalar multiplication by the original nonzero error restores the unnormalized case.
- For (2,2), a correction using one main direction and one auxiliary requires at most three repeats: the output and the auxiliary coordinates determined by the prefix fix the main direction. A correction using two auxiliary directions has zero output; the other, nonzero side can be tested instead. The remaining case consists of two main directions. Within any one raw two-dimensional plane, its projective output directions are known; a nontrivial line in the plane needs a cover of all but one of the directions, at a cost of at most three. When different planes contain the candidate line, their primitive direction sets are disjoint, and the weights add. A complete four-column rank replay enumerates every nontrivial intersection line. Some lines cost up to six, but all 57 lines costing more than three have distinct projective three-coordinate prefix syndromes, in characteristic zero and modulo 2⁶¹−1. Since the final candidates have the same syndrome, at most one can be expensive. Test the other. If one candidate is purely auxiliary, its prefix is supported on two of the three coordinate axes. None of the 57 expensive lines has a zero prefix coordinate, so in that case the nonzero side costs at most three too.

For algebra-valued entries, a candidate supported on two main directions either lies on a single projective scalar line tensored with a block error, or spans the entire raw plane in its scalar coefficients. In the first case the scalar line census applies. In the second case every valid pair support belongs to that same plane, so the cover costs at most three. Unit-axis arguments for three-direction alternatives are unchanged because the recovered error values are scalar multiples of that one block error.

The cost is now 313+21+14+4=352 in the worst case and 313+21=334 without a fault. This does not claim optimality over arbitrary adaptive algorithms or reduce ordinary rank.

## The clean cost is also sharp for separate checking

The output directions span all 63 entries. Even if a verifier can interleave individual repetitions with separately recomputed scalar linear output probes, any clean path using at most 20 extra products makes at most two nonzero probes: each probe costs at least seven fresh products. At most 20 original terms can have been repeated, leaving at least 43 independent output directions among the untouched terms. If there are q≤2 probes, select q+1 independent untouched directions and choose a nonzero vector in the kernel of the q measurements on them. At most three main faults can enact this correction. All repeated terms still match, all clean-path syndromes remain zero, and the output is wrong. Thus 334 is the optimal clean count in this separate-check-plus-direct-repeat comparator. Joint checks and other mechanisms are outside the claim.

## Four repeats are sharp within this protocol

Directions 15, 19, 70 and 71, numbered in the sorted primitive output list, span three dimensions; any three are independent. Their physical multiplicities are 2, 3, 2 and 2. In any three-check prefix that preserves rank on all three-column sets including the auxiliary axes, each coordinate axis misses the spans of all six pairs of these four directions. The restriction of the prefix to their three-dimensional span is invertible. Therefore a unit-axis syndrome has an alternative correction supported on each of the four possible direction triples. Every coefficient in each triple must be nonzero.

The adversary can create the same first five checksum observations either with one failed early check and up to two late faults mimicking the alternative, or with exactly three failed main products in any of the four possible direction triples. The two outputs differ. At this point any deterministic sequence of direct repeats must complete two whole physical groups to rule out all four alternatives. If it completes only one, the three others can carry the faults at their unrechecked positions while every repeated value agrees. The cheapest two whole groups cost four products. This proves sharpness for the stated architecture of three separate initial probes, two separate later probes and then direct original-product repeats on this ambiguous branch. It does not bound a different algorithm, a jointly evaluated checksum, interleaved direct repeats or more general corrective multiplications.

    python3 -B verify_three_lower.py

## Reproduce

    python3 -B verify_triple_budget.py
    python3 -B verify_pair_cover.py
    python3 -B adaptive_three_online.py

The prefix replay tests 3,858,140 triples and independently checks the exact raw relations of all 206 dependent triples. The main-pair replay uses the checked four-probe witness in two-fault.json, where projection introduces no four-column dependencies. It covers the 261,630,670 main quadruples and extracts essential intersection lines with exact integer keys. The executable scalar integration replay includes forged adaptive observations: two deliberately bad late checks yield a transcript needing all 352 products and still return the correct result. No proof step relies on observing that representative test succeed.
