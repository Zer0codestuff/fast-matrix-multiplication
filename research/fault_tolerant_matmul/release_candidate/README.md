# A single bad block product in the integer 313-product algorithm

The ternary 7×7 by 7×9 algorithm can return the exact matrix even if one of its bilinear products returns an arbitrary wrong value. Over any associative ring, a clean run uses **341** products and recovery uses at most **376**. Over a characteristic-zero field or the field with 65,537 elements, the separate two-probe construction uses **320** and **327** respectively. All figures count products of input-dependent values, not additions, comparisons, small-integer scalings or elapsed time. The baseline uses 313 products without error protection. This does not lower ordinary matrix-multiplication rank.

The only potentially faulty operations are the bilinear multiplications of main and check inputs. Linear combinations, control flow and equality comparisons are exact. At most one multiplication, including check multiplications actually executed, can return an arbitrary replacement value. The best shared-product upper bound below is **338 clean / 359 worst case**. An error in an input, a memory read or a linear operation is outside the result. The decoder recovers the output, not necessarily the failed multiplication; some terms have the same output vector.

## Sharing the original products

A second construction uses **338 products on the clean path and at most 359 on a fault** over every associative ring. It deliberately leaves the separate-probe lower-bound model. The first checksum reuses signed contributions from products 92, 101 and 210 (zero-based) and needs only four new products. The other three early checks cost seven each, for 25 extra products in all. A fault in a reused product affects both outputs; its true changed syndrome column is certified rather than treated as independent. The verifier expands every coefficient of the new checksum in the raw A and B variables, then replays all 1,786 leaves in its universal ambiguity table.

Recovery can stop doing full output probes once the remaining possibilities are few. Directly recompute the original products for a possible error direction until a mismatch is found or the entire group is cleared. This is safe because the nonzero initial syndrome proves the only fault has already occurred. The 283 possible directions occur with multiplicity one (254 groups), two (28) or three (one). If no failed-check hypothesis remains, the largest remaining group need not be rerun: if all others agree, that group is forced. At each certified tree node use the cheaper of this terminal procedure and seven products plus the worst child. The largest certified additional cost is 23, giving 338+23=361. These shared/arithmetic counts are upper bounds, not asserted optimal.

    python3 -B verify_adaptive.py shared4.json
    python3 -B replay_tail.py

The weighted certificate budget.json improves 361 to **359**. Its 27 selected arithmetic queries include three six-product constructions with certified original-product reuse. The replay verifies four shared identities in total (the prefix plus these three), the worst-cost path in every exceptional prime and 1,690 injected prefix faults over Z/6. Nine probes remain optimal for the preceding separate scalar-check result; no optimality claim attaches to 359.

    python3 -B verify_budget.py

## Two arbitrary bad products over characteristic zero or the 31-bit prime field

Four fixed rank-one output contractions correct any **two** bad products, main or auxiliary, in **327 clean / 341 worst-case products** over characteristic-zero fields and over F₂₁₄₇₄₈₃₆₄₇. This also applies to blocks over an algebra over those fields. It is not the all-rings single-fault claim. The first two probes cost 14 products and detect any *nonzero output error* arising from at most two faults, even if a check was one of them. A zero syndrome finishes. Otherwise compute two more probes.

Augment the original signed output directions (W,0) by the four check-only directions (0,e_j). An arbitrary pair of fault patterns of size at most two differs on at most four augmented directions. The integer observation map (W,g)↦H(W)+g preserves the column rank on **all 276,821,545 four-element subsets** of these 287 directions. It is therefore injective on the span of every such subset. Two compatible explanations cannot disagree on the corrected output; identical signed directions or exact cancellations cause no problem.

The C++ determinant replay and an independent Python quotient-space enumeration find exactly 59,059 projected rank-deficient quadruples over the 31-bit prime field. Each already had rank three in the raw columns; there are no new dependencies. Every nonzero minor of up to four raw ternary columns has absolute value at most 16 by Hadamard, so their ranks over the rationals and either replay prime (257 or 2³¹−1) agree. Equal ranks over the 31-bit prime consequently certify the characteristic-zero assertion too. The Python fixture exercises 43 paired-error scenarios and the separate end-to-end implementation checks actual multiplication counts on noncommuting two-by-two blocks.

Both clean and worst-case counts are optimal for a *fixed probe list*, with separately recomputed scalar linear output probes and syndrome-only recovery. One clean probe cannot detect every two-direction error. Three fixed probes have a nontrivial kernel on four independent data directions; splitting a nonzero kernel vector into two groups of at most two gives distinct corrections with the same observations. Four are therefore necessary. This argument does not rule out a better data-dependent probe sequence, sharing, or other correction models.

    python3 -B verify_two.py
    python3 -B double_online.py

## An adaptive third check saves four products

[ADAPTIVE-DOUBLE.md](ADAPTIVE-DOUBLE.md) gives **327 clean / 337 worst** for two faults over characteristic zero and the field with 2⁶¹−1 elements. The third probe depends on the first two syndromes; once the two faults are known to have occurred, at most three trustworthy direct repeats resolve any remaining ambiguity. The independent rational support audit and an executable test both certify the improvement. The fixed 341-product variant above still applies to the smaller 31-bit field.

## Three bad products

[ADAPTIVE-THREE.md](ADAPTIVE-THREE.md) gives **334 clean / 352 worst** over characteristic zero and the field with 2⁶¹−1 elements. Two repeats of one adaptive separating contraction leave at most two ambiguous corrections. If they do, every fault has already occurred and four trustworthy individual repeats suffice. The example reaches 352 with two forged adaptive observations and still returns the exact product.

## Two faults in characteristic two

[CHARACTERISTIC-TWO.md](CHARACTERISTIC-TWO.md) gives **390 clean / 425 worst** over every associative ring of characteristic two. Its 16-query worst case is optimal for the separate scalar checker, by a binary transcript bound. The independent replay checks 43,219 transcripts; the runtime also recovers faults in noncommuting binary blocks. This is separate from the smaller arithmetic counts over characteristic-zero fields and the two large odd-prime fields.

## Two faults over every associative ring

[UNIVERSAL-24.md](UNIVERSAL-24.md) gives **390 clean / 481 worst** using only Boolean check vectors. Its exact audit covers 362,918,634 integer row-lattice cases. The new [universal theorem](UNIVERSAL-THEOREM.md) gives O(f log(2+D/f)) rank-one checks for any integer formula with D primitive output directions, with a matching-order lower bound on classical matrix multiplication. [PROBE-GRID.md](PROBE-GRID.md) classifies fixed rank-one measurements for a 2×2 output under any prescribed number of erasures.

## Beyond two faults

[FAMILY.md](FAMILY.md) gives a deterministic construction for f faulty products in any rational-output matrix-multiplication scheme over a characteristic-zero field. The 313 scheme takes **313+7f clean / 313+14f worst**. For three faults this is 334/355. The proof covers all required minors without enumeration; the tradeoff is coefficient size (13,123 bits for the largest three-fault contraction). The sharp query lower bound concerns fixed separately computed scalar check lists. Nothing here lowers the ordinary rank 313.

## Checks and fault model

Write the original answer as C=∑ W_j P_j and identify each 7×9 output matrix W_j with its 63 entries. The 313 signed output directions give 283 distinct matrices after identifying opposites and duplicates. Their binary supports are also all distinct. A scalar probe with integer vectors a of length 7 and b of length 9 compares aᵀ C_observed b with

    ∑_{h=1}^7 (∑_i a_i A_ih) (∑_k b_k B_hk).

This is seven fresh products. It holds in noncommutative rings, with the original factor order. On a main error E in direction W, the syndrome is (aᵀ W b) E. A failure in a check product contributes only to its own syndrome coordinate and requires no change to the main output.

## Four checks first, then at most five

The four rows in adaptive4.json are exact integer probes. Let c_j be the four measured scalars associated with each distinct W_j. Include four coordinate vectors for the four possible failed check groups. Every c_j is primitive: its integer entries have gcd 1. Thus a nonzero error cannot disappear in all four checks over *any* additive abelian group, even in characteristic 2 or with composite torsion. A zero syndrome finishes the clean path.

For an observed nonzero syndrome s, compute every index j and error e_j compatible with s = c_j e_j. Integer Bézout coefficients for c_j give e_j directly. Each candidate predicts an output correction W_j e_j, or zero for a failed initial check. No later check can fail because the earlier nonzero syndrome establishes that a fault has already occurred. Subsequent rank-one output contractions distinguish these corrections.

To certify the decision-tree bound for arbitrary rings, consider the subgroup generated by the entries of s. For every compatible j it is the same nonzero cyclic group ⟨e_j⟩, since c_j is primitive. If it is infinite cyclic, map it to the rationals. Otherwise map it onto the additive group of a prime field dividing its order. Images of all e_j stay nonzero. Two predictions that differ after mapping necessarily differ before mapping.

Over the rationals all distinct prefix directions are nonproportional. A prime can introduce a collision only when it divides every two-by-two minor of a pair of prefix columns. Exhaustive integer gcds leave exactly **2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 79, 83**. For every non-singleton projective prefix class in every one of these fields, the saved tree separates all corrections using at most five more probes. Each tree node saves its actual 0/1 input and output masks. A decoder need not know an additive order or a prime: it compares its finite candidates' predicted values directly and searches the saved finite probe pool for a separating tree. A verified prime-field tree certifies existence because the original additive-group partition refines its image. Restrict its tree to actual candidates and split equal-image branches further if necessary.

This meets the worst-case lower bound in the following restricted query model. Over F₂, a syndrome-only decoder must separate 283 possible nonzero output corrections and zero. One scalar binary probe has two answers, so even adaptive decoding requires at least ⌈log₂(284)⌉=9 probes in the worst case. The bound is on the number of scalar checker queries. It is not a bound for unrestricted error-correcting algorithms, joint evaluation of several checks, or reuse of the main products.

### Four early checks are necessary, too

On a clean input every syndrome is zero, so even an adaptive decoder has a fixed clean-path probe sequence. If three binary rank-one probes missed a possible W, a corruption in that direction would produce the same zero sequence. Two exhaustive implementations prove that no three hit all 283 directions. Thus the four-versus-nine construction attains **both** the smallest fault-free number and the smallest worst-case number of scalar rank-one queries in this model, with the same decoder.

The faster replay enumerates every nondecreasing triple of nonzero right vectors in F₂⁹ (repetition allowed): **22,369,536**. The rank-one output masks supported on single matrix rows require that each of 32 distinct right factors is hit at least once. This leaves 158,900 triples. For each triple, the seven rows independently admit certain assignments of three left-coefficient bits; the single-row constraints leave **5,047,289** joint assignments before multi-row pruning. The multi-row masks reject all of them. The slower independent replay fixes full first and second probes and solves for the third; it tested **2,105,842,753** unordered first/second choices with replacement, and all third right vectors passing its preliminary constraints. Repetition covers algorithms using fewer than three nonzero probes. No conjecture about a larger search is involved.

    python3 -B verify_lower.py

The arithmetic counts are also tight if each requested scalar projection is separately recomputed from the original A and B by a fresh bilinear algorithm, with no reuse across checks or from the original 313 products. For an arbitrary scalar output functional with coefficient matrix L of rank r over F₂, its bilinear coefficient matrix is permutation-equivalent to seven diagonal copies of L, so exactly 7r products are necessary and sufficient. If the total rank on the all-zero path were at most three, decompose all of the functionals into at most three rank-one pieces. Their union would have to detect every W, contradicting the exact enumeration. This gives a 28-product clean lower bound even for nonseparable scalar checks. The worst-case transcript bound gives nine nonzero scalar probes, each costing at least seven fresh products. Joint computation is explicitly outside both product-count lower bounds.

### Clean-path optimum when individual original products can also be repeated

A stronger comparison permits arbitrary freshly recomputed scalar linear output probes **and** direct repeats of selected original products. Their only feedback is the observed syndrome or whether the repeated value matches. Over F₂ the minimum numbers of *physical* products left undetected by zero, one, two or three rank-one scalar probes are respectively **313, 115, 29, 4**. The first two nontrivial minima use an exhaustive pair scan. The three-probe lower bound independently enumerates every nondecreasing right triple and rules out at most three physical omissions; the exhibited triple misses exactly positions 53, 109, 148 and 205. Those four physical positions represent three different signed output directions. Even a fault in one of two products with the same output vector still requires detection.

Consequently any fault-free transcript in this separate-probe-plus-direct-repeat model needs at least 25 additional bilinear products. With total probe rank q≤3 the lower bound is 7q plus the corresponding number of untouched originals; q≥4 already costs 28. The four physical positions can be rechecked first. If any differs, evaluate it once more and take the majority; then every other original product is trustworthy because the sole fault has occurred. If all four match, none of them was faulty. The three signed rows in near3lift.txt give primitive syndromes for every other physical product, so they detect a wrong remainder over every associative ring. On a nonzero syndrome one may recompute the full correct output because the fault has been spent. This construction therefore attains **338 clean** in the enlarged model. It does not assert an optimal worst-case cost. The separate shared construction above simultaneously achieves 338 clean and 359 worst case.

    python3 -B verify_hybrid.py
    python3 -B verify_hybrid.py --checks-only

The shorter invocation skips the exhaustive lower-bound scans but verifies the signed universal covering witness. A still wider comparator allowing unrestricted joint reuse, data-dependent non-syndrome checks or unrelated correction mechanisms is not covered.

## Two probes over characteristic zero and F₆₅₅₃₇

All 40,470 pair determinants among the 283 main directions and the two check-only coordinate directions are nonzero over both indicated fields. The first projection of every main direction is nonzero. On a mismatch, the second projection identifies the unique projective direction and recovers the error. This uses at most two queries. One scalar query cannot distinguish arbitrary nonzero error magnitudes in multiple directions, in this syndrome-only model.

## Reproduce

From this self-contained directory:

    python3 -B verify.py
    python3 -B verify_adaptive.py adaptive4.json

The first standard-library checker expands the original 194,481 tensor coefficients. It checks the rational certificates and a simpler nonadaptive universal 11-probe variant, including 1,170 deliberately corrupted multiplications with noncommuting 2×2 matrix entries over Z/6. The second independently derives every exceptional prime and reconstructs every stored decision-tree partition; it exercises a characteristic-blind candidate decoder in 1,435 nonzero-syndrome cases over Z/6. The signed 313 product data are pinned to SHA-256 3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef. No network or third-party library is needed. The input fixture for the adaptive decoder represents the cyclic subgroup generated by a fault, not a floating-point hardware fault experiment.

The included seed.json is the original pinned ternary decomposition. The witness files and replay programs have no network dependencies. The optional lower-bound search compiles with C++17. SHA256SUMS covers the self-contained files. This is a local release candidate, not a published paper or an assertion of priority.

The characteristic-blind callable reference is online.correct(A, B, mul). Supply flat row-major inputs and an exact ring product callback. The result is flat row-major. It requires equality and additive operations, no division, no field characteristic and no known order on the ring elements. Run python3 -B online.py for a noncommuting Z/6 matrix smoke test, including corruption in a reused term and in the auxiliary computations. This is a correctness reference, not a high-performance implementation.
