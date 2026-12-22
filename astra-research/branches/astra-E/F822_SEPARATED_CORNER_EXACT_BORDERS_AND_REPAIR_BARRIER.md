# F822. Matching exact separated-corner borders, and a barrier to a three-product repair

Private scope supplement to F821 (new lower). The masked tensor removes one B input entry on width i and one C output entry on a distinct width j. It is not full matrix multiplication.

## 1. Exact values and fields

Split widths into two disjoint pieces, one with the B mask and the other with the C mask. Transposition exchanges the two long legs and transposes the short input; there is no overlap or subtraction in this split. The primary one-corner leaves of widths 1,2,3,4 have verified Laurent uppers 2,5,8,11 respectively, with field scopes all, all, odd, char0/≥7. The emendation at p7 uses the repaired C994 width4 mask; the literal characteristic-zero tape is not reduced at bad primes.

Combining F821's lower with those split witnesses gives:

| t | exact geometric border | field |
|---|---:|---|
| 2 | 4 | every characteristic |
| 3 | 7 | every characteristic |
| 4 | 10 | every characteristic |
| 5 | 13 | characteristic ≠2 |
| 6 | 16 | characteristic ≠2 |
| 7 | 19 | characteristic 0 or ≥7 |
| 8 | 22 | characteristic 0 or ≥7 |

In the remaining characteristics the interval is [3t−2,3t−1]: use separated t2 rank4 together with full width3/4 respectively for t5/6 (integral primary 10/13), or separated t4 rank10 with full width3/4 for t7/8. No exact ordinary product count is inferred. The upper-replay script has 34 successful coefficientwise runs. For t8 over Q, 22 terms, 570 coefficient monomials, all 280 raw negative occurrences cancel, all 28 target coefficients agree; the independent C994-derived p7 input gives 994 monomials, 420 raw negatives cancel, all 28 targets again. Sources are the same primary one-corner leaves as F783; novelty, if confirmed, is the lower, not the disjoint split.

## 2. Scope-limiting repair obstruction, robust to any unmasked-core changes

A rank22 width8 mask does not give a rank25 full width8 algorithm by filling the two omitted lines with three products. In fact there is no geometric border-three completion of the residual even if the core is allowed to cancel arbitrary unmasked/off-diagonal coefficients.

Proof: let beta be the omitted B variable and gamma the omitted C output. Fix the two old C outputs c1,c2 in beta's width and the two old B inputs B1,B2 in gamma's different width. Choose physical names so the four prescribed missing entries are

    beta a c1 + beta b c2 + B1 a gamma + B2 c gamma,

where a,b,c are three independent short coordinates. The rest of the beta input slice and the gamma output slice is prescribed zero (and their intersection is zero, because their widths differ). Project any proposed residual onto these three short, three B, and three C coordinates. Its only unspecified entries are the block B1,B2 versus c1,c2; they can be wholly arbitrary. Projection cannot increase geometric border rank.

Regard the 3-by-3 slices along B as matrices from short dual to C. Writing M_beta for the beta slice, its first two rows are the independent a,b coordinate forms and the third row is zero. The B2 slice has third row c, independent of them. Therefore det(M_beta+s M_B2) has nonzero coefficient at order s¹, irrespective of the free block (expand in the last row, which vanishes at s=0). Some invertible B slice M exists over the algebraic closure.

At geometric border three, the normalized 3-by-3 slice matrices M_v M⁻¹ commute. Elementary proof: for a sum of three terms with an invertible slice, the corresponding two 3-dimensional factor bases are invertible and the normalization is simultaneously diagonal; clear the invertible determinant to pass to the border closure. Let X=M_beta M⁻¹. It has rank two and its one-dimensional left kernel is exactly gamma. Commutativity gives (gamma M_v M⁻¹) X=0 for every v. Hence all the gamma rows gamma M_v M⁻¹ are proportional; undoing the same invertible M says the gamma slice has rank at most one. But gamma's prescribed rows are a and c on B1,B2, rank two. Contradiction.

This is characteristic free and excludes every prospective three-product residual supporting the required input/output lines, not merely the naive disjoint repair. It leaves full-width rank25 via a nonseparable common degeneration open, or methods that mix/change the two omitted lines in a way not representable by this cut and residual model.
