# Adaptive correction halves the checksum overhead of fast tiled multiplication

The sharp fixed augmentation bound does not survive adaptivity. There is a separation even for subcubic ordinary matrix multiplication, with the original product circuit preserved.

For classical m×n times n×p multiplication over characteristic zero, the exact worst adaptive overhead for f arbitrary faulty products is **fn+f**, if 1≤f≤max(m,p). The clean overhead is fn. When 2f≤max(m,p), the corresponding sharp fixed worst overhead is **2fn**, even if the checks in that fixed list are evaluated jointly or use old products. The lower bounds are field-independent; characteristic zero and sufficiently large finite fields attain them.

For square n and a power-of-two tile width k dividing n, use ordinary recursive Strassen inside all k×k tiles. Its retained base count is R=(n/k)^3·7^log₂(k). When f≤n/2:

- The exact fixed worst count is **R+2fn**.
- A correcting controller uses **R+fn** on a clean run and at most **R+fn+fk** in the worst case.
- Every correcting controller in the bilinear-feedback model needs at least **R+fn+f** in its worst case.

Thus choosing n/k of order log n gives a factor-two separation in *redundancy*: the fixed overhead is 2fn and the adaptive overhead is fn·(1+o(1)). The retained base is n^(log₂7+o(1)), so the separation is within the Strassen exponent. It does not halve the total multiplication count, and it is not an ordinary-rank improvement.

## A general lower bound for adaptive completion

Call d_f the smallest number of extra fixed bilinear measurements sufficient to detect f faults on the all-zero transcript of a preserved product circuit. Equivalently, erasing any f measurements from that transcript's list must leave every desired output in their span. This equivalence and the abstract bilinear-input model are described in JOINT-STRASSEN.md.

Every adaptive f-fault correcting controller has worst extra cost at least d_f+f. On the all-zero path, it must first execute at least d_f extra measurements. Look at the prefix through exactly d_f−1 of them. There exists an abstract bilinear input X with nonzero desired output whose prefix measurements can all be made zero by at most f faults. Otherwise that prefix would already detect f faults. Have the controller continue from this identical prefix, using the true responses on X for all later products.

If the claimed worst budget was at most d_f+f−1, at most f further product responses occur. Now instead start with X=0 and no faults in the prefix. Use at most f faults on those final responses to imitate the continuation on X. The two complete observed paths are the same, including any branch choices and stopping point, while their correct outputs differ. This is impossible. The argument allows arbitrary jointly evaluated rank-one checks and arbitrary postprocessing of the measured values. It does not grant feedback from the raw factors or fault-free nonlinear recomputation outside the measurement model.

## Why only one inner chunk can need follow-up

Partition the contracted index into chunks. The answer is the sum of their matrix products. A chunk of width k has its own output contributions from its original products. Independently evaluating a scalar rank-one contraction of that chunk uses exactly k extra products. Its measurement failures affect no other chunk's syndrome.

Choose 2f possible contractions for each chunk using the generic rank construction in JOINT-STRASSEN.md. For any prefix of q of these checks, measurements are injective on the relevant output corrections of every union of at most q main or check-only directions. A failure during one of the checksum multiplications appears only on the axis for its own measurement. The construction works for blocks in an algebra over the field.

First evaluate exactly f checks on each chunk. For chunk j, find a compatible explanation with the smallest number m_j of faulty main or auxiliary directions. The original physical faults always give an explanation, so the sum of these minima is at most f. Put M=Σ_j m_j. Any globally feasible explanation for chunk j has at most f−M+m_j faults there, because all other chunks need at least their minima.

If two locally compatible explanations disagree on the output correction, their combined support sizes must be at least f+1 at this prefix. Compare the chosen minimal explanation with any feasible alternative. Their combined size is at most f−M+2m_j. Thus the output correction for chunk j is already determined whenever 2m_j≤M. Only a **strict majority of the observed minimum fault count** can remain ambiguous, and at most one chunk has such a majority.

If one chunk remains, the other chunks' corrections are already determined. Let b=f−Σ_{l≠j}m_l. Extend that chunk alone to max(f,2b) checks, using its same fixed family. Its at-most-b actual faults are now correctable by the prefix rank condition. A check can still fail while executing this extension; the bound includes those late failures. This adds at most f scalar checks in one chunk, never f in every chunk. For uniform width k, total extra product cost is at most fn+fk, and the clean cost is fn. For unequal widths, replace k by the largest width.

## Exact fixed comparator for the tiled fast circuit

For each inner chunk and one fixed output column tile, use the k right test vectors from the local Strassen selector. Each activates k products per row tile, so the global active group has n products. Its output columns are independent because they are independent inside each local tile and disjoint across row tiles. The active groups are disjoint, and the union of their left factors forms a basis across all input row/inner tiles. There are n such groups. Thus the joint selector gives the lower bound 2fn on fixed correction, and fn on detection, for f≤n/2. The generic independent scalar checks attain those fixed counts over characteristic zero.

For width k=1 this is the classical circuit. The adaptive upper is fn+f, exactly matching the general adaptive lower. For rectangular classical products the detection bound uses the left or right selector and only needs f≤max(m,p). The corresponding fixed optimum has the smaller claimed range 2f≤max(m,p).

## Exact replay

    python3 -B adaptive_chunk_online.py

The replay performs actual matrix multiplication on noncommuting 2×2 rational blocks. It includes two faults within one chunk, faults in different chunks, and mixed earlier/later faults inside the chosen adaptive branch. Cases with different active chunks stop after the prefix; a single majority can reach the worst count. At n=4,k=1, f=2, the exact maximum is 74 products rather than 80 fixed. At n=4,k=2, the verified adaptive maximum is 68 rather than 72 fixed. At n=8,k=2 it is 468 rather than 480 fixed. In the last two cases these are witnessed upper bounds, not asserted exact adaptive optima.
