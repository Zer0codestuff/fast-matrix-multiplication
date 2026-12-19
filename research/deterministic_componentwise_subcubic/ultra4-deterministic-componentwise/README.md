# A deterministic truly subcubic route to componentwise matrix multiplication

Given ordinary signed matrices A and B, produce Ĉ such that for every entry
     
    |Ĉ_ik − (AB)_ik| ≤ 2^−p (|A||B|)_ik .
     
Entries are stored by a signed binary significand and a compressed integer exponent. We charge operations on their bit representations, and do not expand a number according to its exponent's magnitude. The theorem below allows polynomially bounded exponent *values*, a much wider range than ordinary fixed IEEE formats. The endpoint p is the requested number of accuracy bits, not an assumed bound on the significance of the true result relative to possible signed cancellation.

**Deterministic algorithm.** Using the all-edges Exact Triangle machinery in Alman and Vassilevska Williams's October 2026 preprint, the bound is
     
    Õ(n^2.99825 (b+W) + n^2.94 P W),
     
for square n by n inputs with O(log n)-bit exponents, W = O(p+log n), b=O(log n), and effective significand precision P=p+4. Reading input significands takes its own cost if they are longer. Thus it is **Õ(n^2.99825)** for polylogarithmic accuracy bits, and **Õ(n^2.99925)** even for p ≤ n^0.001. The external triangle theorem is cited, not reproved or executed; the new weighted-count and numerical composition and all reduced exact operations are proved here. This is not a practical implementation speedup or a better algebraic exponent for unrestricted ordinary multiplication.

[An optional batched interval refinement](INTERVAL.md) preserves this exponent for polylog precision and reduces the growing-precision sparse-oracle term from W+1 to √(W+1). The base theorem does not depend on it.

A more conservative route, using only the ordinary exact max-plus theorem in the same preprint, plus a separate count recovery and residue-window construction, gives **Õ(n^2.99985)** for polylog precision. It checks the qualitative result even without modifying the all-edges triangle proof. See [the oracle equivalence and conservative bound](ORACLE.md).

## 1. Reduce the numerical work to a short, signed weighted window

Truncate each nonzero input significand toward zero to P=p+4 bits, then pad it with trailing zero bits if needed. Store it as a signed integer U (respectively V) of magnitude in [2^(P−1),2^P), and store the usual integer exponent X (respectively Y). The truncated values are U·2^(X−(P−1)) and V·2^(Y−(P−1)); a zero input has absent exponent. This preserves signs and support. The componentwise change in the true product is ≤2·2^(1−P)(|A||B|)_ik ≤(2^−p/4)(|A||B|)_ik: each magnitude product has lost at most the sum of its two relative truncations.

Let M_ik=max_j(X_ij+Y_jk), dropping absent terms, and set W=p+ceil(log₂ n)+3. For each d=0,…,W compute a target equality sum:
     
    H_d(i,k) = Σ_{j: X_ij+Y_jk = M_ik−d} U_ij V_jk.
     
These are signed weighted counts, not rounded floating values. Accumulate the retained head exactly as the integer
     
    Z_ik = Σ_{d=0}^W H_d(i,k)·2^(W−d),
     
then apply exponent M_ik−W−2(P−1). All this takes O(P+W+log n)-bit registers per exact accumulator, independent of the exponent spread. The exact product of magnitudes of the truncated inputs is ≥2^M at this output, from a maximizing term. Every omitted term has magnitude <4·2^(M−W−1), so the entire tail is ≤(2^−p/4) times that product of magnitudes, and hence ≤(2^−p/4)(|A||B|)_ik. Rounding the head once to P-bit precision adds at most 2^−P(|A||B|)_ik. The three errors sum to less than the requested 2^−p scale. If there is no support witness, return zero exactly; if retained signed terms cancel, their cancellation is computed exactly before final rounding.

## 2. Simultaneous integer maximum using all-edge equality

An equality query takes exponent matrices X,Y and a target matrix J. It asks for every (i,k) whether there is j with X_ij+Y_jk=J_ik. This is the all-edges form of Exact Triangle: assign X and Y to the two incident tripartite edges and −J_ik to the closing edge. Missing terms or targets may be skipped. To use a complete-graph oracle, if finite edge values are bounded by R, assigning +3R+1 to every missing edge makes any triangle containing one strictly positive; it cannot produce a fake exact zero.

Translate all finite values of X and Y by a known nonnegative integer so both matrices are nonnegative. Process the binary prefixes of these integers. The all-zero leading prefixes give optimum zero wherever there is support; one equality query identifies support. When one more bit is exposed, each summed value becomes twice its old value plus 0, 1, or 2. Therefore a pair with old maximum M has new maximum among 2M, 2M+1, 2M+2, and is guaranteed to reach at least 2M. Use two all-edge equality queries at the latter two per-output targets, choose the largest successful one, and subtract the initial translation when done. A supportless output stays absent. This uses O(b) calls, where b is the bit length of the exponent integers, with weights still polynomially bounded. It makes no comparison between a floating logarithm and a threshold.

## 3. Weighted all-edge equality at the Exact Triangle exponent

Use [Alman and Vassilevska Williams, arXiv:2610.06783v1](https://arxiv.org/html/2610.06783v1), Theorems 17 and 19 and §6. The proof of Theorem 17 assigns each pair (i,k) to a unique residue chunk and partitions the middle indices j into disjoint pieces. After a deterministic choice of a prime, the sparse-triangle oracle identifies precisely which pair/piece combinations contain at least one modular match. Let F be the global number of nonzero triangles whose weights sum to zero only modulo that prime. Their choice gives F=O(n³ log n/√D), with the weight bit-size constant hidden here. Each accepted piece has size s=O(√D/g). Their algorithm and §6 note already give the all-edges detection result by scanning per pair, not stopping globally.

Modify **only** the recovery stage. For each output pair, scan accepted pieces until either all are exhausted or t=ceil(n^3/4) true equality witnesses have been recorded for it. Never scan a piece twice for a pair. A scanned piece giving no true hit contains a false positive; those false positives can be assigned injectively to failed scans because chunks and pieces are disjoint at this level. At most n²t further scans yield a true hit, since each such scan records at least one previously unrecorded index and scanning stops at t. Thus the comparison work is
     
    O((F+n²t)s).
     
Take the source's stronger parameter regime D≈n^(1/18), g≈D^0.0315; the first cost is Õ(n^2.99825), and the second is O(n^(2.75+1/36−0.00175)) < O(n^2.777). The construction, prime selection and sparse oracle calls are unchanged and cost Õ(n^2.99825) in Theorem 19. Exponents are polynomially bounded, so the hash and exact tests use O(log n)-bit words throughout.

For a pair whose scan ends with fewer than t witnesses, evaluate and sum all its known weights U_ij V_jk exactly. For every other pair we have a t-element set of genuine witnesses. Pick greedily a hitting set of O((n/t) log n) indices for all these lists. At each step some index hits at least t/n of the uncovered lists, because each list has t distinct indices. The greedy process and assigning one selected pivot to each pair take Õ(n² t) time using incidence lists and a priority queue.

For each selected pivot j0, form difference labels
     
    L_ij = X_ij−X_i,j0,     R_jk = Y_j0,k−Y_jk.
     
Apply weighted equality product: for every (i,k), sum U_ij V_jk over j with L_ij=R_jk. For each pair assigned to j0, this condition is exactly X_ij+Y_jk=J_ik because j0 is a **verified witness** at that target. Missing edges are excluded before any label comparison. This is the Fredman-pivot identity used for unweighted counts in [Chan, Vassilevska Williams and Xu, Lemma 8.1 and §4](https://arxiv.org/html/2303.14572#S8.SS1), now with signed multiplicative weights.

Weighted equality is deterministic in Õ(n^((3+ω)/2) P) bit/word cost for P-bit weights: group the 2n labels per middle index. Enumerate pairs of occurrences of labels of total frequency below s0; cost O(n²s0) weighted operations. For each frequent (j,label) make one column/row with the corresponding signed input weights. There are O(n²/s0) such columns/rows, so a product over all of them costs Õ((1+n/s0)n^ω P), splitting the inner dimension into n-sized pieces. Balance s0≈n^((ω−1)/2). Use any fixed rational bilinear matrix multiplication method achieving exponent below 2.38; fixed-size rules give O(P+log n)-bit intermediate quantities after O(log n) levels, and exact integer/rational operations use Õ(P+log n) bit time. Equivalently, compute the weighted sums modulo a power of two large enough to recover the signed integer of size at most n 2^(2P). With O~(n/t) pivots the dense term is Õ(n^2.94 P), and sparse weighting and hit bookkeeping are smaller. Dense weights may cancel; only the **exponent** labels, not the signed products, select witnesses.

Combining the O(b) simultaneous maximum calls and W+1 weighted equality calls proves the claimed running time. Each weighted equality is at its own per-output targets, so there is no need to identify or enumerate a potentially cubic number of tied contributions in the dense case.

## Attribution and scope

The published-in-2026 preprint already explicitly derives truly subcubic witness counts for min-plus products via earlier counting reductions. Do not claim a new min-plus or standard Exact Triangle algorithm. The statement here is the **signed weighted all-target extension with explicit full-exponent accounting and the deterministic compressed-exponent componentwise ordinary algorithm**. The modular part is inherited verbatim as a proved external theorem, with a different recovery rule after oracle outputs. The fixed-tolerance randomized [earlier packet](../ultra4-componentwise-equivalence) remains valid; its old prose about an ongoing APSP conjecture has been superseded by the cited October 2026 primary result. No unconditional hardness claim follows from the present reductions. See [the prior-art note](PRIOR-ART.md) for precise distinctions.

## Reproduction on a small exact oracle

Run `sh replay_all.sh`. The transparent reference implementation uses exact, brute-force oracles on small inputs rather than running the external subcubic triangle algorithm. It checks every full prefix against direct max-plus (45,600 output-prefix values), exhausts 46,875 residue-window cases, and verifies 535 compressed head-digit recoveries at exponents near 10^81. On signed cases with exponent magnitudes near 10^62 it independently checks 12, 53, 211 and 509 requested accuracy bits using rational intervals that bound unmaterialized reference tails. All 32 structurally zero outputs were exactly zero. The first three cases exercise dense greedy pivots and both weighted equality blocks; all four exercise modular false positives and the injective failed-scan check. The replay verifies the resulting mathematics and integer data flow, not compute speed or the full external preprint.
