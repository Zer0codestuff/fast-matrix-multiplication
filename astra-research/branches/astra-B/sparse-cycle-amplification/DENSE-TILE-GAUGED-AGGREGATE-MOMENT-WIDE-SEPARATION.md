# Aggregate moments of one tile remove the small-rectangle restriction

Local strengthening of DENSE-TILE-INDEPENDENT-RELABELINGS-NO-SHEETS-SEPARATION.md; same graph sampler, arithmetic architecture and scoped physical dense-call comparison, but stronger probability lemma and width. No repeated sheets. Let s/log₂ m→∞, s≤m/120, Q=2^m, D=2^s, N=QD, E=Q²D. For any fixed 0<ε<1, put

    h = min((1−ε)s, .005m−.30s).

With probability 1−o(1) over one connected random local lift H and independent macro-pair vertex relabelings, the selected mask simultaneously for all integer w≤2^h has Ω_ε(E·max{1,w s/m}) physical dense-call cost (sharp Θ(Ew) for positive fixed s/m, not an unrestricted lower bound). Every sampled mask is connected, simple and Q-regular and has all-ring ordered work O(E) with at most E+O(E·2^(−m/6000)) paired products. Uniform setup and exact bounded-integer O(E) Word RAM follow on the same ledger as before. In the range s≤m/260 and fixed small ε this allows widths approaching D itself on the exponent scale; beyond the intersection the second width constraint controls the gain. This is not a twofold comparison of time with a generic selected-entry routine and not a result on affine masks. No new square FMM exponent is claimed.

## 1. A better probability proof: aggregate *before* selecting H

Write n₀=BD with B=2^floor(m/10). Sample H as the unconditioned independent random D-permutations on every edge of K_{B,B}; at the end condition by re-sampling until connected, as in the previous note. Conditioning at most doubles any failure probability when m large. For fixed physical subsets L,R within the *local* tile H and any selected ordered pairs F⊆L×R, let k=|F|. In each projected base pair, if its constraints are consistent, r distinct requested tag positions require r distinct image tags, r≤D. Their probability is 1/(D)_r. Independently across projected base keys,

    Pr_H(F⊆H) ≤ (e/D)^k       for all k, all L,R,F.

Indeed the first r descending factors of D! have geometric mean at least the mean of all D factors, so (D)_r≥(D!)^(r/D)≥(D/e)^r (using log D!≥∫_1^D log x dx). Inconsistent constraints have probability zero. The same edge repeated across factors is excluded because F is a subset of a simple rectangle. This estimate does **not** assume k<D or a bound on either side size.

For fixed integers 1≤a,b≤n₀ and 1≤k≤ab let

    F_{a,b,k}(H) = E_{uniform a-set L, b-set R} binom(e_H(L,R),k).

The two sets are independent and sampled without replacement. Summing the probability bound over all k-edge subsets of a rectangle proves

    E_H F_{a,b,k}(H) ≤ binom(ab,k)(e/D)^k.

Put p=D^(−1+ε/2), η=ε/8 and k₀=ceil((16/ε) ln(n₀)/ln D). For k≥k₀, Markov bounds the probability the single realized H violates F_{a,b,k}≤binom(ab,k)p^k by ((e/D)/p)^k≤D^(−3 ε k/8) for large D. There are at most n₀^4 choices of (a,b,k) and the threshold contributes ≤n₀^−6, so failure ≤n₀^−2. This argument aggregates over all edge patterns, not tests them individually at large k.

For k<k₀, use the earlier argument only at these small k: for each bipartite graph F with k edges and no isolates, the average over H of its injective placement density is ≤(e/D)^k. There are at most (ek)^k patterns by choosing k edges in a labeled k×k array and discarding isolates. With Markov threshold (2 e k D^η · e/D)^k per pattern, total failure is bounded by Σ_{k≥1}(2D^η)^−k=O(D^−η). Since k₀=O_ε(m/s)=D^o(1) by s/log m→∞, the threshold is ≤p^k for every k<k₀ when sufficiently large. Thus all individual small patterns have the required p^k bound. It implies all small factorial moments for every a,b by expanding their sums over occurrences. k=0 is exact without probability. Combining the two ranges and then conditioning on connectivity, the very same realized H obeys

    F_{a,b,k}(H) ≤ binom(ab,k) p^k     for all local sizes a,b,k

with probability 1−O_ε(D^−η+n₀^−2). This does **not** assert all individual large-pattern densities ≤p^k; the aggregation is essential and only the stated inequality is used. There is no counting postprocessing of the sampled H.

## 2. Macro gauges and simultaneous all-size rectangle envelope

As before, M=Q/B on each side, with BD vertices in each macro group. In each of M² macro pairs relabel the two full vertex sets of the one H by independent uniform bijections, separately across pairs. Conditional on the fixed H, for any fixed physical rectangle A×B' and local size a_I=|A∩I|, b_J=|B'∩J|, its tile count X_{I,J} is distributed like e_H(L,R) for the corresponding sizes. The counts across macro pairs are independent even when their physical endpoints coincide, since the *bijections* are independent. If a local size is zero its contribution is zero. For real z≥1 the complete binomial expansion and §1 give

    E[z^(X_{I,J}) | H] = Σ_{k≥0}(z−1)^k F_{a_I,b_J,k}(H)
                       ≤ (1+p(z−1))^(a_I b_J).

Hence with z=1+1/(p w), the product over all macro pairs gives E[z^X | H]≤exp(|A||B'|/w). The same Markov and union proof as before now works at **all sizes directly**, with failure O(N^-13) after union over w≤2^h. Thus throughout the physical graph

    e(A,B') ≤ [|A||B'|/w+8(|A|+|B'|) ln(2N)]/ln(1+D^(1−ε/2)/w).

There is no almost-independent estimate for different tested rectangles; no such assumption is needed in the union. There is also no loss from cutting large rectangles into small sets. Since w≤D^(1−ε), the denominator is at least (ε/2)s ln 2. Charge each coordinate-preserving dense call as in the preceding note: max(ab,ah,bh) must be paid for its full dense format and it covers at most e(A,B') min(w,h) lane-rank units. The per-call efficiency is O_ε(m/s), so Ew required units prove the comparison. Independently all E output dimensions must be spanned. Connectivity, simplicity and degree do not require the probabilistic lemma.

## 3. Wider arithmetic ledger, same representation

Use L=floor(m/10), d=2floor(h+.0002m), k=2^d, and the same original conditional-expectation binary code and signed tape. Rounding is uniform over all w≤2^h. Shared product deficit d/2−log₂ w≥.0002m−O(1). Since h≤min(s,.005m−.30s), h≤(.005/1.30)m, we have d≤.0081m. Thus label slope availability w−1≤2^(d/2) is eventual and the separate shared decoder cutoff loss ≤.0081² m/2+O(1) < .00003281m+O(1). Main decoder row exponent n=2L+s and column exponent 2(m−L); its bank input deficit is

    c0 L − d − 2 log₂ w − s
    ≥ .0415m−O(1) − 4h − .0004m−s
    ≥ .0211m+.20s−O(1).

Here c0=log₂(4/3)>.415 as previously. Its loss is at most

    n²/(2m+s) ≤ .020m+.20s+s²/(2m) ≤ .020034723m+.20s.

Both gaps are constant on the logarithmic scale m. The two pregates have much greater deficit L−log₂ w. All linear coefficient matrices still come from the **same H** and are compiled with the pinned primary Integral/Uniform thin theorem, fixed coefficient leg central over the data ring; only physical addresses depend on the independent gauges. Input dimensions, one common H template, exact private/shared/bank/bad products, and deterministic setup (plus H and gauge sampling) stay within previous O(E) estimates. The relative bad and bank budgets decay faster than the shared deficit .0002m, which yields E+O(E·2^(-m/6000)). For ε tiny the probability thresholds grow, but normalized arithmetic gaps stay uniformly positive even as ε tends to zero through fixed parameters. No implementation-time parameter sets ε=0.

Prior context remains the original note's primary comparison to Uznański, Alman–Vassilevska Williams and Karingula–Lovett. Here the change is a more powerful elementary existence/sampling lemma for the independent relabeling ensemble, not a new selected-entry multiplier independent of its structural repeated *local tensor*. The original packed no-sheet corollary (local-H edge × packed macro indices) applies with the same widths: only O(log m) column bits are lost, inputs are gathered per raw tile at cost O(Ew/B)=o(E/log N), and outputs need not be scattered into lists of explicit physical addresses.
