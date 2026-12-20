# Verification of the 2.9963432 componentwise bound

Private report, 19 December 2026. Target [proposed adaptation](../astra-four-assessment.md), SHA-256 `58963e652167070ac364bd929b536c459a8083748d157b81eee29671b7e3a91d`. Original [numerical reduction](../../../astra-research/branches/ultra4-deterministic-componentwise/README.md). This is a separate derivation and independent implementation of the new checks by the same assistant that proposed the adaptation. It is not an external referee report.

**Verdict.** The adaptation works assuming the thin integer matrix product data structure of [Alman and Vassilevska Williams, v1, Theorem 30 and Corollary 31](https://arxiv.org/html/2610.06783v1#S4). The numerical exponent follows from the actual parameters of [Saha and Ye, v1, section 3, in particular Claims 3.5 and 3.6 and Lemmas 3.7, 3.12 and 3.13](https://arxiv.org/html/2610.20297v1#S3). Their abstract rounds the exponent to 2.9964. The weighted listing argument below needs access to their proof. A black box returning a Boolean per output does not suffice.

## Statement and machine model

Let n be the order of the two square input matrices. Each entry is zero or a signed normalized binary significand with a separate binary exponent of magnitude at most n^O(1). Let the requested precision p≥1 be an integer bounded by a fixed polynomial in log n. Use deterministic random access, with O(log n)-bit addresses and word operations charged their bit cost up to polylogarithmic factors. Exponents are unrestricted within the stated bound and no output is flushed to zero for being too small. Charge longer input reading or normalization separately.

In this model the following cost and forward guarantee hold simultaneously, subject to the external data structure above.

    time = Õ(n^2.9963432)
    |Ĉ_ik − (AB)_ik| ≤ 2^(−p) Σ_j |A_ij B_jk|   for every i,k.

The bound permits relative error larger than 2^(−p) after cancellation. No statement about practical crossover, a sequential tape model, or a smaller exact bilinear rank follows. All Õ factors below are polylogarithmic. Pad n up to a power of two using absent entries. All logarithms of sizes below are base two, and ln denotes the natural logarithm.

## 1. Independent count of the work after changing the stopping rule

For each pair i,k let Δ_j=X_ij+Y_jk−J_ik. We need the first T=ceil(n^(3/4)) indices j with Δ_j=0, or all such indices if fewer. Replace absent X,Y by 4R+1 and absent J by −4R−1 where R≥1 bounds the finite data. No equality is introduced. Add 4R+2 to both input matrices and twice this to J. This preserves all differences and fits positive polynomial ranges [U],[2U], for instance with U=16R+10. Use the same convention in every equality call.

Set e=0.056, γ=0.0653, δ=eγ=0.0036568, t=8. Choose a power of two B of order n^(e/2)/√log U and prime scale P of order B log U. Choose the constant in P large and the one in B small enough for 2BP≤n^e. Set h=ceil((δ/8)log n), so h≤log B for sufficiently large n. Smaller instances can use direct computation. At level ℓ=0,…,h each aligned block has width b_ℓ=B/2^ℓ. It passes if each of eight primes chosen at that level has at least one modular witness. The eight witnesses can differ.

Visit the roots in order and search passing blocks depth first, finishing each subtree before its next sibling. At a passing leaf test each difference exactly. Append an index only on exact equality and halt the pair immediately at T hits, even mid-leaf. Never rescan a position. Every true witness survives every ancestor. This shows completeness below the cap.

**True blocks.** At any given level, charge each visited block containing a true witness to the first such witness reported during that visit. The charge exists even on the final unfinished path, since the traversal can stop there only at a hit. It is injective at the level by disjointness. Thus the number of visited true blocks there over all output pairs is at most n²T. The argument would fail for a search that entered many true siblings speculatively before producing any hits.

**False blocks.** Let F_p count indices in a block with nonzero Δ_j divisible by p. Let Φ_ℓ sum the product of these eight counts over *all* pairs and level-ℓ blocks. Every passing block with no exact witness contributes at least one. This includes false children of true parents and ignores which subtrees were reached. Section 2 below gives Φ_ℓ=O(n³/(B 2^(7ℓ))). A rejected block still costs a query. Count it via its parent, never via its own potential.

Consequently root tests are at most n³/B. At depth ℓ≥1 tests are at most twice (n²T+Φ_(ℓ−1)). The final exact comparisons are at most b_h(n²T+Φ_h). In particular the entire new true-leaf work costs Õ(n^2.778), and false-leaf work costs O(n³/2^(8h)) ≤ O(n^(3−δ)). This establishes the modified traversal count independently of the cost per query. Processing levels in bulk without a cap per pair would lose the bound.

## 2. Global choice of primes and a bit-cost check

At each level, choose eight distinct primes from [P,2P] by the deterministic method of Saha and Ye. For a selected prefix of s primes write Φ_s for the potential with just these factors at this level. At s=0 it counts at most n³/b_ℓ triples of output pair and block. Each extension of a counted tuple has at most b_ℓ choices, and each nonzero difference has at most O(log U/log P) prime factors of size ≥P. The interval has Ω(P/log P) primes for large P. Thus some next prime reduces the potential by a factor at most O(b_ℓ log U/P). A factor-two approximate minimizer suffices at each step since there are only eight steps.

For a concrete minimizer let H=ceil(log(4U)) and use the first 16H auxiliary primes q, all below P eventually. Write C_d for the count of all modular hits modulo d. For a trial list of r=s+1 primes, sum the product of (C_p−C_pq) over all pairs, blocks and auxiliary q. Each tuple of false hits contributes once for each q avoiding all its differences. At most rH auxiliary primes divide one of them. True hits cancel exactly. Dividing by 16H gives a score between Φ_r/2 and Φ_r. Minimizing this score gives the promised bound. Substitution of P=Θ(B log U) yields the global level estimate in section 1. Selection is completed before traversal.

**Alternative implementation of the score computation.** To check bit costs independently, expand the product by inclusion-exclusion. Each of its at most 256 terms uses moduli d_a equal to p_a or p_a q. Sum over ordered r-tuples of middle indices in a common block, allowing repeats. The inner dimension is at most n b_ℓ^(r−1). For each tuple encode the vector of residues of the X entries in mixed radix (2d₁,…,2d_r), using its index as the position of a single digit 1 in an integer. Do the same for Y. Take a digit base 2^w greater than the inner dimension. In a product each coordinate sum is ≤2d_a−2 so no radix overflow occurs. Summing products introduces no digit carries. Read the at most 2^r digits with coordinates J_ik mod d_a or that residue plus d_a, then sum across outputs. This counts exactly the tuples for that term. Inclusion-exclusion is performed after decoding.

The packed integers have Õ(P^r) bits. A fixed rational bilinear square algorithm of exponent below 2.4 suffices, using the classical [Coppersmith and Winograd bound](https://www.fing.edu.uy/inco/cursos/numerico/aln/winograd.pdf). Clear its fixed denominators, carrying a common multiplier per recursion level. Linear combinations grow by a fixed factor per level, so intermediates have O(input bits + log n) bits, with a final exact division by a common factor of O(log n) bits. Use Karatsuba multiplication with exponent log₂3<8/5. Splitting the inner dimension into square pieces, the time for all trial primes at this stage is at most

    Õ(n^2.4 B^(r−1) P^(1+8r/5)).

The worst r=8 costs Õ(n^2.9824), including the O(P) trials. Writing the two tables and reading the output digits fit the same allowance. The numbers of stages, auxiliary primes, levels and inclusion-exclusion terms cost polylogarithmic factors in total. This check needs no unit-cost operations on packed integers.

## 3. Uniform control of the thin-product calls

Fix c=21. For the AVW data structure define

    H(x) = −x ln x − (1−x) ln(1−x)
    θ = g ln 4 / ln(20/9)
    q(g) = (H(θ)+θ ln 9)/ln 4
    R(g) = ln 4 / (21 ln 10 − (21/2) H(1/21) − 20 ln 3 + g ln 4).

AVW Corollary 31 permits dimension D≤n^e when e<R(g). Its preprocessing and single query times are Õ(n²/D^g) and Õ(D^q(g)). The word-size argument after Theorem 30 uses O(log n)-bit integers. This is the external dependency. The verifier below does not reconstruct that data structure.

For a block, prime p₀ and target residue a, take inner columns indexed by (j,z), j in the block and z modulo p₀. The left indicator tests X_ij≡z. The right tests Y_jk≡a−z. Entry (i,k) of their product counts witnesses when a=J_ik mod p₀. Thus D=b_ℓ p₀ and one prepares O(nP/b_ℓ) products per level. Table construction costs O(n²P²) per level. All preprocessing is independent of which entries the search will request.

Let L=log n and g*=(δL+ℓ)/(eL−ℓ). One can select parameters from a fixed finite set entirely by rational arithmetic. Round 1.736107 g* upward to a multiple of 10^(−7) for θ. The interval checks give g*≤g≤g*+10^(−6) and g<0.075 for all sufficiently large n, since the limiting upper endpoint for g* is 9γ/(8−γ)<0.0741. This respects uniformity of the constants of Corollary 31. Also θ<0.131 and R(g)≥R(0.075)>0.05663. As D=Θ(n^e/2^ℓ), the preprocessing beyond table construction is

    Õ(n³ 2^ℓ / D^g) ≤ Õ(n^(3−δ)).

The remaining inequality has little numerical slack. The [verifier](verify.py) uses rational enclosures of logarithms, via the atanh series and a geometric tail. It checks q(γ)<0.43469, q′(γ)<5.4 and q(0.075)<1/2. For the derivative use ln(9(1−θ)/θ)/ln(20/9). By concavity of q and monotonicity on this interval,

    (eL−ℓ) q(g)
      ≤ (0.43469 + 5.4·10^(−6))eL + 5.4(1+γ)ℓ
      < (1/2−γ)eL + 6ℓ.

Hence the root and false-parent query cost summed over levels is bounded by

    Õ(Σ_ℓ [n³/(B 2^(7ℓ))] n^(e/2−δ) 2^(6ℓ)) = Õ(n^(3−δ)).

Replacing ℓ−1 by ℓ here costs a constant factor 128. For the new true-parent term use the simpler uniform bound D^q≤n^(e/2). Its total cost is Õ(n²T n^0.028)=Õ(n^2.778). This direct estimate avoids any reliance on a lower bound for the actual number of false positives, which may be zero.

## 4. Recovering all signed weights and the numerical product

For an exhausted list shorter than T, sum the actual integer weights U_ij V_jk. For capped lists, even those with exactly T hits, greedily hit the lists by middle indices. Some index hits at least T/n of the remaining lists, so O((n/T) log n) choices suffice. Decreasing incidence counts on deletion with a heap takes Õ(n²T) work. For a pair assigned pivot j₀, its equation is equivalent to

    X_ij−X_i,j₀ = Y_j₀,k−Y_jk.

The [Chan, Vassilevska Williams and Xu pivot trick, Lemma 8.1](https://arxiv.org/pdf/2303.14572#page=33) recovers every witness, including unvisited ones. For each middle j group the left and right labels, with their signed integer weights. Enumerate products directly for groups with total size less than n^0.70, costing O(n^2.70) per pivot. For the O(n^1.30) larger groups multiply the corresponding weighted columns and rows in square tiles, costing Õ(n^2.70) per pivot using exponent 2.4. Use only outputs assigned to that pivot. This costs Õ(n^2.95) over all pivots. Negative weights or cancellation never affect the witness search.

Recover each supported maximum M of exponent sums from nonnegative translated prefixes. Start with a support query on zero prefixes, retaining absence flags. After appending a bit the old maximum m becomes one of 2m, 2m+1, 2m+2. Test the latter two in parallel across output pairs and choose the largest successful value, falling back to 2m. Restore the translation. A supportless output is exactly zero. Use T=1 for these calls.

Truncate each significand toward zero to p+4 normalized bits. For each d from 0 to W=p+ceil(log n)+3 recover weighted sums at J=M−d. Accumulate them as signed integers with shifts W−d, restoring the common exponent at the end. Register lengths are O(p+log n). The input truncation costs at most 2·2^(1−(p+4)) of the absolute-product sum. The omitted tail costs less than 4n·2^(M−W−1), bounded by 2^(−p−2) times the absolute-product sum since that sum is at least 2^M. A final nearest rounding to p+4 bits costs at most 2^(−p−4) times the same sum. The total is at most 9/16 of the requested tolerance. This includes a head that cancels to zero. No materialization of the exponent spread is necessary.

There are only polylogarithmically many calls and all target magnitudes are polynomial. The largest exponent is 3−0.056·0.0653=2.9963432. This analysis does not extend the headline unchanged to polynomially many precision bits.

## 5. Reproduction and limits

Run in this directory with Python 3 and assertions enabled.

    python3 -B verify.py | cmp - expected.json
    shasum -a 256 -c SHA256SUMS

The [independent verifier](verify.py) has no imports from the original algorithm. The [recorded output](expected.json) includes the following evidence.

- Exact rational enclosures certify the numerical slack in the entropy and cost estimates.
- 187,500 traversals cover all six-position rows with five possible hit patterns for two primes, six caps, and two tree shapes. Some blocks have separate modular witnesses and no genuine one. The verifier checks the actual hit prefix, the false-block potential and the child-query and leaf charges. The count includes 49,497 traversals with multiple visited true blocks at a level.
- 4,797 target comparisons validate the packed digit calculation against direct modular counting for tuples of lengths one to three. The algebra above also covers length eight.
- A 17 by 17 adversarial instance makes every nonzero difference divisible by every trial prime. It checks 156 potential scores, 128 short lists, 161 capped lists, three pivots and 45 dense cancellations beyond the cap. This fixture uses a small auxiliary prime set with a verified per-difference divisor bound. Its deliberate collisions test correctness even with poor filters. It cannot demonstrate the asymptotic savings.
- The [original replay](../../../astra-research/branches/ultra4-deterministic-componentwise/replay_all.sh) separately passed the seven file checks, 45,600 prefix cells, 46,875 residue cases, 535 digit cases and the existing numerical fixtures.

The small replays replace expensive operations with direct exact arithmetic. Neither replay benchmarks large inputs or validates the external AVW theorem end to end. No publication priority or asymptotic optimality is inferred.
