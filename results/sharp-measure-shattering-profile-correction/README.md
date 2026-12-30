# Sharp measure-shattering-profile frontier for realizable online learning with full set-valued feedback

## 1. Main result and correction

We consider exactly the full set-valued feedback model and measure-shattering dimension of Raman, Subedi and Tewari, *Online Learning with Set-valued Feedback*, [COLT 2024, PMLR 247:4381–4412](https://proceedings.mlr.press/v247/raman24b.html), [arXiv:2306.06247v4](https://arxiv.org/abs/2306.06247). The learner sees the current context, chooses a distribution on labels and draws a private label, receives the whole acceptable-label set S, and loses one iff its drawn label is outside S. Realizability means one fixed h∈H predicts an acceptable label at every round. The adversary does not see the current sampled label, but may see its distribution. Our lower bounds use distributions over entire predetermined oblivious realizable streams, hence apply as well to that weaker adversary. This is not partial witness feedback, correctness-only feedback, a ranking preference model, or actual model training. All constructions are discrete and explicit.

Write D(γ)=MS_γ(H,S(Y)) for Definition 8 of that paper, for γ∈(0,1]. It is the largest depth of a complete tree branching over all prediction measures, with every branch edge an acceptable set of measure at most 1−γ and every path consistent with some h.

Let

    F_D(T) = min{ T, inf_{0<γ≤1} [γ T + D(γ)] }.

We prove the following complete **worst-case profile frontier**.

1. For every problem with this definition of dimension, the minimax expected realizable mistakes are at most F_D(T). This fixed-scale bound is already the correct single-scale bound in the cited paper (Lemma 19); we include its short direct proof.
2. For every finite or countable list of integers K_i≥2 (locally finite at finite K), there is an explicit set-feedback problem whose ordinary hypothesis labels at each context have cardinality **two**, and whose exact profile is D(γ)=#{i:1/K_i≥γ}. Its minimax expected realizable mistakes, for every T, are at least c F_D(T), even obliviously, for an absolute c>0. Thus the fixed-scale upper is worst-case optimal up to constants given the full scale profile. In particular it cannot in general be replaced by an integral substantially smaller than it.
3. For any prescribed locally finite nonincreasing step profile with positive real breakpoints a_i∈(0,1], rounding each to a reciprocal integer in [a_i/2,a_i] realizes it within a factor two in scale, preserves F up to constants, and attains that rate. This gives the sharp profile-only answer beyond any one power-law exponent.
4. In one bank of size K, with exactly two constant hypotheses, the exact minimax value against an oblivious adversary (and also a nonanticipating adaptive adversary) is

        V_K(T) = [1 − (1−2/K)^T]/2.                     (1)

   Here MS_γ=1 for γ≤1/K and zero otherwise. At T=K, V_K(T)≥(1−e^{-2})/2, but the integral term claimed in the cited paper's Theorem 13 is at most 1/K. Consequently no universal constant in that printed theorem can exist.
5. The failure is polynomial in horizon for a **single fixed countable problem**, not only a constant-factor failure across examples: for every p>0, take banks K_i≈i^{1/p}. The exact profile is D(γ)≈γ^{-p} at small γ, and the minimax rate is Θ(T^{p/(p+1)}). For 0<p<1 the printed Theorem 13 and Lemma 20 instead imply a bounded-in-T rate. At p=1 the printed upper is O(log T), whereas the true worst profile rate here is Θ(sqrt T); for p>1 its exponent is strictly smaller than the true one.

The claimed upper of [COLT24 Theorem 13 and Lemma 20, pp.9,20](https://proceedings.mlr.press/v247/raman24b/raman24b.pdf) is C inf_γ[γT+∫_γ^1 MS_η dη], with an absolute C. We give an elementary explicit contradiction and a sharp replacement, including an explicit failure of the multi-scale measure selection argument in Appendix C. We do **not** dispute the qualitative learnability criterion, the valid single-scale lemma, or unrelated results of that paper. In particular the latter already uses large complement label sets to separate deterministic and randomized learnability; our construction differs by using two candidate hypotheses per disjoint finite label bank and calculating the entire scale profile and horizon value.

Prior gate: the primary COLT version and latest arXiv v4 (June 18 2024) contain the stated upper and Appendix C argument. Direct current searches through Dec 30 2026 for its theorem/Lemma 20, measure shattering integral corrections and errata found no equal-scope correction. [Shao et al., arXiv:2601.21462v1](https://arxiv.org/abs/2601.21462) is a different partial-witness set-realizability model, not the full-set model here. [Raman–Subedi–Tewari, ALT 2025, A Unified Theory of Supervised Online Learnability](https://proceedings.mlr.press/v272/raman25a.html) develops a sequential minimax dimension for bounded losses; our explicit profile counterexample and sharp worst-profile replacement concern specifically the COLT24 measure-shattering dimension. No empirical model, decoder or hardware speed claim is made.

## 2. General valid upper

Fix γ>0 with D(γ) finite. Maintain the nonempty set V of hypotheses consistent with all revealed acceptable sets. At a context x and rank s=MS_γ(V), there is a prediction measure μ such that for every feasible acceptable set S (V_S={h∈V:h(x)∈S} nonempty) with μ(Y\S)≥γ, its subclass V_S has rank <s. Otherwise every μ has a feasible S with measure miss≥γ and subclass rank ≥s, so at x one could attach a depth-s shattered tree on every μ-branch to form a depth-(s+1) tree, a contradiction. When s=0 this same statement says all feasible S have miss<γ. The depth zero case uses nonempty V. Play the selected μ and update V→V_S for the observed set. Rank never increases and a round with miss≥γ decreases it by at least one, at most D(γ) times in total. All other rounds cost <γ in expected loss; high-loss rounds cost ≤1. Thus the expected number of mistakes is at most γT+D(γ), even for nonanticipating adaptive inputs. The trivial T bound is always available, giving F_D(T). This is the single-scale RSOA bound of Lemma 19, with the dimension and horizon conventions made explicit.

The issue is whether an integral can improve this bound in general. The remaining sections show the answer is no, in a strong profile-by-profile sense.

## 3. Bank construction and exact measure-shattering profile

Take disjoint finite label banks B_i of size K_i≥2 indexed by a finite or countable context set I; choose two distinct designated labels a_i,b_i within each bank. Let Y be the disjoint union of all banks (discrete σ-algebra). Define the global permissible feedback family

    S(Y) = { B_i minus {j} : i∈I, j∈B_i }.

Let H contain every independent choice of a candidate label at each context i, i.e. every function h such that h(i)∈{a_i,b_i}. H does not need to be countable when I is infinite; the fixed countable sets X=I,Y and their discrete measures suffice. At context i, only sets from its own bank can be feasible in a realizable stream, since every hypothesis label there is in that bank. Revealing a set that excludes a filler (a label other than its two candidates) preserves both candidate choices; excluding one candidate fixes the other. Thus every nonempty version is again an independent product of unfixed (two choices) and fixed (one choice) coordinates.

For any version V and scale γ∈(0,1], define n_γ(V) as its number (possibly infinite) of unfixed coordinates i with 1/K_i≥γ. We prove exactly

    MS_γ(V,S(Y)) = n_γ(V).                              (2)

**Lower.** Pick any finite number of those distinct active unfixed coordinates and use them in a fixed order as tree contexts, branching over all measures at each one. Every measure μ on the entire Y has, at coordinate i, a set of form B_i minus {j} with miss at least 1/K_i: writing u=μ(B_i), max_{j∈B_i} μ(j)≥u/K_i, the miss of that set is 1−u+max_j μ(j)≥1−u+u/K_i≥1/K_i. All such sets leave at least one of the two independent candidates. Thus every root-to-leaf choice of sets has a witness h, and every edge miss≥γ. Arbitrarily large finite selections give infinite rank when the count is infinite.

**Upper.** On any purported shattered tree, follow at each node the edge of a particular measure as follows, maintaining its nonempty version. For a fixed coordinate, choose its known label as a point mass: all feasible sets have zero miss, impossible at γ>0. For an unfixed coordinate with 1/K_i<γ choose the uniform distribution on B_i: every feasible set misses exactly 1/K_i<γ, impossible. Otherwise choose probability 1/2 on its two candidates. Any feasible feedback with miss≥γ must exclude one of them (filler exclusions have zero miss), hence fixes an active coordinate and lowers n_γ(V) by one. This describes one actual path in a tree which branches over all measures; if n_γ(V) is finite its depth is at most that count. Equality follows.

In particular the initial dimension profile is exactly D(γ)=#{i:1/K_i≥γ}, even for an infinite product. This exact formula uses the paper's measures on all Y, not measures artificially restricted to the version's possible labels.

## 4. One-bank exact minimax and an oblivious lower for arbitrary allocations

Take first one bank B of size K with exactly two constant hypotheses a,b. The sequence is realizable iff at least one designated label is never excluded. Consider this predetermined random input distribution: choose a hidden candidate U uniformly from {a,b}; in every round independently choose the excluded label j according to the following distribution conditional on U:

* the *other* candidate has probability 2/K;
* each of the K−2 fillers has probability 1/K;
* U is never excluded.

These probabilities sum to one, including K=2. Reveal the set B minus {j}. This distribution is supported entirely on realizable streams with the same hidden U.

Until the other candidate has first been excluded, all observed exclusions are fillers, which have exactly the same probability for either value of U. The posterior on U is therefore still uniform. Conditional on such a history the next excluded label is uniform over all K labels: each filler has probability 1/K and each candidate has probability (1/2)(2/K)=1/K. Any randomized prediction, even improper (and even allowed labels outside B, which lose with probability one), has conditional expected loss at least 1/K. The probability of no revelation in the first s rounds is (1−2/K)^s, independent of learner choices. Thus for t rounds the expected mistakes of every learner are at least

    (1/K) Σ_{s=0}^{t−1}(1−2/K)^s
      = [1−(1−2/K)^t]/2 = V_K(t).

No adaptive hidden target or observation of sampled actions was used. Marginalizing over the prior, some fixed legal input has at least this expected loss.

This is also the exact finite-horizon minimax against the strongest nonanticipating adversary, since after a candidate exclusion the surviving candidate is known and can be predicted forever correctly. While both candidates remain and t rounds are left, symmetrize any prediction to put mass p/2 on each candidate and (1−p)/(K−2) on each filler (outside labels cannot help). Each exclusion of a candidate incurs p/2 and resolves the version; each filler exclusion incurs (1−p)/(K−2) and leaves the version unresolved. For K>2 the Bellman recursion is

    v_t = min_{p∈[0,1]} max{p/2, (1−p)/(K−2)+v_{t−1}},
    v_0 = 0.

As long as v_{t−1}≤1/2, the two expressions meet at p=[2+2(K−2)v_{t−1}]/K∈[0,1], giving v_t=1/K+(1−2/K)v_{t−1}. It follows by induction that v_t=V_K(t), strictly below 1/2 for finite t. For K=2 predict each candidate with probability 1/2 on the first round and the revealed survivor thereafter, matching the same formula. This proves (1).

For the general product, choose any deterministic finite allocation t_i of nonnegative integer context counts, sum≤T, and query each block of context i consecutively for t_i rounds. Independently sample a hidden candidate for every queried coordinate and its exclusions according to this same distribution. All contexts together are realizable by choosing their hidden candidates in H; unused coordinates can take arbitrary choices. Observations from other blocks are independent of each coordinate's target. The lower just proved therefore sums to at least Σ_i V_{K_i}(t_i), even for a learner that knows the allocation in advance. If the allocation uses fewer than T rounds, append arbitrary realizable rounds without decreasing total loss. Since

    V_K(t) ≥ (1−e^{-2})/2 · min(1,t/K)

for integer t≥0 (use (1−2/K)^t≤exp(−2t/K) and concavity on the unit interval), the minimax lower is at least c G(T) with

    G(T) = max_{t_i≥0 integer, Σ_i t_i≤T}
                     Σ_i min(1,t_i/K_i).

Only finitely many positive t_i are needed; hence the oblivious distribution just described is actually a finite-support distribution even if I is countable.

## 5. The complete worst-profile frontier

The objective G(T) is a simple fractional knapsack: each coordinate has K_i identical unit-cost slots, each of value 1/K_i, and additional slots worth zero. All K_i and T are integers, so taking the T largest slot values (or all positive slots if fewer than T) is also the integer optimum. For a locally finite infinite list there are only finitely many slots above any fixed positive threshold, so the top T positive slots exist if there are at least T. The standard elementary cutoff identity is

    G(T) = inf_{λ≥0} [ λT + Σ_i (1−λ K_i)_+ ].           (3)

Indeed every feasible allocation costs at most this expression for any λ, by maximizing (slot value−λ) separately; if at least T positive slots exist, choose λ equal to the T-th largest slot value and fill ties to get equality. If fewer exist, λ=0 gives equality (including the empty list). For λ>0 the sum has finitely many nonzero terms by local finiteness.

Let D be the exact profile in (2). For any γ>0, Σ_i(1−γK_i)_+≤D(γ); also G(T)≤T, hence G(T)≤F_D(T). Conversely for any 0<λ≤1/2, a coordinate with 1/K_i≥2λ contributes at least 1/2 to (1−λK_i)_+. Therefore

    D(2λ) ≤ 2 Σ_i(1−λK_i)_+,
    F_D(T) ≤ 2λT + D(2λ) ≤ 2[λT+Σ_i(1−λK_i)_+].

For λ>1/2 the trivial F_D(T)≤T is enough. For λ=0, if the right-hand sum is infinite this inequality is vacuous; if finite use γ→0 or the finite count directly. Taking the infimum in (3) shows F_D(T)/2≤G(T)≤F_D(T).

Together with the oblivious lower in §4 and the general fixed-scale upper of §2, we now have, for **every** finite or locally finite countable list K_i≥2, a problem with exactly that full measure-shattering profile and

    c' F_D(T) ≤ minimax expected mistakes ≤ F_D(T)

for all horizons T, with one universal c'>0. This is a sharp worst-case theorem on the entire scale profile, not merely a counterexample to one proposed bound.

To allow freely specified real breakpoint scales, let a_i∈(0,1] be any finite or countable list with finitely many entries above any given positive threshold. Define D_a(γ)=#{i:a_i≥γ} and choose K_i=max(2,ceil(1/a_i)). Then a_i/2≤1/K_i≤a_i, so for γ>0, D_a(2γ)≤D(γ)≤D_a(γ), interpreting D_a(γ)=0 for γ>1. Consequently F_{D_a}(T)/2≤F_D(T)≤F_{D_a}(T): substituting 2γ in the infimum proves the lower when 2γ≤1, and γ>1/2 already incurs ≥T/2. Hence arbitrary positive step-profile scales are attained within factor two, with the corresponding sharp worst-case rate. Endpoints of jump intervals do not affect the infimum beyond arbitrarily small scale perturbations.

## 6. Consequences: fixed finite-dimension and fixed infinite-class refutations

**Finite, rank one, arbitrary separation.** Take one bank K≥2. Formula (2) gives MS_γ=1 up to and including γ=1/K, zero above. Thus the quantity claimed in the paper's multiscale upper, inf_{0<γ≤1}[γT+∫_γ^1 MS_η dη], is at most 1/K by letting γ tend down to zero. At T=K the actual exact minimax (1) is at least (1−e^{-2})/2, so the ratio grows at least linearly in K. The contradiction does not require the horizon to be smaller than a dimension, large inaccessible version states, unbounded label cardinality within one problem, or an adversary seeing the random sampled prediction. The ordinary two-concept class has rank one, the measure-shattering dimension is either zero or one, and the Helly number of its finite permissible family is K.

**Single fixed infinite class, polynomial horizon separation.** Fix p>0 and let K_i=max(2,ceil(i^{1/p})) for i=1,2,… (changing initial repeated banks or rounding factors does not matter). Then for all sufficiently small γ>0, D(γ) is bounded above and below by constant multiples of γ^{-p}, constants allowed to depend on this fixed p. Explicitly K_i≤1/γ is equivalent up to integer rounding to i≤(1/γ)^p, with K_i≥2. Our sharp profile theorem gives minimax Θ_p(T^{p/(p+1)}) by balancing γT and γ^{-p}; this follows also by filling the first m banks where Σ_{i≤m}K_i≈m^{1+1/p}. By contrast the printed multiscale upper would imply:

* if 0<p<1, an O_p(1) bound, since ∫_0^1 D(γ)dγ is finite;
* if p=1, an O(log(eT)) bound;
* if p>1, an O_p(T^{(p−1)/p}) bound.

Each contradicts the proved polynomial lower as T grows. In particular the qualitative criterion that finite D(γ) for every γ>0 entails sublinear realizable learning remains valid via the fixed-scale bound, but its purported improvement to a universal integrable-profile ⇒ bounded-mistakes implication fails. This corrects the actual asymptotic power law in a fixed, countable, fully realizable model.

## 7. A specific failure of the published multi-scale selection argument

For completeness the contradiction can be located in the original algorithm proof, not only in a lower bound. [COLT24 Appendix C, Algorithm 3, Lemma 20 proof, pp.21–23](https://proceedings.mlr.press/v247/raman24b/raman24b.pdf) defines dyadic scales γ_i=2^{-i}. Its measure selection procedure stops at m if all earlier consecutive sup differences across feasible sets are small and then the *infimum* of absolute differences across all feasible sets at the next pair is ≥2γ_m; otherwise it returns the last scale N. Case II(b) subsequently asserts that all earlier adjacent sup differences through that returned index are bounded by 2γ_i. This implication is not valid when a pair has a large supremum but a small infimum and the procedure falls through to N.

Here is a physical instance of that failure with the very rank-one bank above, initially both candidates possible. Let K=2^ℓ≥128, use N≥ℓ scales. At all coarse scales i<ℓ the rank is zero and choose uniform measure on B (miss 1/K<γ_i), a valid choice in the rank-zero branch of Algorithm 4. At all fine scales i≥ℓ the rank is one, and choose uniform measure on the two designated candidates. This is a valid RSOA minimizer in the fine-scale branch: every feedback missing at least γ_i then excludes a candidate and has child rank zero, whereas filler feedback has zero miss. At the single coarse/fine transition m=ℓ−1 the absolute difference in misses is 1/2−1/K for either candidate exclusion and 1/K for filler exclusions. Its supremum exceeds 2γ_m=4/K, but its infimum is below 2γ_m. All other adjacent pairs are equal. Hence no stopping index satisfies Algorithm 3 and it returns N, despite the large earlier supremum. The returned measure is uniform on the two candidates.

Now reveal a realizable feedback excluding one candidate. Its actual expected loss is 1/2. The version becomes one fixed concept; the decrease of the proposed potential in Lemma 20's displayed inequality (2) is

    γ_N + 16 Σ_{i≥ℓ, i≤N} γ_i ≤ γ_N +32/K ≤33/K < 1/2.

This contradicts the claimed pointwise potential inequality used to prove that lemma. The explicit choices above satisfy the respective rank-zero and rank-optimal conditions, so the example also directly falsifies the stated generic analysis of Algorithm 4. The independent minimax lower of §§4–6 proves that changing its tie-breaking cannot rescue the claimed theorem.

## 8. Exact reproduction

The attached deterministic standard-library verifier checks finite exact measure-rank recursions, physical rank-one bank Bellman values and oblivious posterior losses, multi-bank slot allocations and the dual cutoff identity, fixed infinite-profile exponent guards, and the explicit dyadic-potential failure. All finite arithmetic controls are rational or integer where relevant. These tests are supplemental to the universal proofs. Run `bash replay.sh`.
