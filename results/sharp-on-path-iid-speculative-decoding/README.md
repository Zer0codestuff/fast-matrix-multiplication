# Sharp on-path versus omniscient verification for independent speculative drafts

Research result, 29 December 2026. All claims concern the exact probability-oracle model below. No wall-clock, GPU-throughput, neural-model training, or floating-point accuracy claim is made.

## 1. Statement and scope

Let K≥1 and L≥1. A target P and draft Q are arbitrary autoregressive probability laws on a finite alphabet. Draw K independent Q paths of length L. The verifier sees those paths and all next-token probability rows at their prefixes, including the terminal bonus rows. It must output a prefix of one draft, of length τ in {0,...,L}, followed by one correction/bonus token. After appending an independent ORIGINAL target continuation up to length L+1, the completed path must have law P. The correction need not differ from the draft. This is the information-restricted, target-matching protocol of [Thomas–Hidary–Pal, arXiv:2602.16961v2, Definitions 3.1 and 4.1](https://arxiv.org/pdf/2602.16961), not a persistent modified-target protocol. The verifier must work for all target laws; it is not given the identity of an otherwise hidden target or extra off-path target rows. The draft can be fully known. There is no computational restriction in the lower bound.

Write P_v and Q_v for prefix probabilities, with P_empty=Q_empty=1. The omniscient comparator sees the entire target and draft laws, but receives the same K independently drawn paths and must obey the same output and target-matching rules. Let OPT(P,Q,K,L) be its maximum expected number of accepted draft tokens (τ). The analogous block efficiency is 1+OPT.

Theorem. For every fixed K the sharp universal competitive ratio for expected accepted tokens is

    c_K = 1 - (1 - 1/K)^K.

More precisely, there is an exact on-path algorithm for every P,Q and L with Eτ ≥ c_K OPT. No universal exact on-path algorithm can guarantee any strictly greater factor on all instances. The same sharp factor holds for block efficiency 1+Eτ. The upper impossibility already holds on the fixed binary alphabet, with strictly positive rational conditional probabilities, even when the algorithm is told the whole finite family of possible targets and is allowed arbitrary randomized computation. The family of counterinstances has a growing horizon. As K grows the factor approaches 1−1/e.

The constructive part gives an actual accepted mass at every prefix, not merely a total expectation. If

    d_v = min_{u prefix of v}(1,Q_u/P_u)

on positive target-mass prefixes (and d_v=0 when P_v=0), then the algorithm has

    Pr(τ≥|v| and emitted block begins with v)
          = P_v [1 - (1-d_v)^K].                              (1)

Here d_empty=1; budgets at depth L+1 are 0 by definition. The competitive bound therefore holds for any nonnegative reward on accepted prefixes. The sharpness proof concerns the ordinary sum of accepted tokens, and does not rely on nonuniform rewards.

The dense implementation performs O(K L V) probability arithmetic, V the vocabulary size, after the usual one-batch target scoring (and standard draft sampling). It needs no optimization over unrealized paths or persistent altered teacher law. Section 5 also gives an exact implementation with expected O(K(L+1)) point and categorical-sampling oracle calls once normalized row sampling oracles are provided. Neither cost includes the computation of logits, the construction of categorical samplers, or the model forward pass.

## 2. Single-draft stop law

For one ordinary Q draft define b_empty=1 and recursively, on the full conceptual tree,

    b_{vt}=min(Q_{vt}, b_v p_v(t)),       |v|<L,
    b_{vt}=0,                           |v|=L.                (2)

Here p_v is the original target row. Thus b_v=P_v d_v on depths ≤L, also with zero probabilities. Only the values on the sampled path and its immediate children need ever be computed. At each sampled node v set

    A_v=Q_v-sum_t b_{vt},
    T_v=b_v-sum_t b_{vt},
    D_{vt}=b_v p_v(t)-b_{vt}.                                 (3)

All D are nonnegative, T=sum D and 0≤T≤A. Starting from the draft leaf and moving backward, stop at the first successful Bernoulli(T_v/A_v). If stopping at v, emit v and a token t of probability D_{vt}/T_v. Skip zero denominators (they are not reached with positive probability), and a zero T cannot stop. At the root A=T, so the procedure stops almost surely.

This is single-path block verification of [Sun et al., ICLR 2025](https://arxiv.org/abs/2403.10444). For completeness its relevant distribution identity follows by upward induction. Before the trial at v, the draft mass that has already stopped strictly below v is sum b_{vt}. At a leaf this sum is zero. At an internal node the below-stops consist of the disjoint child subtrees. Thus actual reaching mass at v is A_v. Its trial stops exactly T_v mass, leaving total stopping mass in its subtree b_v. In particular the actual emitted block (v,t), with τ=|v|, has probability D_{vt}. This derivation includes both bonus and correction.

For each v,t with P_{vt}>0,

    D_{vt}=P_{vt}(d_v-d_{vt}).                                (4)

All blocks with zero P_{vt} have zero probability. At depth L+1 use d=0. When Q_{vt}=0 but P_{vt}>0, d_{vt}=0. Formula (4) involves the local conditional row at v even when the correction leaves the draft. It does not require the target row at the correction context.

## 3. Uniform-ticket coupling

Run the actual single-draft procedure independently on each of the K independently drawn paths. When one trial emits (v,t), attach an independent uniform ticket U in (d_{vt},d_v). Zero-width intervals have zero stopping probability by (4). Select the trial with smallest ticket and return its actual emitted block. No conceptual continuation is evaluated by the algorithm.

To prove this law, for a single trial imaginatively complete the emitted block to length L+1 with an independent sample from the original target conditional on that block. Call the completed sequence X. Fix any full sequence x with P(x)>0. If the single-draft trial stops at its prefix v followed by t, the probability of this particular completion is

    D_{vt} P(x)/P_{vt} = P(x)(d_v-d_{vt}).

Conditionally on that stop and completion, the ticket has constant density 1/(d_v-d_{vt}) on (d_{vt},d_v). For the possible stops along x, these intervals partition (0,1), up to endpoints and empty pieces, because the budgets start at 1, decrease and end at 0. Consequently the joint law of (X,U) is exactly the product of P and a uniform random number, with τ≥j precisely when U<d_{x_{≤j}} almost surely.

Across the K trials these pairs are independent. The winning index depends only on the tickets, so the selected X has target law and is independent of the minimum ticket. Its tail beyond its actual emitted block remains an independent original-target continuation conditional on that block: all tickets and selected block are drawn independently of the unobserved conceptual tails conditional on the blocks. Therefore the selected actual block satisfies original target-matching. Prefix-matching holds by construction. The minimum ticket has CDF 1-(1-u)^K. Combining the event U<d_v with the selected X starting at v proves (1).

This argument requires the full joint target law neither for implementation nor for a rejection/repair distribution after another round. Only the ordinary original target model is needed at the new context. For comparison with the unrestricted optimum, any valid verifier's accepted mass H_v satisfies

    H_empty=1,   H_{vt} ≤ p_v(t) H_v,
    H_v ≤ Pr(at least one draft extends v) ≤ K Q_v.            (5)

For the first inequality, the target completion identity fixes the mass that survives all earlier stops and reaches v. In detail the mass of completed paths beginning at vt from stops before v equals (P_v−H_v)p_v(t), since the completion after every such stop is sampled from the original target. The remaining mass is H_v p_v(t), split between stops emitting vt and paths accepting vt. This proves the claimed bound, including zero target-mass cases. Prefix-matching gives the second inequality. Propagate (5) along ancestors of each positive-mass v to get H_v≤P_v min(1,K d_v). Sum over all nonempty prefixes at depths ≤L for Eτ.

On [0,1/K], the concave function 1-(1-d)^K lies above its chord connecting 0 and 1/K. On [1/K,1] it is nondecreasing. Hence

    1-(1-d)^K ≥ c_K min(1,K d).

This proves the claimed guarantee against the full-information optimum. It also recovers the single-path optimum when K=1. When P=Q all d_v on positive paths are 1, and τ=L exactly.

For rational rows, Bernoulli and categorical draws can use exact random integer sampling. The continuous minimum-ticket step also has an exact fair-bit implementation. Conditional on rational endpoints (l_i,h_i), generate independent fair bits of R_i∈(0,1), forming successively narrower rational intervals for U_i=l_i+(h_i-l_i)R_i. When one interval lies strictly below all others, select it. Almost surely there are no ties, because unconditionally the U_i are independent uniform numbers. After b bits per ticket the intervals have length at most 2^-b. The probability of ambiguity is at most 2 K(K−1)2^-b by a pairwise uniform-small-gap bound. The expected number of bits per ticket until resolution is O(log(2K)), irrespective of the sizes of its interval or the horizon. This is exact probability arithmetic, not a claim about floating-point logits.

## 4. Matching lower bound with strictly positive binary rows

The central issue is not the independent-versus-coordinated sampling gap. Our adversary keeps the K drafts independent in BOTH algorithms. It changes a teacher row that is visible on the very events on which its hidden continuation can be accepted. Exact root margins prevent a universal verifier from retrospectively spending more of its quota on those events.

Fix K≥2. Let d be a positive integer, m=2^d, L>d+1, and 0<ε<1/2 rational. Use alphabet {0,1}. A root label i is a d-bit string. Under the draft Q, the d root bits are independent uniform, the next bit (the marker) equals 1 with probability 1/K for every label, and each later row emits 0 with probability 1−ε (including any bonus rows). Define m+1 possible teachers. In all teachers the d root bits are uniform and the marker equals 1 with probability 1−ε. All rows at later depths emit 0 with probability 1−ε, except rows at the d+1 depth with marker 1. In teacher P^base each of these rows emits 0 with probability ε. In teacher P^i change just the row at (i,1) to emit 0 with probability 1−ε. All rows of all laws have strictly positive rational entries, not just rows on preferred paths.

For each i, let B_i denote the event that at least one of the K draft paths begins with (i,1). Its probability, and that of the union, depend on Q alone:

    Pr(B_i)=1-(1-1/(mK))^K,   Pr(union_i B_i)=c_K.             (6)

Let C_i be the event that the *conceptually completed target sequence* under the actual universal verifier has initial d-bit label i. This definition matters when the actual block stops before d. Under every teacher, exact target-matching implies Pr(C_i)=1/m. Define a_i=Pr_{P^base}(C_i and B_i). The C_i are disjoint, so sum a_i ≤c_K. Choose a label i with a_i≤c_K/m.

Compare P^base with P^i. On B_i^c, all target rows at all prefixes of all realized drafts coincide, including bonus rows. The draft law is identical. Even conditional on the whole transcript, the verifier has no information distinguishing the teachers on this event. The root-label event C_i has the same conditional law there: if the emitted block is already d or more tokens long, the label is encoded in it; otherwise the missing root bits are sampled from identical original target rows. Thus Pr_{P^base}(C_i and B_i^c)=Pr_{P^i}(C_i and B_i^c). The exact common marginal 1/m then forces

    Pr_{P^i}(C_i and B_i)=a_i ≤ c_K/m.                       (7)

This argument allows unlimited computation, arbitrary shared random choices within one verification round, and full knowledge of which m+1 teachers are possible, but no off-path teacher queries or preexisting information identifying the hidden teacher. It would not be a valid bound for a verifier that already knows the identity of the current teacher.

In teacher P^i if τ≥d+2, an actual accepted prefix contains both marker and subsequent bit. Split that event into the following possibilities.

* If the root label is i and marker 1, the event is contained in C_i∩B_i and has mass at most c_K/m.
* If marker 0, the completed target has marker 0 and the probability is at most ε.
* If root j≠i, marker 1, subsequent bit 0, the completed target has this event with probability at most ε.
* If root j≠i, marker 1, subsequent bit 1, some draft must have bit 1 at depth d+2. Its probability is at most Kε by the union bound.

Thus the universal verifier satisfies

    E_{P^i} τ ≤ d+1 + L [c_K/m+(K+2) ε].                     (8)

An omniscient verifier given P^i can choose a sampled full path x*=i,1,0,...,0 whenever that exact path occurs among the independent drafts, and otherwise select the first draft. Let R be the law of this selected path, and

    ν = 1-[1-(1-ε)^{L-d-1}/(mK)]^K ≤1/m.

This selection provides R mass at least ν on every prefix of x*. For every ancestor v of x* of length ≤d, the selector never removes v when the first draft has it, since any replacement is x*. Therefore R_v≥Q_v=P^i_v there. For every later positive-mass prefix v of x*, P^i_v≤1/m, so R_v/P^i_v≥mν. These bounds cover EVERY ancestor of such a prefix, including the short uniform-root ancestors. Running the valid single-path verifier (2)-(3) under the selected law R and target P^i now accepts each prefix of x* at depths d,...,L with probability at least ν(1-ε)^{L-d}, since P^i_v≥(1-ε)^{L-d}/m. The full-information comparator has access to the exact selected law and all its conditional distributions. It thus has

    OPT(P^i,Q,K,L) ≥ (L-d) ν (1-ε)^{L-d}.                    (9)

This is an actual feasible verifier, not just a pointwise upper bound on the comparator. It receives the original independent drafts. Its only extra resource is complete probability information; its output remains one accepted draft prefix and one correction.

Take d→∞, m=2^d, L=m²(d+1), ε=1/(m^4 L²). Then mν→1. For example Bernoulli's inequality and the first two inclusion-exclusion terms give

    m ν ≥ 1-L ε - (K-1)/(2Km),     (1-ε)^{L-d}≥1-L ε.

The terms proportional to d and ε in (8) are negligible compared to L/m. Dividing (8) by (9) yields a limiting ratio no greater than c_K. Adding 1 to both objectives does not change this limit. Since the uniform-ticket algorithm guarantees c_K for all instances and K=1 is already exactly optimal, the minimax ratio is sharp for every K. No zero-probability teachers, growing vocabulary, or discontinuity assumptions are used.

## 5. Sampling-oracle implementation without dense overlap scans

This section is an alternate exact implementation of the same single-path stop kernel and hence of the ticket rule, not a separate theorem about computing softmax.

For a sampled v with Q_v>0 let w=b_v/Q_v and s=sum_t min(q_v(t),w p_v(t)); at a leaf set s=0 and skip the q test. The backward trial and its correction can be generated together without explicitly evaluating s or any residual normalizer:

* Flip a coin of probability w. If it fails, do not stop at v and move to its parent.
* Otherwise draw t from p_v. Accept this correction and stop at v with probability max(0,1-q_v(t)/(w p_v(t))) for a nonterminal node, or probability 1 at a leaf.
* On an unsuccessful correction test, repeat from the first step at the same node.

A successful draw is always in the positive p support, and w>0 whenever the second step occurs. At a nonterminal node the masses of one attempt are 1-w for the failure-to-stop outcome, [w p_v(t)-q_v(t)]_+ for stop with t, and s for repetition. Thus if s<1 its final outcome distribution is exactly the conditional stop/fail and correction law of (3) after normalization by 1-s. At a leaf it is (3) with s=0. If s=1 then A_v=0 and this node is reached with probability zero under the original draft and trial randomness.

Unconditionally, the probability of reaching v is Q_v(1-s), and conditionally the expected number of attempts is 1/(1-s). Their product is Q_v. The expected number of actual target categorical draws there is at most b_v. If s=1 both unconditional counts are zero, rather than a geometric expectation on a reached node. Summing over depths, expected attempts are at most L+1, and expected draws are at most sum b_v=1+Eτ of the single-draft procedure. For K trials the corresponding expected bound is O(K(L+1)) row point queries, categorical sampling calls and scalar arithmetic, after computing the forward weights on the K sampled paths. This expectation is over the actual draws and backward trial randomness, not a bound for every rare tape. The ticket comparison adds O(K log(2K)) expected fair-bit refinements.

To limit a long loop, after T repeated attempts at a node switch to its exact dense trial (3), which is the same conditional law. The probability that v reaches this switch is Q_v(1-s)s^T ≤ Q_v/(T+1), so the expected number of fallback rows over K paths is at most K(L+1)/(T+1). The cap is optional. This trades the cost of a raw dense scan against point sampling on a known normalized row; if a categorical draw itself costs V, no vocabulary-independent wall-time follows.

## 6. Current prior art and novelty boundary

The sharpness above is for on-path verification versus the omniscient optimum with the SAME independent draws and ORIGINAL-target restart. This is important because similar constants already appear in different comparisons.

* Thomas, Hidary and Pal, [Greedy Multi-Path Block Verification, revised October 2026](https://arxiv.org/pdf/2602.16961), Definitions 3.1/4.1, Theorem 4.3 and 4.6 give the exact information-agnostic LP, a selected-law characterization, and a practical greedy approach. Their empirical GBV evaluates OPT and Llama models with actual A100 measurements; this manuscript does not claim comparable hardware speedup.
* [Sun et al., Block Verification, ICLR 2025](https://arxiv.org/abs/2403.10444) provides the single-path optimal procedure used and proved in Section 2.
* Maciej Nowicki, [Eunáelyx II, 7 December 2026 research manuscript](https://maciejnowicki-hyperintelligence-eve.com/paper/25071877-eunaelyx-ii-exact-information-query-frontiers-for-lossless-multi-path/), Sections 2–5 gives an additive two-teacher oracle gap, a polynomial optimum on an explicit trie, an on-path c_K guarantee against an optimally COORDINATED draft benchmark, and sharpness comparing optimal independent and coordinated benchmarks. It explicitly notes at the end of its Section 5 that this sharpness provides no matching approximation lower bound relative to the independent optimum alone. Section 4 above supplies that missing minimax lower bound, even for strictly positive binary laws. The certificate uses no change in joint draft sampling. The uniform-ticket construction supplies the exact per-prefix law (1); the c_K approximation factor itself is not claimed new.
* The November 13 author rebuttal for [MDSeq, ICLR 2027 submission PCECUDVOgB](https://openreview.net/forum?id=PCECUDVOgB), [public author-rebuttal reproduction](https://acceptodds.com/papers/iclr2027-26054), states an assumption-free c_K approximation to a sequence-level OT comparator for division factor ρ=K. The authors also explicitly describe unfinished modified-target distributions persisting across rounds. The main PDF was not accessible from the search interface used here. No claim is made about its unpublished details beyond those public author statements. Our proof uses the unmodified original-target completion in every round and proves sharpness against precisely the independent-draft comparator in that protocol; it does not lower-bound other persistent-state methods.
* [SpecTr-GBV, EMNLP 2026](https://aclanthology.org/2026.emnlp-main.1340/) proves optimality under its conditionally independent coupling class. [UniVer, May 2026](https://arxiv.org/abs/2605.04543) addresses horizontal and vertical transport. [QuotaAccept, December 2026](https://arxiv.org/abs/2612.31275) establishes optimal *single-token* sequential multi-candidate acceptance. These do not assert the on-path-versus-omniscient minimax theorem for all block lengths proved here.

Current scope checks used exact-title and abstract searches across arXiv, GitHub and late-2026 multi-draft, block verification, oracle lower-bound and information-restricted literature. The strongest direct overlapping primary result found was Nowicki's explicit distinction above. The proof does not solve all finite-instance optimum verifiers, change the draft distribution, imply a lower bound for known explicit neural weights, or establish a wall-clock advantage over MDSeq, GBV or SGLang. The practical significance is an exact executable method and an information ceiling on universal one-pass verification, not a measured tokens-per-second result.

## 7. Exact reproduction

The companion deterministic verifier uses rational arithmetic and directly enumerates finite draft paths and backward-stop kernels, conditional ticket races, target completions, full binary oracle transcripts and selected laws, plus the asymptotic rational bounds. It does not infer a theorem from random samples. See the immutable manifest for the final fixture and replay.

Independent review covered the stop-law induction, the ticket coupling, the strictly positive binary indistinguishability construction, every ancestor of the omniscient selected path, and the point-oracle implementation. The exact Fraction fixture ran independently and reproduced the committed JSON byte-for-byte; it records 66,752 controls in total. The approximation constant already occurs in earlier work; the new theorem is its sharpness against the independent-draft optimum in the original-target on-path model. No real-model or wall-clock performance is inferred from this fixture.
