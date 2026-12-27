# Sharp PCA transition stability and consistent turnstile PCA without spectral gaps

## Results and scope

For arbitrary positive semidefinite d-dimensional covariances C and B differing by rank r, the optimal worst-case **single-transition** squared projector recourse for relative rank-k PCA is

    Theta(min(k,d-k,r log(2/eps))).

The deterministic upper starts from any exact old top-k projector and outputs a relative new one. The matching lower forces every pair of relative endpoints to move this much, even for positive rank-r additions. The theorem includes negative and signed changes, arbitrarily small spectral gaps and arbitrarily large update amplitude. It does not assert an online per-step bound from arbitrary previous approximate choices.

At exact accuracy, the situation is entirely different: a single rank-one positive addition can force linear squared movement. The rational condition-number-at-most-six construction in [sharp single-transition](sharp-single-transition/README.md) gives >=m/16 movement for 2m-dimensional matrices with separated kth labels, and admits literal integer row realization. This contradicts the specific universal constant-eight exact-rank-one stability assertion in Woodruff–Zhou ICLR2026 Lemma 2.1 / arXiv v1 Lemma 2.3 and Gemini Thm 7.33 (direct links and proof in that chapter). This is a local mathematical correction, not a claim about unrelated results in those papers. Our earlier published insertion-only cumulative relative theorem at 74401c723d93634fbf3b6977fded8bdde2d80700 does not rely on that assertion.

For **fixed arbitrary signed dynamic sequences**, we give a different randomized online selector: one fixed small multiplicative diagonal smoothing. It maintains actual rank-k relative physical projectors and per-step expected movement O(min(k,d-k,r log(2d/eps))) for a covariance update of rank r, without spectral-gap/conditioning assumptions. The high-confidence finite-grid version controls all updates simultaneously without an inverse-confidence Markov multiplier. For arbitrary fixed turnstile streams of real data matrices, rank-r data changes yield the same result with constant-factor rank debit. A new rank-Lipschitz three-linear-bank decoder, rank change <=5r even across pseudoinverse rank changes, supplies leading storage soft-O(dk/eps + k^2/eps^5) real words. For bounded integer streams it supplies actual rational projectors, total soft-O(dk/eps + poly(k,1/eps)) bits and polynomial bit time. The high-precision work lies entirely in small generalized eigenproblems, never an ambient high-bit frame. The additive polynomial in the bit bound is not optimized. The last chapter uses left rather than right smoothing to replace ambient d by the small row count m in the movement logarithm: simultaneous high-confidence O(min(k,d-k,r log(2m(T+1)/(eps eta)))) with m=soft-O(k/eps^2) and fixed confidence/horizon logs. In particular for sufficiently wide d the leading space is linear in inverse accuracy. No claim for streams adaptively chosen after output disclosure. Exact-real spectral arithmetic, separately finite-bit polynomial work, not a native low-latency or ordinary matrix multiplication exponent claim.

Boutsidis–Woodruff–Zhong STOC2016 already provides comparable STATIC turnstile PCA space; we explicitly credit it and classical CEMMP15 PCP, JL/AMM, generalized Nystrom, and rank-one spectral averaging. New scope is sharp dynamic relative stability, an actual bounded-memory rank-Lipschitz selector under arbitrary signed changes, gap-independent guarantees and all-prefix finite-bit compiler. The sharp pairwise lower only forces log(1/eps); the additional dynamic log m and confidence/horizon logarithms are not claimed necessary. The current 2025–26 direct prior gates in the chapters distinguish insertion-only consistency, static PCA, and spectral perturbation literature.

## Proofs and exact reproduction

1. [Sharp single-transition law and bounded-condition exact stability counterexample](sharp-single-transition/README.md).
2. [Fixed diagonal smoothing and dynamic rank updates](fixed-diagonal-dynamic/README.md).
3. [Finite-bit high-confidence turnstile compiler](finite-bit-turnstile/README.md).
4. [Three-sketch rank-Lipschitz decoder and small metric memory compiler](three-sketch-memory/README.md).
5. [Rank-scale left smoothing, removing the ambient feature count from the recourse logarithm](left-smoothing-rank-scale/README.md).

All five source checkers, expected JSON data and replay scripts are literal originals. Proof text changes from the frozen source are dependency links only. Every finite verifier uses actual rational operations; it checks finite algebra identities and exact example families, rather than proving the asymptotic probability or complexity by testing. Use `bash replay_all.sh` with Python 3 and SymPy (PYTHON override supported). Checksums cover the literal public bundle.
