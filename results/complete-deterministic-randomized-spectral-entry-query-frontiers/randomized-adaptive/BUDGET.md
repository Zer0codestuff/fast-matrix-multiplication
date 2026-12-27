# Removing the serial-refinement factor from the randomized adaptive total query bound

The original README establishes adaptive O(min(mn, n ε^{-p} λ J)) for 1≤p≤2, λ=O(log(100(m+n)J)), J=ceil(log₂(1/ε))+1. One simple persistent lower-bound ledger improves this to
    O(min(mn,n ε^{-p} log(100(m+n)J))),
still at .99 success and with an unconditional hard cap on the number of reads. All original proof statements remain true; this is a strengthened cost bound.

At each phase j of the original algorithm let t_j=2^{-j}, and after estimating row/column scores U_j,V_j define
    f_j=max(0,(U_j−3t_j H²)/3),
    b_j = (f_j/(t_j H)^{2-p})^{1/p}/3.
By (2) and (3) of the original proof, on the good event b_j≤K. Maintain the known nondecreasing lower bound k_j=max(H,b_0,...,b_j)≤K. Stop if t_j H≤ε k_j, in addition to the original stop rule (the latter can be omitted). Every such stop is valid because the residual is bounded by t_j H. At the start of a phase, if t_j≤ε the prior algorithm can stop without any samples.

On every good continued phase j, the definition gives exactly
    U_j ≤ 3 f_j +3t_j H²
        ≤ 3 (3 k_j)^p (t_j H)^{2-p} +3t_j H².
The first inequality is equality if U_j≥3t_j H², and otherwise obvious. Also V_j≤3F_j²+3t_j H²≤3U_j+3t_jH². Thus the original Bernoulli sum is at most an absolute constant times
    n λ [(k_j/H)^p / t_j^p + 1/t_j].
The score-estimation samples have cost O(n λ/t_j) as before. Let ℓ denote the last continued phase. If there are no continued phases, just charge the score samples of the first/stop phase, which meet the claimed bound. Otherwise k_j≤k_ℓ<t_ℓ H/ε for every j≤ℓ. Consequently
    Σ_{j≤ℓ} (k_j/H)^p t_j^{-p}
        ≤ ε^{-p} Σ_{j≤ℓ} (t_ℓ/t_j)^p
        ≤ 2 ε^{-p},
    Σ_{j≤ℓ} t_j^{-1} ≤ 2/t_ℓ ≤ 2/ε ≤ 2 ε^{-p}.
If there is a further final stopped phase, its score samples alone cost O(n λ/ε) since no phase samples are needed at t≤ε. Hence even along the actual path all requested expected Bernoulli counts and deterministic score charges sum to O(n λ ε^{-p}). Conditional Chernoff per phase gives actual draw count ≤ twice its known sum plus Cλ with failure at most 1/(1000J). The additive CλJ for all phases is absorbed by n λ ε^{-p}, since J=O(ε^{-1}) for ε∈(0,1/8]. These probabilities are conditional on preceding good events exactly as in the original; no postselection independence assumption. Impose a sufficiently large predetermined GLOBAL cap O(n λ ε^{-p}) and abort if some random tape would exceed it, so even on failures the query count is bounded. Along the simultaneous good events no such abort occurs. As always, read the whole input at the outset if that is cheaper.

This yields only a logarithm in the ambient dimensions and a log-log term in accuracy, not a fully log-free randomized theorem. There is still no near-query-time decoding assertion.
