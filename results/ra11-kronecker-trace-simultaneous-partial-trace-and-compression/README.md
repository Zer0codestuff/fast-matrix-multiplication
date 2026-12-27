# Dimension-free fixed-order Kronecker trace estimation via simultaneous partial-trace smoothing and offline rank compression (RA-11)

27 December 2026. For OpenProblemsInNLA [RA-11](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-11/README.md) (optimal trace-estimation query complexity for real PSD matrices $M \in \mathbb{R}^{N \times N}$, $N = n^q$, under full-vector real Kronecker product queries $x = \bigotimes_{i=1}^q x_i \mapsto M x$, estimating $\tau = \operatorname{tr}(M)$ to relative accuracy $\varepsilon \in (0, 1/2)$ with probability at least $2/3$), this package proves:

$$
\frac{H}{262144} \le Q(n, q, \varepsilon) \le \min\!\left\{N, \, \left\lceil \frac{4000 L^{3/2}}{\varepsilon} \min\!\left\{\alpha^q, \, (q+1)\beta^q\right\} \right\rceil\right\},
$$

where $L = 2q + 24$, $\alpha = \frac{3n}{n+2} < 3$, $\beta = \frac{2n}{n+1} < 2$, and $H = \max_{1 \le b \le q} \min\{n^b, \sqrt{\lfloor q/b \rfloor}/\varepsilon\}$.

## Main contributions

1. **Exact fixed-order resolution uniformly in $n$:** For every fixed tensor order $q \ge 2$, the nonadaptive upper bound removes the $n^{q/2}$ local-dimension factor of Holden's diagonal-control bound ($2\lceil\sqrt{6 N}/\varepsilon\rceil = O(n^{q/2}/\varepsilon)$), establishing the optimal minimax rate
   $$Q(n, q, \varepsilon) = \Theta_q\!\left(\min\left\{n^q, \, \frac{1}{\varepsilon}\right\}\right)$$
   uniformly in $n$ and $\varepsilon$ (with absolute constants on the entire $q = 2$ slice).
2. **Exponentially improved base in $q$ over the $O(\sqrt{N}/\varepsilon)$ branch:** The real-simulated complex branch gives base $\beta = \frac{2n}{n+1} < 2$, beating $\sqrt{n}$ exponentially in $q$ for every $n \ge 2$ ($\beta/\sqrt{n} = \frac{2\sqrt{n}}{n+1} \le \frac{2\sqrt{2}}{3} < 1$) using strictly nonadaptive real product queries.
3. **Simultaneous multi-scale partial-trace smoothing and offline compression:** To overcome the $n^{q-1}$ Kronecker variance blow-up of partial-rank projectors (e.g. $e_1 e_1^* \otimes I^{\otimes(q-1)}$), the estimator maintains Hermitian estimates $A_S$ across all nonempty subsets $S \subseteq [q]$, forms smoothed centered control variates $\bar A_T = \sum_{J \subseteq T^c} (c/n)^{|J|} f^{q-|T|-|J|} \operatorname{Tr}_J A_{T \cup J}$ whose weights sum to $1$ and cancel the $n^{|V|-|U|}$ partial-trace amplification identically (reducing the complementary variance base from $1 + c$ to $d = f + c \in \{\alpha, \beta\}$), and compresses noisy action matrices through $L$ offline halving stages without querying learned subspaces.
4. **Explicit PSD-prior adaptive lower bound:** Recovers Holden's scale $H / 262144$ with explicit conditioned PSD priors and total variation distance strictly below $0.292 < 1/3$ across adaptive transcripts.

## Reproduction

- [Complete proof of the upper bound, smoothing inequality, offline compression, exact arithmetic implementation, and adaptive PSD lower bound](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`23,112` deterministic stdlib checks across `45` categories covering probe laws, all fourth-moment entries through $n = 5$, action expansions, smoothing weights and inequality, compression recurrences, complex interpolation, orthogonal Gaussian innovations, TV budgets, and trace separation; refuses `-O` and `-OO`).

Scope and limits: this is a partial resolution of RA-11. While it resolves $(n, \varepsilon)$-dependence up to constants for every fixed $q$ and improves the linear-in-$1/\varepsilon$ exponential base below $2$ for all $n \ge 2$, the optimal dependence on growing $q$ (even at $n = 2$ and fixed $\varepsilon$) remains open.
