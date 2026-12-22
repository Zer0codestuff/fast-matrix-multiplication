# C906 · Can the odd-prime relative bank beat its systematic prefix?

**Negative scout and a precise local optimization.** This does not change B's positive-characteristic exponent \(c_0/(2+c_0)\), \(c_0=\log_2(4/3)\), or the stronger 2-primary exponent \(c_0/2\). The odd-prime random label maps bill at most \(2^{\mathrm{wt}(z)}\) signs per binary outer index z. A systematic prefix of length d cancels them exactly. Try replacing it by a linear prefix \(A:\mathbb F_2^d\to\mathbb F_2^t\) (injectivity can be enforced in the remaining code or by including the old prefix). For uniform random parity checks on the remaining outer bits, the expected local factor is
\[
  \Theta(A)=\sum_{z\in\mathbb F_2^d}2^{\mathrm{wt}(z)-\mathrm{wt}(Az)}.
\]
Relative to a completely random outer suffix use
\[
  Z(A)=\frac{\Theta(A)}{3^d(3/4)^t}
       =\sum_{y\in\mathbb F_2^t}3^{-\mathrm{wt}(y)}(-1/3)^{\mathrm{wt}(A^t y)}.
\]
The equality follows by expanding \(\prod_j(3/4+(1/4)(-1)^{(Az)_j})\) and averaging z under independent Bernoulli(2/3) bits. A block A with \(Z(A)^{1/d}<8/9\) would improve the exponent on concatenating copies, if the full code remains injective and all parameter margins are recomputed. Unit systematic coordinates each used once or twice have equality \(Z^{1/d}=8/9\); adding an independent list of parity rows after a full once-used unit prefix also gives equality, because that prefix cancels the Bernoulli tilt and the added independent rows are uniform. These equal competitors are not improvements.

For t=d and invertible A, the lower \(\Theta(A)\ge2^d\) follows directly from rearrangement: the first sequence \(2^{\mathrm{wt}(z)}\) and the permuted reciprocal weight sequence have smallest scalar product when paired by equal weights (opposite sort). This does not handle noninvertible prefixes or r≠d, and the Fourier formula has signs, so simple positivity does not settle it.

fmm_C906_prefix_weight_scout.py exhausts all multisets of nonzero row forms for d=2,3 through t=2d+2 and uses deterministic-seed local optimization for d=4,...,8 at seven t values each. No example beats \((8/9)^d\); the latter tests do not prove a global lower bound. Degenerate zero rows need not be included because they only increase the normalized cost. A universal ceiling would require a genuine new inequality on this weighted parity system. It may also be avoidable by paying only the signed differences realized under a fixed label chart, rather than charging the worst \(2^{\mathrm{wt}(z)}\) at each physical pair. No announcement.
