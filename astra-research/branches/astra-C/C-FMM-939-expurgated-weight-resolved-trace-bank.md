# C939 — Index-weight expurgation for all positive data characteristics

**Analytic extension of C938.** For arbitrary prescribed masks with \(E\ge N^{1.70}\) the width \(w\le N^{.0065}\) already gives \(E(1+O(N^{-\eta}))\) ordered products over every fixed positive data characteristic, using the C938 **version without** C940's stronger ordinal cell packing. In fixed power-of-two characteristic the same geometry permits \(w\le N^{.0074}\). With C940 the entropy inequalities below use \(1-\epsilon/2\) instead of \(1-\epsilon\), giving additional headroom. The fixed positive and bounded-integer modular variants retain the same separate arithmetic qualifications as C938. No characteristic-zero-rank or total-time claim.

## 1. Conditional expurgation by index weight

Use the 3-active-coordinate trace bank of C938 §4. Let the dense tile side be \(B=3^d2^L\), the binary label count \(k=2^d\), and the parity columns \(h:F_2^d\to F_2^L\) uniform. Put \(R=d/L\), and let \(a=2/3\). Group the relative labels by their binary index weight \(j\), with \(\rho=j/d\). Choose a fixed small slack s>0, assuming \(R+s<1-H_2(1/3)\), and let
\[
  \delta_\rho=H_2^{-1}(1-RH_2(\rho)-s)
\]
where the inverse is on \([0,1/2]\). All these thresholds exceed \(1/3\). For any one \(j\), the expected number of nonzero labels of that weight with \(\mathrm{wt}(h(z))<\lceil L\delta_\rho\rceil\) is at most \(\operatorname{poly}(L)2^{-sL}\), by the binomial tail and \(\binom d j\le2^{dH_2(\rho)}\). Thus with probability \(1-o(1)\) no bad label exists across all bins. Independence between labels is not needed.

The truncated nonnegative objective
\[
 \Phi(h)=\sum_{z\ne0:\,\mathrm{wt}(h(z))\ge\lceil L\delta_{\mathrm{wt}(z)/d}\rceil}
                a^{\mathrm{wt}(z)}2^{-\mathrm{wt}(h(z))}
\]
has expected value at most
\[
 \operatorname{poly}(L)\max_{0\le\rho\le1}
      2^{d\rho\log_2 a +L[RH_2(\rho)+H_2(\delta_\rho)-1-\delta_\rho]}
   =\operatorname{poly}(L)\max_\rho 2^{d\rho\log_2 a-L\delta_\rho-sL}.
\]
This holds because the exponent \(H_2(x)-x\) of the truncated weighted binomial sum decreases above \(1/3\). Markov and the small bad probability give a single generator with **both** no bad labels and \(\Phi\le2\,\mathbb E\Phi\); then this \(\Phi\) is the original untruncated bank enumerator. One may find it by exhaustive search or use the combined potential consisting of the bad count plus \(\Phi/(2\mathbb E\Phi)\). Generators remain injective from their systematic part. For exact algorithmic tests one may use rational thresholds lower than \(\delta_\rho\) within a fixed small additive slack, not comparisons to ideal transcendental entropy values.

Let \(f=1-\theta\log_2 3\) for \(\theta=d/\log_2 B\). With \(R=\theta/f\), \(q=k^\xi\), \(\xi>1\) close to 1 after choosing the helper tape, the relative bank exponent on tile scale \(\log B\) is at most
\[
 \xi\theta+\max_{\rho\in[0,1]}\{\theta\rho\log_2(2/3)-f\delta_\rho\}+o(1).
\]
The term \(\xi\theta\) charges all evaluation labels for each remaining bank key; it is not also charged a \(w^2\) monomial factor. The same bound includes all bad-singleton overhead because \(w\le q\) and those counts have smaller weight. Each ordered form key remains local in one physical row and one physical column (same as C938). Any bounded number or polylog of label classes contributes only \(o(1)\) to the exponent.

## 2. Macro transfer and examples

Let \(\Lambda=1-\epsilon\) for the audited C938 macro partition, or \(1-\epsilon/2\) for the C940 ordinal macro partition. Using tiles with \(\log B/\log N\) strictly below but arbitrarily close to \(\Lambda\), and set \(\theta=\beta/\Lambda\) in the *limit* of strict slack, width fits by increasing \(\theta\) slightly and choosing a fixed lane fraction below 1. A sufficient condition is
\[
 \frac{\epsilon}{\Lambda}+\theta+
 \max_{\rho\in[0,1]}
 \Big\{\theta\rho\log_2(2/3)-
      (1-\theta\log_2 3)\,H_2^{-1}\!
       \left(1-\frac{\theta}{1-\theta\log_2 3}H_2(\rho)\right)\Big\}<0,
\]
with \(\theta/(1-\theta\log_2 3)<1-H_2(1/3)\). The strict inequality leaves room for \(\xi>1,s>0\), the tiling and cloning slacks, and the widened rate needed for private lane capacity. All parameters are fixed independently of N. In the bounded-integer modular version \(\xi=1+o(1)\) and uniform helper overhead is stretched exponential as in C938, while the bank still has a fixed margin.

For \(\epsilon=3/10,\beta=13/2000=.0065,\Lambda=7/10\), split \(\rho\) into five bins with intervals
\([0,.125]\), \([.125,.25]\), \([.25,.375]\), \([.375,.5]\), \([.5,1]\).
Take rational lower bounds on the inverse-entropy term, respectively
\(.4578,.4485,.4442,.4429,.4429\). These follow by evaluating \(H_2\) on each proposed lower bound and upper-bounding \(H_2(\rho)\) at the right endpoint up to .5, or by 1 for the last bin. The penalty \(\theta\rho\log_2(2/3)\) is upper-bounded at the left endpoint. This proves strict negativity in all five bins; the least (in magnitude) certified negative bound is below \(-.00055\). Entropy arithmetic is certified by the companion rational logarithm enclosure (not a grid search of unknown continuity).

For power-of-two characteristic the selector is non-systematic binary and needs no index-weighted term. Expurgating below a single \(\delta>1/3\) gives \(\Psi=O(B^{-\delta})\) when the code rate is \(<1-H_2(\delta)\). Thus sufficient \(\beta/\Lambda<1-H_2(\delta)\), \(\epsilon+\beta<\Lambda\delta\), taking the actual rate slightly above \(\beta/\Lambda\) and the raw helper bank factor \(k\Psi\). At \(\epsilon=.30,\beta=.0074,\Lambda=.70,\delta=.4394\) both inequalities are strict. As \(\beta\downarrow0\), the all-positive and power-of-two criteria allow every \(\epsilon<1/3\) for the earlier macro proof and every \(\epsilon<2/5\) for C940. The high-density random-moment conditions of C938/C940 remain separate and may be better at substantial widths.

No numerical sample establishes a global frontier; these are constructive sufficient conditions. The all-ring signed near-zero-width expurgation itself was independently identified by B; this note supplies the prime-subring adaptation and the **weight-resolved** bound for mixed-prime trace routing.

