# C940 — Packed ordinal crossings for arbitrary masks: density exponent 2/5

**Analytic theorem (independent audit requested).** This improves the mask transfer in B's DENSE-ARBITRARY-MASK-NEAR-ONE.md and C938. Let \(G\subseteq[N]\times[N]\) be any prescribed mask with \(E\ge N^{2-\epsilon}\); let \(w\le N^\beta\). Set \(c_0=\log_2(4/3)\), \(c_+=1+\log_2(5/3)+c_0\log_2 3\). Then near-one ordered product count \(E(1+O(N^{-\eta}))\) holds in the following strict regimes:
\[
 c\beta+(1+c_0/2)\epsilon<c_0,\qquad
 c=\begin{cases}
 4 &\text{signed ternary, all associative unital data rings},\\
 2 &\text{any fixed power-of-two data characteristic},\\
 c_+ &\text{any fixed positive data characteristic}.
 \end{cases}
\]
Ordinary coefficient rings and CRT are as in C938. The bounded-integer, polynomial-modulus ordered-product version inherits the fixed-positive-characteristic range, with a stretched-exponential relative excess, not an all-arithmetic or char-zero-rank claim. By expurgating the binary outer codes, genuine polynomial-width signed-ternary circuits exist at **every fixed \(0\le\epsilon<2/5\)**. In particular at \(\epsilon=3/8\) widths \(w\le N^{.0014}\) work over all data rings, and \(w\le N^{.0028}\) in fixed power-of-two characteristic. These exponents exceed the previous **density scope**, not the dense exponent; the still sparser affine mask (\(\epsilon=1/2\)) is separate.

## 1. Ordinal lifting: no cell coloring, no degree cap in the lift itself

Partition the physical vertices into D-tag blocks indexed by a macro row or macro column. In each macro cell list its actual requested physical pairs in any order, with list length at most J. For every base matching and every common ordinal \(j\le J\), lift each matching position to the **j-th physical requested pair in its own macro cell**, or a pair of dedicated zero inputs if none. The physical left vertices in such a list are distinct, and the same is true of right vertices: two distinct base positions have distinct projected macro row and column. There is **no** need for left tags to agree across cells or for a physical row to occur only once in the entire cell list—different list positions are different matching instances. Each wanted physical output is in exactly one lifted macro matching and ordinal. Dummy pairs do not depend on data and add no required outputs.

For every original crossing-key pair of lane-linear forms on one physical base row and column, compute all \(D^2\) variants obtained by independently choosing actual physical endpoint tags. This is safe even if a form appears in many ordinals and several base cells supply its factors on the two sides. There is no assumption that a crossing pair is itself a requested edge. Exact matching identities retain their signs and order. Reuse these bank variants across all ordinals. If the base dense macro pattern cost P private gates plus B bank gates, the new bound is \(JP+D^2B\); its leading private cost is \(n'^2 J\), where n' is the macro side after base tiling. The price depends on the maximum **number of edges in a cell**, not maximum per-vertex degree in a cell. In particular the \(\Delta\)-color + D-tag product of B is unnecessary.

## 2. Arbitrary masks admit finer balanced cells

Fix small \(\lambda>0\), set \(d_0=\lfloor E/N^{1+\lambda}\rfloor\), and clone each original endpoint into batches of at most \(d_0\) edges as in B: one original edge gives one clone edge and the data vector is copied. Each side has between \(E/d_0\) and \(E/d_0+N\) vertices. For \(n=\lfloor N^\kappa\rfloor\) with \(0<\kappa<1-\epsilon/2\), pad each side to \(T=nD\) with \(D=\lceil(\lceil E/d_0\rceil+N)/n\rceil\). Then \(T=E/d_0(1+O(N^{-\lambda}))=O(N^{1+\lambda})\), \(D\) is the common block size, and
\[
           T^2/E=O(N^{\epsilon+2\lambda}).
\]
Choose λ so \(d_0\) grows polynomially. All randomness in the proof is only a way to show existence of a fixed mask partition; one may exhaustively find it without a claimed setup time.

**Weighted balanced sampling estimate.** If normalized weights \(b_i\in[0,1]\) on T items are sampled in a uniform D-subset, the mgf of their sum is at most \(\exp((z-1)(D/T)\sum_i b_i)\) for \(z>1\). The expectation is the Dth elementary symmetric mean of \(z^{b_i}\). This is at most the Dth power of their arithmetic mean (smoothing any two entries while keeping the sum increases the elementary symmetric polynomial, since the only changing term is a nonnegative multiple of their product). Finally \(z^b\le1+b(z-1)\) by convexity. Standard Chernoff minimization at \(z=1+\theta\) now gives exponential upper tail \(\exp(-\Omega(\theta^2\mu))\) above \((1+\theta)\mu\), \(0<\theta\le1\), for \(\mu=(D/T)\sum b_i\), and the same bound when \(\mu\) is merely an upper bound on the mean.

For any balanced partition of the left clones, its total degree in each block is \(S_i\le Dd_0=(1+O(N^{-\lambda}))E/n\) **deterministically** by the clone cap. Now choose a uniform balanced left partition to bound just the local weights: every right clone v has a random number \(m_i(v)\) of neighbors in block i with mean at most \(d_0/n\). With \(z=2\), all these counts are bounded by \(M=\lceil C(d_0/n+\log N)\rceil\) with high probability for a sufficiently large absolute C: each failure probability is at most \(\exp(d_0/n-M\log2)\), and there are at most \(Tn\) tests.

Fix a left partition with all the above local weights bounded. Now partition the right side uniformly into n blocks of size D. For each i, right clone weights \(m_i(v)/M\) lie in [0,1], with mean on a right block at most \((1+\xi)E/(n^2M)\), on taking \(\xi\) to decay more slowly than \(N^{-\lambda}\). The normalized cell scale grows polynomially **even if the mask is much denser than its minimum**:
\[
 \frac{E}{n^2 M}=\Omega\!\left(
      \min\left(\frac{E}{n d_0},\frac{E}{n^2\log N}\right)\right).
\]
The first term grows since \(E/(nd_0)\ge N^{1+\lambda}/n\); the second does because \(2-\epsilon-2\kappa>0\). Choose \(\xi=N^{-a}\) for a fixed sufficiently small a to make the Chernoff exponent polynomial; union bounds over all blocks, right vertices and cells still vanish, without asserting joint independence. Thus every cell has at most \(J=\lceil(1+2\xi)E/n^2\rceil\) requested edges simultaneously. Rounding is negligible since \(E/n^2\) grows by a fixed power. Consequently
\[
           n^2 J=E(1+O(N^{-a'})),\qquad
           D^2/J\le T^2/E=O(N^{\epsilon+2\lambda})
\]
with some \(a'>0\). The same statement holds after padding the n macro vertices to n' (factor \(1+O(N^{-\kappa(1-\gamma)})\)) using tiles of side within a constant factor of \(n^\gamma\) for any fixed \(\gamma<1\). Purely isolated padded blocks have no required edges.

## 3. Bank parameters and expurgation

In all the proofs of C938, replace the former \(D\Delta\) private multiplicity by J and its excess bank multiplier \(D/\Delta\) by \(D^2/J\). The exponents in the new upper bound on the multiplier are **unchanged** (\(\epsilon+2\lambda\)); the key is that the macro exponent \(\kappa\) can be arbitrarily close to \(1-\epsilon/2\) rather than to \(1-\epsilon\). Thus the ordinary-generator bank inequalities are \(c\beta+\epsilon+2\lambda<\gamma\kappa c_0\), exactly the claimed strict conditions after choosing λ small, \(\kappa\) near \(1-\epsilon/2\), and \(\gamma\) near 1. For the trace banks, the single-row/single-column bank interface, actual helper extent, and independent prime-component CRT are precisely the already-audited statements in C938; no characteristic dependence of the mask partition is needed.

For the expurgated signed (or \(2^m\) trace) bound, let \(B=2^L\) be the actual tile side, and \(d/L=\theta+O(1/L)\). Fix \(1/3<\rho<1/2\) and \(\theta<1-H_2(\rho)\). The expected number of nonzero generator messages whose random word has weight \(<\rho L\) is exponentially small. The expected truncated sum of \(2^{-\mathrm{wt}}\) for the other words is at most
\[
      (L+1)2^{d+L(H_2(\rho)-1-\rho)},
\]
since \(H_2(x)-x\) decreases for \(x\ge1/3\). Markov and union bound yield one full-rank code with no low-weight word and \(\Psi\) at most twice that expectation. Choose \(\theta\) below \(1-H_2(\rho)\) to absorb \((L+1)\); in particular \(\Psi=O(B^{-\rho})\). The code may be chosen by exhaustive search. All affected matchings and their crossings are still handled by C893, using direct singleton formulas on bad differences. The signed private excess now decays when \(2\beta<\gamma\kappa\theta\), and bank excess when \(\epsilon+2\beta+2\lambda<\gamma\kappa\rho\). For characteristic \(2^m\) replace each \(2\beta\) there by \(\beta\): use the trace tape with \(w\le k^b\), b chosen near 1, and its bank factor k (rather than \(w^2\)); choose the rate \(r=d/\log_2N\) just above \(\beta\) and ensure \(\epsilon+r+2\lambda<\gamma\kappa\rho\). The mixed-prime expurgated weight-binned version C939 also applies with enlarged macro exponent.

At any fixed \(\epsilon<2/5\), \(\epsilon<(1-\epsilon/2)/2\). Choose \(\rho<1/2\) close enough so \(\epsilon<(1-\epsilon/2)\rho\), then choose fixed \(\beta>0\) sufficiently small compared with both strict margins above. This proves positive thin width uniformly for every such exponent. At \(\epsilon=.375,\rho=.465,\kappa\gamma\) approaching \(1-\epsilon/2=.8125\), the two common budget slacks for the signed \(\beta=.0014\) and characteristic \(2^m\) \(\beta=.0028\) are \(.8125(1-H_2(.465))-.0028>.000074\) and \(.8125\cdot.465-.375-.0028=.0000125\); the strict choices of \(\lambda,\kappa,\gamma,\theta\) fit. There is no assertion of a sharp intrinsic density ceiling at \(2/5\).

## 4. What this does not claim

The mask is arbitrary but must satisfy these density/width conditions. Data outside the output mask may be arbitrary. The leading product lower is merely the independent output flattening E. The claim is not a bound on total additions, bit operations, setup time, or dense matrix multiplication exponent; it is not known here to be prior-optimal. Public arbitrary selected-entry bounded-integer algorithms and their total-time vs product-count distinctions are listed in C938/C937. In particular the novelty contribution here is the **ordinal lift and a broader physical-output density theorem**, not arbitrary selected outputs as a concept.

