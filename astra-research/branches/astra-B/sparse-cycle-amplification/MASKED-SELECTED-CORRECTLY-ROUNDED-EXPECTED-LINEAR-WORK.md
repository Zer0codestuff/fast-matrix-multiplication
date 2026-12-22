# Certified correctly rounded selected products at near 2E expected paired cost

Constructive B delta to exact-coarse p-dependent no-FMA b51c99fa… and audited pinned logarithmic positive norm a4efaba2…. Same audited one-shot affine mask and 2w within width cap. Exact answer here means correctly rounded to p **on the already stored p-bit inputs**, not on the original real values before storage.

## 1. Statement

For q=2^m, Q=q^950, E=Q³ and 2w≤Q^(1/285000), there is a no-data-FMA algorithm with actual p-bit main arithmetic and a rare exact integer fallback. For all p≥C log₂ Q (fixed absolute C for this pinned family, with ideal exponent range), it always returns the correctly rounded selected dot products on bounded p-bit stored arrays. On independent uniform [−1,1] real inputs then stored at p:
- all E preliminary outputs are already correct with probability 1−Q^O(1)2^−c p;
- verified total uses O(E) expected work and 2E+o(E) expected paired data products, including charged fallback integer multiplies; as before setup of the fixed affine circuit is outside the arithmetic count;
- usual same-format p-bit arithmetic, exponent inspection, comparisons and no data FMA execute the main pass. Exact arbitrary dyadic arithmetic is used only for ambiguous outputs, and may be slow on adversarial data.

For fixed p=Θ(log Q) the p-bit storage/significands/exponent valuation in the main arithmetic can be implemented in a bounded number of word chunks on the usual exponent-access model. The expected work statement includes conservative bit-operation charges for the rare fallback; it does not claim measured hardware speed, worst-case O(E), or a fixed IEEE exponent range.

## 2. Preliminary centers and exact interval certification

Use two-call half-grid algorithm b51c99fa…: coarse integral tape exact at p, one balanced width-double ordinary p tape for all omitted terms. Let z_e be the **exact sum** of the p-bit coarse output and the p-bit cross output, not its final rounded result. Audited path bounds give
```
   |z_e−T_e(stored)| ≤ Q^A u^(3/2),   u=2^(−p),
```
uniformly on the bounded data box for p≥C₀ log Q and fixed A. Take representable dyadic ε≥that bound within factor 2, using p-known exponents. TwoSum at p yields h_e=RN_p(z_e), l_e with h_e+l_e=z_e exactly. Find the smaller/larger representable neighbors of h_e (via exponent/sign/comparison; exponent jumps need no estimate) and their half-gap distances d_−,d_+. If h_e=0, declare ambiguous unless there is a separate exact zero certificate; unlimited-exponent zero has no immediate nonzero neighbor. Otherwise certify when
```
                    −d_− < l_e−ε   and   l_e+ε < d_+ .
```
These exact strict comparisons of sums of two p-bit numbers to a p-bit half-gap can use TwoSum and its residual: if the rounded leading sum differs from the comparator, its side already determines strict order by monotonicity of RNE; if equal, the returned exact residual's sign resolves it. Thus the closed error interval lies inside the open rounding cell of h_e, irrespective of tie parity. For failure use exact dyadic dot evaluation and final correct ties-even round. It is always correct, even if a true midpoint or very tiny nonzero output was present. Failure implies true T_e is within 2ε of some midpoint (or ≤ε from zero); even if z_e's cell crosses a binade edge this can be controlled by including neighborhoods of binade boundaries in the exceptional event analysis.

## 3. Quantitative rare ambiguity on the actual stored data

Each selected dot has the same marginal law, independent of graph correlations. Denote by t_* the continuous dot before input storage and t its exact dot after p-bit storage. Uniform boundedness gives |t−t_*|≤2wu. For any center a and 0<δ<1, by fixing Y_1 and all terms except X_1,
```
 P(|t_*−a|≤δ) ≤ E[min(1,δ/|Y_1|)] = δ(1+log(1/δ)).
```
This elementary interval bound disposes of |t|<2^(-p/40) and neighborhoods of each relevant dyadic binade edge of width 2ε using O(p+log Q) edges. The resulting probabilities are Q^O(1)2^(-c p) for sufficiently large C log Q, with absolute c>0. For the other macro bins e from −p/40−O(1) to O(log Q), set s_e=2^(e+1). The event that t is within 2ε of a relevant p-bit rounding midpoint is then
```
  dist(2^p t / s_e, 1/2+Z) ≤ 2ε/(u s_e) ≤ 2^(-p/100)
```
by p≥C log Q with C large relative to A.

For this scalar phase we need neither joint Haarness nor independence across outputs. Use the same quantitative binade-clipped geometric sum argument as MASKED-ACTUAL-RNE-EXACT-LINEARS-FINITE-P.md §3, here directly with coefficient m/s_e for the first lane. Explicitly hold all but stored X_1,Y_1 fixed, discard |X_1| or |Y_1|<2^(-p/40) **once globally** (probability negligible; do not pay it per Fourier frequency), and discard the individual input binade junction atoms (O(p u)). For fixed Y_1 and other variables, the target binade cuts the X_1 p-lattice into at most two contiguous intervals. In an input binade with signed grid spacing u h_x, phase step as X_1 varies is h_x (m/s_e)Y_1. It is affine monotone as Y_1 varies on its own binade lattice. For 1≤|m|≤2^(3p/100+O(1)), |m/s_e| lies between 1/(2w) and 2^(0.06p+O(1)). Treat near-integer phase steps within 2^(-p/2) by the elementary progression counting bound; on the rest the clipped geometric sum is small. Summing over O(p²) pairs of input binades gives per-frequency error bound ≤Q^O(1)poly(p)2^(-0.4p), more than enough for these frequency counts. On each target bin use a Lipschitz periodic majorant of the midpoint window of width O(2^(-p/100)), and a Fejér polynomial of degree ≤2^(3p/100+O(1)) with uniform error O(poly(p)2^(-2p/100)); its constant Fourier term is O(2^(-p/100)), and all nonzero terms are bounded by the geometric estimate. This gives per-output ambiguity ≤Q^O(1)2^(-c p), after adding low-magnitude and boundary events. For the mean probability one may either pay the polynomial number of target bins or use their disjoint masses in the zeroth terms. Ties are included, not excised by probability zero at finite p. A union bound over the E edges gives the probability claim even with arbitrarily dependent selected outputs.

## 4. Fallback work and honest model

The main pass and certifications cost O(E) operations with exponent inspection. For an ambiguous edge, express its two vectors on a common binary grid using the smallest exponent, multiply signed integer significands, exactly accumulate the integer dot, and correctly round the result. Long integer work by even schoolbook multiplication is O(w(p+D+log w)^C) elementary bit operations, where D is the maximum absolute negative stored-input exponent over the arrays, ignoring exact zeros, and C absolute. The input bound and uniform law give P(D>d)≤O(N 2^(-d)) for d≥O(1); hence all fixed moments of D are O((1+log N)^k). This still holds under p-bit storage with unlimited exponent range. Cauchy–Schwarz bounds expected rare fallback per edge by w poly(p+log Q) times sqrt(ambiguity probability), irrespective of dependence of fallback cost on that event. Choosing p≥C log Q with C larger makes the total o(E), and the same bound covers counting all fallback integer data products conservatively. Exact worst-case fallback can be larger, but correctness holds for every bounded stored dyadic input, with arbitrary finite exponents. Main p-known shifts and verification branches plainly lie outside the fixed coefficient no-FMA precision-first lower.

Both the general check-then-refine idea and exact accumulator are standard: [Ziv, *Fast evaluation of elementary mathematical functions with correctly rounded last bit*](https://research.ibm.com/publications/fast-evaluation-of-elementary-mathematical-functions-with-correctly-rounded-last-bit) and [Kulisch–Snyder, *The exact dot product*](https://grouper.ieee.org/groups/1788/email/pdfhsP_kVVcoq.pdf). A different arithmetic model is already available: if common-grid mantissa integers fit O(1) extended words, run the exact integral affine tape modulo a large power of two and round the recovered integer once (cf. [Uznański's fixed-point Word RAM appendix](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex)). That gives one exact modular tape in the bounded-exponent case and is not beaten here by a count on standard p-bit floating products. The new content here is an audited near-leading selected-output **ordinary-floating main** circuit with absolute error below one ulp scale, plus an actual stored-input scalar phase anti-ambiguity guarantee over every edge, with exceptional exact integers only as fallback. No dense exact-rank or fixed machine performance claim.
