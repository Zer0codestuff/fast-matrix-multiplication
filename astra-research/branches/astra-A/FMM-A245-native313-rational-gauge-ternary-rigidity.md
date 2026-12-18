# No rational global/projective gauge ternarizes the four-even 313 scheme

This certificate concerns one explicitly verified tensor decomposition, `FMM-A226-native313-eight-even-gauges-EXACT.json` (SHA-256 `d4f602a4e5384986766f8ee06745e4e5ff5ddeb56164f0770cc3ee37fb019474`). It does **not** preclude a ternary decomposition with 313 products obtained by a genuine local/non-global rewrite. Product permutations and per-term rescalings whose product is one are allowed in the obstruction.

## General valuation lemma

Let the mode dimensions be (d_k=n_kn_{k+1}) (indices cyclic), let (r) be the number of ordered triples of primitive integer coefficient vectors, and write (M_k=P_k\otimes P_{k+1}^{-T}) for the action on the mode-(k) vector space, up to placement of row-major coordinates. For each mode take a collection of determinant-\(\pm1\) bases (B) chosen from the (r) vectors. The following finite conditions suffice for rational projective gauge rigidity:

1. There are strictly positive rational weights (w_{k,B}) with sums (L/d_k), and \(\sum_{B\ni j} w_{k,B}\) is the same for all (k) at each product slot (j).
2. The simultaneous linear equations \(\sum_{j\in B}x_{k,j}=\sum_{j\in B'}x_{k,j}\) (all supported bases in one mode), together with \(\sum_k x_{k,j}=0\) for each slot, have only the solutions constant in (j) in each mode with the three constants summing to zero.

Suppose a rational gauge followed by term-wise rescalings of product one makes every coefficient vector integral and primitive (in particular, any nonzero ternary vector meets those conditions). At a prime (p), let (v_{k,j}) be the minimum (p)-adic valuation among entries of (M_k a_{k,j}). To make a vector primitive the rescaling must have valuation \(-v_{k,j}\), so \(\sum_k v_{k,j}=0\). For a unimodular source basis (B), the determinant valuation of the normalized image basis is
\[
 \delta_k-\sum_{j\in B}v_{k,j}\ge0, \qquad \delta_k=\nu_p(\det M_k).
\]
Take the weighted sum of these inequalities, over all modes and bases. Its value is zero: common marginals cancel the slot valuations, and \(\sum_k\delta_k/d_k=0\) because each physical-basis determinant occurs once positively and once negatively after division by mode dimension. Every weight is positive, hence every inequality is equality. Condition 2 makes (v_{k,j}) constant in (j) at each prime. The constants sum to zero. A *single scalar per mode*, with product one, therefore replaces all the absolute term-wise rescalings; any remaining factor rescaling is a sign. These three uniform scalars can be absorbed as scalings of the (P_k), since their product is one. The resulting raw (M_k) are integer matrices: each source mode contains a unimodular basis.

Finally a rational triple of (P_k) inducing integer Kronecker maps is equivalent, by a common scalar on all (P_k), to a triple of unimodular integer matrices. Indeed let (a_k,b_k) be minimum entry valuations of (P_k,P_k^{-1}) at (p). Then (a_k+b_k\le0) because (P_kP_k^{-1}=I); integrality of each Kronecker map gives (a_k+b_{k+1}\ge0). Summing forces all these inequalities to equality and all (a_k) to be the same. A common (p)-power scalar makes the matrices and inverses integral at this prime. Apply this at the finitely many relevant primes. Thus a ternary point in the rational term-wise-scaled orbit would already be a ternary point of the ordinary unimodular orbit, up to signs.

## The rank-313 certificate

- A242/A243 provides 114, 335, and 655 determinant-\(\pm1\) bases in the three modes and exact strictly positive rational weights, verified independently. The simultaneous evaluation matrix has rank 937 over F2; hence it has rank at least 937 over Q, and its two known constant degrees of freedom give equality (\(3\cdot313-2=937\)). This verifies the lemma at all primes, without a probabilistic field check.
- A231/A232: primitive rank-one coefficient matrices constrain both physical factor directions independently. The resulting finite per-axis envelopes are complete. For every allowable central basis the two other axes fail already at the rank of their allowed rows or columns, before possible coupling through the last coefficient matrix.
- A244 verifies that enumeration independently, by scanning **all 480,700** seven-subsets of the 25 allowed central inverse-basis columns, using exact unit-dot matching rather than the A232 recursive approach. Exactly 353 have an allowed dual basis. For every one, at least one lateral span has rank below its required physical dimension. The independent rank histograms and central-basis ledger are in `FMM-A244-native313-exhaustive-gauge-audit.json`.
- A236 separately gives a four-equation contradiction for all diagonal gauges even with arbitrary term reweighting; A242–A244 is stronger (arbitrary rational matrices in the three physical spaces).

These are local exact artifacts, not publication or a general ternary lower bound.
