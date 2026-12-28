# Condition-independent relative-error CP tensor approximation by simultaneous spectral compression

28 December 2026. **Theorem (ordinary real CP rank, explicit sparse input).** Fix order \(d\geq2\), target rank \(k\geq1\), rational accuracy \(0<\varepsilon<1\), and failure probability \(0<\eta<1\). For a real tensor \(A\) given by rational entries let
\[
  D=\inf_{\operatorname{rank}_{CP}(B)\leq k}\|A-B\|_F^2.
\]
There is a randomized algorithm returning a literal CP factorization of rank at most \(k\), with squared error at most \((1+\varepsilon)D\) with probability at least \(1-\eta\), whenever \(D>0\). The result requires neither existence of a best rank-\(k\) tensor nor any bound on the norms of its factors, near-minimizing factors, condition number, or positive optimum. On integer (or common-denominator rational) input its bit time is
\[
  (\operatorname{nnz}(A)+\textstyle\sum_j n_j)\,
  f(d,k,\varepsilon^{-1},\eta^{-1})\,\operatorname{poly}(b,\log(2+\operatorname{nnz}(A)+\sum_jn_j)),
\]
where \(b\) bounds the bit length of the scaled integer entries and the common denominator, and \(f\) is independent of every dimension and all factor norms. The output factors can be rational for the positive optimum case. Arbitrary binary rational input has polynomial bit complexity with the same parameters, by clearing a common denominator; the near-input bit claim for that case is not made. There is also a deterministic FPT-polynomial-bit version (using a polynomial-size four-wise independent sign family), with no failure probability.

At \(D=0\), the algorithm **deterministically distinguishes** whether actual rank is at most \(k\), returning an exact real algebraic factorization if so, or whether the tensor is strictly border-rank-at-most-\(k\) without an actual rank-\(k\) representation, in which case no ordinary relative-error algorithm can return rank \(k\) at zero error. In the latter case it returns the exact distinction and, for any supplied rational \(\zeta>0\), a rank-at-most-\(k\) rational tensor of squared error less than \(\zeta\), with additional polynomial dependence on its binary encoding length. This distinction also applies over real algebraic input with an appropriate exact representation; our time guarantee is stated only for rational input. All ranks are over the reals. No generic tensor format, nonnegative rank, tensor-train model, approximate-rank promise, or rank-growing polynomial-time claim is made.

The central ingredient is a **single common product of mode subspaces** of width \(O(dk/\varepsilon)\) or a bounded-parameter randomized realization of these widths, containing a nearly optimal rank-\(k\) CP tensor for every positive or nonattained optimum. This supplies a direct uniform metric alternative to the iterative, comparator-specific simultaneous-span construction of Song--Woodruff--Zhong (SWZ), and eliminates the extra factor-norm/positive-resolution assumptions of their finite-bit rank-exact relative approximation theorem in the stated input model. We use a different compression and exact small polynomial optimization; classical spectral range finding and real algebraic geometry are credited separately.

## 0. Direct prior and precise improvement

* Song, Woodruff, Zhong, [Relative Error Tensor Low Rank Approximation, arXiv:1704.08246v2](https://arxiv.org/html/1704.08246v2), SODA 2019, Theorems 1.3, C.1 and C.2: Theorem C.1 already proves an input-sparsity fixed-parameter rank-exact approximation in the real computation model for an attained best rank-k tensor, and C.2's precise four-part binary-model theorem imposes factor-norm or finite representation assumptions, with an additive floor in its nonattained zero case. In their Section 1.2 discussion after equation (4) they identify the issue of placing all three factors simultaneously in the three projected column spans, then overcome it with successive comparator-specific sketch regressions and polynomial optimization. We credit that prior construction explicitly. Our uniform projection bound is a distinct metric argument across all competitors (including their limiting sequences); the near-input finite-bit result, exact zero distinction without assumptions, and deterministic FPT-polynomial-bit version are the claimed advances, not the first simultaneous approximation in an exact-real model. Their bicriteria algorithms and ETH parameter lower bounds are retained. The present theorem does not claim their sharper stated exponential dependence on k/epsilon.
* Mahankali, Woodruff, Zhang, [Near-Linear Time and Fixed-Parameter Tractable Algorithms for Tensor Decompositions, arXiv:2207.07417](https://arxiv.org/html/2207.07417), CP-Rank FPT Algorithm following Remark 3: CP output rank k^(d-1) versus exact k for the SWZ solver, with polynomial system solving avoided. Their exact-rank Tucker results and fine-grained lower bounds are distinct.
* Halko, Martinsson, Tropp, [Finding structure with randomness, arXiv:0909.4061](https://arxiv.org/abs/0909.4061), deterministic range-finder estimate Theorem 9.1 and power scheme: the basic spectral range-finder argument is classical; below we give it directly for small integer signs and literal bit height.
* Basu--Pollack--Roy, [Algorithms in Real Algebraic Geometry](https://link.springer.com/book/10.1007/978-3-662-05355-3), existential quantifier elimination, real univariate representations and sampling of semialgebraic sets; we need only their standard fixed-number-of-variables polynomial-bit bounds (or equivalently exact cylindrical algebraic decomposition with its parameter-dependent degree and cost). No black-box real arithmetic optimization assumption is necessary.

Direct arXiv/GitHub/2025--26 searches before the theorem for condition-free rank-exact relative CP approximation, simultaneous mode compression, all-optimum finite-bit tensor approximation, and successors to SWZ did not locate an equal-scope theorem. This is a bounded novelty check. The result is not an assertion that the older rank-exact result was false; its explicit hypotheses are removed in the stated input model.

## 1. Uniform simultaneous spectral compression, including divergent CP factors

Use the Euclidean tensor inner product. Write A_(j) for the mode-j unfolding, with physical mode j as rows. Let P_j be *any* orthogonal projectors in these mode spaces, P=⊗_j P_j, and define the mutually orthogonal projections
\[
  E_j=(\bigotimes_{i<j}P_i)\otimes(I-P_j)\otimes
              (\bigotimes_{i>j}I),\qquad I-P=\sum_j E_j.
\]
These identities follow by telescoping the ordered product. For an arbitrary real CP rank-at-most-k tensor B, both PB and each E_j B have CP rank at most k, since every factor is transformed by a fixed linear map, and the mode-j unfolding of E_j B has ordinary matrix rank at most k. Orthogonality gives the exact difference
\[
 \|A-PB\|_F^2-\|A-B\|_F^2
   =\sum_j\{\|E_jA\|_F^2-\|E_j(A-B)\|_F^2\}.
\]
For each j the brace is at most the sum of the top k squared singular values of (E_j A)_(j), by ordinary best matrix rank-k approximation: we compared with the literal rank-at-most-k matrix (E_j B)_(j). It is therefore at most
\[
 k\|(E_j A)_{(j)}\|_{op}^2
 \leq k\|(I-P_j)A_{(j)}\|_{op}^2,                 \tag{1}
\]
because the projectors on other modes multiply the unfolding on the right by a contraction. This bound applies uniformly to every B, however large or ill-conditioned its CP factors. There is no postselection or approximation to those factors.

Define t_j^2=\sum_{\ell>k}\sigma_\ell(A_{(j)})^2. Every CP rank-k competitor gives a rank-k unfolding, so t_j^2≤D, including when the infimum is not attained. For r≥k the inequality
\[
 \sigma_{r+1}(A_{(j)})^2\leq t_j^2/(r+1-k)
\]
uses only the r+1−k singular values after k (pad by zeros). Choose
\[
 r=k+\lceil16dk/\varepsilon\rceil.
\]
If \(\|(I-P_j)A_{(j)}\|_{op}\leq2\sigma_{r+1}(A_{(j)})\) simultaneously, then the total in (1) is at most \(\varepsilon D/4\). Thus, writing D_P for the infimum over actual CP rank-k tensors with all mode factors in ran P_j,
\[
 D\leq D_P\leq(1+\varepsilon/4)D.                     \tag{2}
\]
The upper bound follows by taking a sequence of actual B with squared loss tending down to D, and projecting each one. The map PB remains actual ordinary CP rank at most k, even when those factors diverge. This is not a border-rank relaxation of the output. The infimum identity remains valid even when D=0.

## 2. Sparse integer spectral range finding with elementary finite sign probability

For one unfolding M of shape n by m, discard unused zero columns, retaining their labels only for the input traversal. If m or n is small we may use the whole column span or the whole row-coordinate space, respectively. Otherwise put s=ceil(120 d r^2/eta). Draw an m by s bank Omega of independent uniform signs (four-wise independence across all entries is enough below), and compute the *integer* bank
\[
 Y=(MM^T)^q M\Omega,\qquad q=\lceil\log_2(2m+1)\rceil.
\]
When the physical integer input has a global rational scale, apply this construction to the scaled integers; scaling M by a nonzero constant does not change the span. All iterations are actual sparse multiplies M and M^T, not formation of a dense Gram matrix. Retain independent columns by exact small Gram tests. P_Y is the mathematical orthogonal projector onto this span; it need not be explicitly formed. If n≤s we may take the identity on the whole row-coordinate space. If m≤s we may take the actual independent columns of M, obtaining zero spectral residual. In both cases the width is at most s.

Here is the probability and deterministic range estimate. Write M=U Sigma V^T, r0=min(r,rank M), and split the sign bank in the right singular basis as Omega_1=V_1^T Omega, Omega_2=V_2^T Omega, where V_1 holds the first r0 right singular vectors. Complete the right basis including null directions as needed. For a single column z=V_1^T omega, E zz^T=I and E||z||^4≤3r0^2; the latter follows by expanding the four sign moments, or applying E z_i^4≤3 and Cauchy--Schwarz to z_i^2 z_j^2. The centered matrices of distinct columns are orthogonal in the expected Frobenius inner product even for merely four-wise signs across the full bank. Consequently
\[
 \mathbb E\|s^{-1}\Omega_1\Omega_1^T-I\|_F^2
 \leq3r^2/s.
\]
Markov gives failure probability at most 12r^2/s for the event that the last Frobenius norm is at most 1/2. On this event Omega_1 has full row rank, and ||Omega_1^dagger||≤sqrt(2/s). Also ||Omega_2||≤||Omega||_F=sqrt(ms), literally for every sign bank. Put p=2q+1, B=(MM^T)^q M, whose nonzero singular values are sigma_i(M)^p with the same left/right modes. For any right test vector x=(x_1,x_2) in these coordinates, subtract from Bx the vector Y Omega_1^dagger x_1 in ran Y. The top block cancels exactly, and the remaining block is Sigma_2^p(x_2−Omega_2 Omega_1^dagger x_1), giving
\[
 \|(I-P_Y)B\|_{op}\leq\sigma_{r+1}(M)^p\sqrt{1+2m}.
\]
If rank M≤r this means exact span, not an inverse condition estimate. Finally for z∈ran(I-P_Y), ||z||=1, Jensen's inequality for the eigenvalue weights of MM^T gives \((z^TMM^Tz)^p\leq z^T(MM^T)^p z\). Maximizing over such z and taking roots yields
\[
 \|(I-P_Y)M\|_{op}\leq \|(I-P_Y)B\|_{op}^{1/p}
  \leq2\sigma_{r+1}(M).
\]
The event is for the fixed input unfolding, with no adaptive query condition. A union bound over the d unfoldings gives probability at least 1−eta (in fact at least 1−eta/10). Neither a large singular-value gap nor a bound on the conditioning of Omega_1 other than this fixed event is used. The rank cap on Y is s, fixed solely by the displayed parameters.

For deterministic enumeration, index all needed signs in all unfoldings by distinct elements of a field GF(2^a) of cardinality between H and 2H, H the total number of sign positions plus 2. Its construction by enumeration of monic irreducible binary polynomials takes polynomial time in H (irreducibility tested by modular Frobenius/gcd). Choose all four coefficients of a cubic over this field, evaluate at each distinct label, and apply a fixed nonzero F_2-linear coordinate map to obtain one fair bit and hence one sign. Uniform choice among ≤(2H)^4 possibilities has exactly four-wise independent signs (Vandermonde for distinct labels). One choice is simultaneously good by the preceding positive-probability bound. Enumerate these choices, solve each small polynomial problem as in Section 3, and keep the least *exact infimum*, breaking ties arbitrarily. This adds a polynomial in the active input size with exponent independent of d,k,epsilon,eta, times a fixed-parameter factor, rather than requiring exponential sign enumeration. One can instead keep the least actual certified output value for positive D, with the same bound. The randomized version uses a single set of sign banks and does not enumerate.

## 3. Exact small optimization, physical factor output and the zero case

Call the independent columns of each constructed bank Y_j. Its width h_j≤s and Gram G_j=Y_j^T Y_j is positive definite by the exact independent-column test. Any CP rank-at-most-k tensor wholly supported in these mode spaces has a factorization with factors in these mode spaces: apply the physical projectors to an arbitrary CP factorization of that tensor, which leaves it unchanged. Therefore it has exactly the form
\[
 Z(x)=\sum_{a=1}^k\bigotimes_{j=1}^d(Y_j x_{j,a}),\quad x_{j,a}\in\mathbb R^{h_j}.
\]
Conversely every such tensor has actual CP rank at most k. We do not optimize over arbitrary core tensors or a rank relaxation. The small objective is the exact polynomial
\[
 F(x)=\|A\|_F^2-2\langle T,C(x)\rangle+
             \langle C(x),(\bigotimes_jG_j) C(x)\rangle,
 \quad T=(\bigotimes_jY_j^T)A,\quad
 C(x)=\sum_a\bigotimes_j x_{j,a}.                     \tag{3}
\]
This identity is the actual squared residual to the original input A, including its whole orthogonal complement. No orthonormal basis or approximate Gram root is needed. Its variables number at most dks, its degree is at most 2d, and all coefficients are integers for integer input. The core T is computed by traversing the actual nonzero entries, adding their contribution into the product of the small coordinates. The physical output is the factor list Y_j x_{j,a}. Exact rational/real algebraic sample points produce exact rational/algebraic factors by these linear combinations.

Use a standard exact fixed-variable real quantifier-elimination algorithm on the formula exists x: F(x)<t, with one free coordinate t. Its truth set is precisely the open ray (D_P,infinity) by the definition of the infimum. Thus quantifier elimination and univariate real-root isolation determine D_P exactly as a nonnegative real algebraic number, including when the infimum is not attained. For positive D_P isolate it to select a rational t with
\[
 (1+\varepsilon/8)D_P<t<(1+\varepsilon/4)D_P.
\]
The open feasible set F(x)<t is nonempty. Use exact semialgebraic sampling to obtain an algebraic point in it, or a rational point by further rational interval isolation and rounding with exact evaluation of (3). All bit lengths and refinement counts here are bounded by a fixed-parameter polynomial (indeed a parameter factor times a polynomial in the coefficient bit length): fixed-variable elimination, sample-point representation and isolation give degree and log-height bounds of this form. Strict positivity of D_P, and strict slack t−F(x), provide nonzero algebraic quantities with a separation bound of that same form. No bound on a competitor factor is imposed; algebraic output size is a consequence of the small polynomial input. From (2),
\[
 F(x)<(1+\varepsilon/4)^2D\leq(1+\varepsilon)D
\]
for epsilon<1. The exact polynomial optimizer may take time exponential in the displayed parameter dimensions, which is allowed and necessary in light of known hardness; the input-size dependence does not depend on these dimensions in the exponent except through the stated fixed parameter factor.

For zero optimum we first do a **deterministic exact test of all mode ranks**. In each unfolding accumulate at most k independent columns starting from the empty bank B. Maintain its exact small Gram and obtain the projection coefficient of any streamed column a by c=(B^T B)^−1 B^T a. The scalar residual ||a||²−c^T B^T a detects dependence exactly, with no cancellation threshold. If positive, append this column, update the Gram and stop if rank k+1 is reached. Sparse dot products B^T a cost O(k nnz(a)) using stored basis coordinates; Gram inverses and small products have parameter-only arithmetic size. An unfolding of rank greater than k proves D>0 by its matrix singular-value tail; hence no zero case is missed even on a failed random tape.

If all mode ranks are at most k, their exact column spans give projectors with PA=A. Projecting any competitor onto the product subspace cannot increase the error (orthogonal decomposition with PA=A). Thus D_P=D exactly. Solve (3) in this exact smaller core deterministically. If the infimum is zero, use the additional existential formula F(x)=0. A positive answer gives exact real algebraic factors, with ordinary CP rank at most k. A negative answer proves there is a sequence of ordinary rank-k tensors converging to A but no exact such tensor: the strictly unattained border case. The latter is not misreported as an exact rank-k relative approximation. For any prescribed rational ζ>0 sample the nonempty open set F(x)<ζ and output actual rational physical factors, as above. If the exact smaller core has positive optimal residual, the positive procedure applies without any random tape. These are all cases. For the zero tensor return zero factors directly.

## 4. Bit and work budgets

Let N=2+nnz(A)+Σ n_j, and store the input as indexed nonzero entries. Across each unfolding, use the active column list of length at most nnz(A) (sort tuples of original indices). Computing M Omega and q alternate M^T/M applications traverses its nonzeros O(log N) times, with at most s columns and O(sN) storage. Integer entries in the actual banks have O((b+log N)log N) bits: each multiplication is a sum of at most N products by input entries of b bits and there are 2q+1 such operations. Exact independent-column and low rank checks use Gram matrices of parameter-bounded order, determinants or exact Gaussian elimination, and dot products against stored bases; their integer/rational heights are a fixed-parameter multiple of this bit bound. These observations also justify the exact zero test cost, including updating a basis at most k times and never scanning a dense unfolding's absent entries.

The integer Gram and small T contractions in (3) have parameter-bounded dimension, with bit height a parameter multiple of the Y height and input bit length plus O(log N) for summation. Computing them uses O(f(d,k,epsilon^−1,eta^−1)N) scalar operations. Forming the full polynomial coefficients uses parameter-only additional operations. Standard integer/rational arithmetic with these bit lengths and exact fixed-variable polynomial algorithms gives the announced N times a fixed-parameter factor times poly(b,log N) bit bound in the randomized case. The output factor coordinates are explicit, not an opaque huge-height real oracle; storing the small algebraic solution/isolating intervals and physical rational basis is also permitted for the exact zero case. One can output each physical factor entry by the stated linear map without increasing its algebraic degree and coefficient bit bounds beyond parameter times poly(b,log N). The deterministic sign enumeration uses H≤d s N, obeying the claimed FPT-polynomial-bit budget. Existence of an arbitrarily accurate rational solution of a *strict* inequality follows from rational density and continuity, and is effectively certified by the root/height bounds, not assumed in the equality branch.

For arbitrary rational data, multiply all entries by the product of denominators (an integer with at most the total input bit length), perform the integer theorem, and divide one physical factor in each CP term by that scale. Square the scale appropriately in the loss/ζ parameter. This proves general rational polynomial-bit complexity but does not silently assign all arbitrary-rational input denominators a common short machine word. We assert no numerical fixed-native-precision rate.

## Reproduction

The deterministic exact controls in verify.py exercise physical CP rank-preserving projections, the disjoint tensor projection identity, the objective difference and per-mode matrix rank bound, actual integer sign-power banks, exact Gram/core objective with nonorthonormal rectangular bases, mode-rank test and a border-but-not-rank-two example. Algebraic repeated-limit optimality and the all-input probability theorem follow from the symbolic proof, not sampling. Run bash replay.sh. Independent hostile proof reviews and exact coefficient replay passed (1,088 exact controls, byte-identical).
