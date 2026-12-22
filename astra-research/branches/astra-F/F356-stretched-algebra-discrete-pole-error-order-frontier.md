# F356 — Full integer pole/error-order frontier of minimum-count Laurent tapes

Use the F350 fixed-width weighted simplex tensor
\[
  T=(I,M_{x_1},\ldots,M_{x_q}),\quad
      \mathbb K[x]/(x_1^{a_1},\ldots,x_q^{a_q})^{d+1},
   \quad D=\binom{d+q}{q}\prod_j a_j,\quad q\ge2,\ d\ge1 .
\]
This time require a **single Laurent-polynomial D-term tape** in one scalar t, with integer powers and native real/complex coefficients. It approaches T with residual \(O(t^k)\) for integer \(k\ge1\). Its max-atom pole b means \(\Gamma=O(t^{-b})\) with the least such integer b. The optimal b is exactly
\[
 e_j^{\mathbb C}(k)=\lceil k/a_j\rceil,\qquad
 e_j^{\mathbb R}(k)=\max(\lceil k/a_j\rceil,\lceil k/2\rceil),\qquad
 b_\mathbb K(k)=d\max_j(a_j e_j^\mathbb K(k))+\sum_j(a_j-1)e_j^\mathbb K(k).
\]
The same result holds if the residual is required to have **exact order k**. In particular the minimum absolute leading power in a polynomial-factor degeneration of T using D products (the Bini/BCS convention \(t^b T+O(t^{b+1})\)) is
\[
                   b_{\min}=d\max_j a_j+\sum_j(a_j-1)
\]
over **both** fields. The bound is jointly attainable with normalized aggregate error of degree **one**, although that choice may have a much worse pole/bias ratio than the F350 optimum. In the 3-slice case \(a=(L,1)\), fixed d, the complex optimal relative rate stays near \(d+1\) while the minimum absolute leading power is \((d+1)L-1\). The distinction requires measuring both parameters, not interpreting one as a low error degree. This is a fixed-dimensional matrix-product restriction, not a dense-MM exponent improvement.

## 1. Laurent profiles quantize the continuous bound

The approximate first slice is invertible for sufficiently small nonzero t. In a length-D tape its identity-slice coefficients are nonzero and both other factor arrays invertible. Therefore every joint eigenprofile derivative-coordinate \(\mu_{ij}\) of the normalized tuple is exactly a ratio of two scalar coefficients from the left factor, hence a **rational function** of t. This remains true for any polynomial or Laurent-polynomial factor normalization; no choice of spectral root branches is needed. The eigenline projectors are \(O(t^{-b})\) whenever the whole tape amplitude is.

Apply F350's lower ingredients using \(\varepsilon=O(t^k)\): \(\mu_{ij}^{a_j}=O(t^k)\) in either field and additionally \(\mu_{ij}=O(t^{k/2})\) for the real field. A nonzero rational function has an integer valuation at zero; a zero profile trivially satisfies every bound. Thus \(\mu_{ij}=O(t^{e_j^\mathbb K(k)})\). Choose the basis monomial maximizing its e-weight among \(a\beta+r\) with \(|\beta|\le d,\ 0\le r_j<a_j\), which has weight \(b_\mathbb K(k)\). This product of matrices acts nontrivially in the target, but in the approximate tape its operator norm is \(O(t^{b_\mathbb K(k)-b})\) by the projectors. Therefore \(b\ge b_\mathbb K(k)\). This does not claim that factors of a general Puiseux tape have integer valuations; allowing fractional exponents indeed recovers the different optimized \(\varepsilon\) frontier.

For a polynomial-factor degeneration with aggregate leading power b, scale one leg of each product by \(t^{-b}\). It becomes a Laurent tape with max-atom pole at most b and bias \(O(t)\). Since \(e_j^\mathbb K(1)=1\) for all j, \(b\ge b_{\min}\). In this restricted family this is a lower on the *smallest actual BCS leading power*, not merely the pole of one explicit construction.

## 2. Matching Laurent tape and separate normalized aggregate error degree

For each coordinate j scale all fixed cell roots by \(t^{e_j^\mathbb K(k)}\), where \(e_j\) is the displayed integer. F350's Newton grid on the weighted staircase then gives evaluation matrix
\[
  W=W_0\,\operatorname{diag}
           \left(t^{\sum_j e_j(a_j\beta_j+r_j)}\right)
\]
with fixed invertible W0. The left profiles are bounded polynomials in t, input rows polynomial, and output columns Laurent with max pole precisely the maximal exponent from the formula (the proof above also forces no better factor norm bound). Over C take \(f_{j,b}(x)=x^{a_j}-\alpha_b t^{a_j e_j}\) in each coarse cell for distinct \(\alpha_b\ne0\). Over R take for \(a_j\ge2\) real disjoint mean-zero node sets scaled by \(t^{e_j}\), so all lower coefficients have powers \(\ge2e_j\); for \(a_j=1\) use the ordinary linear factors. In F350's fixed physical matrices the only errors are those lower coefficients, therefore \(O(t^k)\). If needed, add \(\kappa t^k I\) in a single nonidentity slice by shifting *every* corresponding left profile by that common amount (the first slice is exactly I). A fixed real/complex \(\kappa\) avoiding at most one value gives residual of exact order k at no added product or pole cost.

For the simultaneous optimized **absolute** order and aggregate linear error, use a different equivalent grid: enumerate the physical staircase \(S=\{a\beta+r:|\beta|\le d,0\le r_j<a_j\}\), a lower set under coordinatewise domination. In each coordinate use one ordinary node sequence \(t c_0,t c_1,\ldots\) and its ordinary Newton polynomials for every index of S, as in F349. Multiplication in that Newton-index basis is the actual shift of S plus \(t\) times a fixed diagonal, so the normalized entire aggregate is exactly \(T+tE\). Evaluation columns have scales \(t^{|\alpha|}\) and invertible fixed triangular core. The maximum ordinary degree in S is \(b_{\min}\). Multiply all output factors by \(t^{b_{\min}}\) to obtain polynomial factors whose aggregate is literally \(t^{b_{\min}}T+t^{b_{\min}+1}E\). A nonzero E can be chosen. Degree zero would give an exact D-rank tape at a nonzero t, impossible by F350 lower, so normalized aggregate degree 1 is itself minimal.

For k a suitable common multiple (a_j for C, 2 and a_j for R), \(b_\mathbb K(k)/k\) is exactly \(\gamma_\mathbb K\) of F350, so the first quantization optimum for relative error can differ hugely from leading power minimization. This says nothing about optimal interpolation work of Bini conversion and does not conflate an absolute leading power with ordinary rank or normalized error degree.

## Prior and replay

[Ganesh–Koiran–Oliveira](https://arxiv.org/abs/2608.10179) discuss the classical BCS notions of error degree and order of degeneration, and algorithms based on them; [de Silva–Lim](https://arxiv.org/abs/math/0607647) discusses the underlying border/degeneracy phenomena. This family gives a sharp discrete optimum rather than a bound on all tensors. Newton grids/distractions are classical, and the operative additional lower is rational-function quantization of F350's all-tape exponents. The replay `python3 f356-replay/verify_discrete_laurent_orders.py` verifies ordinary simple-Newton shift/diagonal identities and Laurent denominator powers exactly, plus per-coordinate optimal cell exponents for both fields at different k. No publication.
