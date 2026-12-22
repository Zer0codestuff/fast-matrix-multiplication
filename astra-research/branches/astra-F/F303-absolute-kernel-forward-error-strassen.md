# F303 — Certified Strassen forward-error bases 3.338301 and 5.481306 from the absolute coefficient kernel

**Result.** In ordinary real floating-point arithmetic with the standard relative-rounding model (no overflow/underflow), there is an exact classical rank-seven Strassen recursion, using a fixed two-level cyclic pattern and \(7^L\) scalar products at size \(2^L\), such that
\[
 \|\widehat C-AB\|_{\max}
 \le 1.311\,\gamma_{5L+1}\,(3.338301)^L\|A\|_F\|B\|_F ,
 \qquad
 \|\widehat C-AB\|_{F}
 \le 1.132\,\gamma_{5L+1}\,(5.481306)^L\|A\|_F\|B\|_F ,
\]
where \(\gamma_j=j u/(1-ju)\) and \((5L+1)u<1\). These are **bounds on actual recursive forward error under the stated model**, not claims of attainable worst-case errors; they use explicit primitive local additions, not an expanded algorithm requiring exponentially many extra additions. Basic Strassen addition complexity \(O(7^L)\) is preserved. The two-level signed tape and all operator-norm comparisons are verified over \(\mathbb Q\).

The mechanism differs from F293–F301: these optimized a coefficient proxy that sums positive rank-one term norms before taking an output maximum. Here the matrix of absolute bilinear coefficients is kept intact **until** applying the operator norm. The older \(4.470367\) Frobenius-input/maximum-entry **sum-of-term-norm** rate is not beaten within that proxy and its bounded-width impossibility does not apply to this tighter norm. In particular this is no direct claim against the well-known max-entry-**input** stability rate 8, whose normalization is different; replacing each input Frobenius norm by \(2^L\) times max-entry multiplies the coefficient base by 4.

## 1. Absolute coefficient kernels for actual hierarchical evaluation

For the fully expanded rank-one tape at depth \(L\) and fixed output coordinate \(x\), let
\[
 E_x[i,j]=\sum_t |W_t[x]\,U_t[i]\,V_t[j]|.
\]
Here \(t\) ranges over scalar leaves, \(i,j\) over original input entries, and all factors are exact. This positive matrix is **not** the entrywise absolute value of the exact matrix multiplication tensor slice: the absolute value is taken at each individual leaf contribution before summing. The matrix of all output kernels in rows will be denoted \(F\), i.e. \(F[x,(i,j)]=E_x[i,j]\).

Implement exactly the classical signed local formulas, physically permuted as below, evaluating each two-input signed sum with at most one addition (negations are exact) and each output's at most four signed leaf-block contributions with at most three additions. Zero terms are skipped. The operations performed are the ordinary hierarchical recursion: there is no need to evaluate the expanded forms or materialize \(E\) or \(F\) at runtime. For a fixed output and scalar leaf, each input coefficient for that leaf is a product of local signed coefficients at its arithmetic path, with an original input coordinate uniquely specified at each level by the block indices. Similarly the output reconstruction goes through a unique local coefficient at each ancestor of that leaf. If an original pair \(A_i,B_j\) occurs for multiple leaves they are treated as distinct contributions, as required by the definition.

After evaluating, write each rounded addition as \((z_1+z_2)(1+\delta)\) with \(|\delta|\le u\), and the rounded scalar product as \(z_1z_2(1+\delta)\). Expanding the **computed** hierarchical expressions gives each intended signed leaf contribution \(W_t[x]U_t[i]V_t[j]A_iB_j\) multiplied by a product of rounding factors. Its left form has at most \(L\) factors (one per level), its right form at most \(L\), the final reconstruction at most \(3L\), and the scalar multiplication one. Factors may be repeated or correlated across distinct monomials; the root-expansion identity only uses that each contribution uses at most \(5L+1\) factors. Comparing to the exact sum, the standard product bound yields
\[
 |(\widehat C-AB)_x|\ \le\ \gamma_{5L+1}\,|\operatorname{vec}A|^\top E_x|\operatorname{vec}B| .
\]
This handles cancellation and zero intermediate values without any assumption of relative accuracy of a completed dot product. The Frobenius/max consequences are respectively
\[
 \|\widehat C-AB\|_F\le\gamma_{5L+1}\|F\|_{2\to2}\|A\|_F\|B\|_F,\qquad
 \|\widehat C-AB\|_{\max}
 \le\gamma_{5L+1}\max_x\|E_x\|_{2\to2}\|A\|_F\|B\|_F.
\]
The Frobenius inequality permits arbitrary vectors in the tensor-flattening input, rather than only the true decomposable vector \(|\operatorname{vec}A|\otimes|\operatorname{vec}B|\); it can be conservative. It is not the previously used \(L^2\) output norm of the vector of termwise sums. No root-sum norm estimate on random sign perturbations is involved.

## 2. Two-level 49-product pattern and integral positive matrices

Use the standard trace-oriented seven terms of F295, **ungauged** (integer factors \(0,\pm1\)). Number a physical orientation by \(2p+q\) where \(p,q\in\{0,1\}\) swap the two physical left rows and right columns respectively. In trace orientation the left coefficient matrix is permuted by rows \(p\), right by columns \(q\), and the trace output coefficient by rows \(q\), columns \(p\). At the root choose \(0\). Its seven children in the standard term ordering choose
\[
 (0,3,2,3,2,1,1).
\]
Their two-level exact bilinear map is ordinary \(4\times4\) MM: it follows by ordered block composition of exact orientations, and the standalone exact replay also verifies all 4096 signed Brent equations. These are row/column permutations of actual matrix entries; they require no numerical basis changes.

For this fixed macro, the \(16\times16\) integer kernels \(E_x\) and the \(16\times256\) integer output flattening \(F\) have certificates
\[
 \max_x\|E_x\|_{2\to2}<(3.338301)^2,\qquad
 \|F\|_{2\to2}<(5.481306)^2 .
\]
Specifically, on each slice verify all positive rational LDL pivots of \( (3.338301)^4 I-E_x^\top E_x\); on the flattening use \( (5.481306)^4 I-FF^\top\). The observed numerical values (not proof) are \(11.14425200014\) and \(30.04470461990\) at macro scale. The standard unrotated one-level tail, used when \(L\) is odd, likewise has certified bounds \(4.373\) and \(6.200\), respectively. At odd depth those differ from one macro-equivalent one-level base by factors \(<1.311\) and \(<1.132\), and at even depth no factor is needed.

## 3. Repeat the macro without a new norm bound at every depth

At every pair of levels repeat the same macro at **every** descendant product. The expanded signed factors, in tensorised coordinate order, are Kronecker products across these macro layers (plus an optional ordinary single-level tail). The absolute kernels also factor **as matrices**, not merely as termwise bounds: for each fixed word of macro output indices, the sum over all independent macro product indices separates, giving \(E_{x_1}\otimes\cdots\otimes E_{x_s}\) up to input coordinate permutations. The full flattening similarly becomes a Kronecker product up to permutations grouping the input pair coordinates. The Euclidean operator norm is multiplicative under Kronecker products and invariant under these permutations. Thus the rational certificates of §2 give both stated forward-error bounds. The choice of macro is fixed forever and needs only constant schedule state; this is entirely consistent with the older fixed-width lower for the *larger* sum-of-term-norm coefficient proxy.

## 4. Prior bounds, scope and reproducibility

Brent, [*Algorithms for Matrix Multiplication*](https://maths-people.anu.edu.au/~brent/pub/pub002.html), and [Ballard et al., *Improving the Numerical Stability of Fast Matrix Multiplication Algorithms*](https://www.osti.gov/servlets/purl/1356986), are foundational floating-point error analyses. [D'Alberto](https://doi.org/10.4236/alamt.2014.41002) already exploited nonuniform schedule switching. [Dumas–Pernet–Sedoglavic, arXiv:2506.19405](https://arxiv.org/html/2506.19405v1), §4 equations (91)–(92), use a Frobenius-input relaxation based on summing termwise norm products prior to taking the output norm. The claim here is the explicit tighter absolute-kernel bound and its exact fixed macro certificate, not invention of switching, rounding propagation, absolute values, or induced norms. A limited search found no matching numerical certificate but does not establish public priority or dominance over every possible normalization or schedule. Frobenius and maximum-entry outputs are separately reported; no empirical error or hardware speed claim is made.

`f303-replay/check_macro_operator.py` verifies 256 one-level signed Brent equations, 4096 macro equations, all exact positivity pivots and both constants for the odd tail. The C++ scout only finds candidates numerically; no optimality claim over V4 orientations, depth-two choices, or other bases is needed by the proof. No publication.
