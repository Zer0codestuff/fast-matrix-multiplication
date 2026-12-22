# D852 — The trace-lift RMS rate with every linear stage rounded

D851 obtained limiting Frobenius variance factor two for the DPS48 recursion by enlarging its central physical axis and pushing normalized trace to genuine scalar leaves. It required exact linear arithmetic. Here that assumption is removed **in mixed precision**: input/output SLPs, every added Walsh butterfly, and the final leaf sum can all be stochastically rounded. Exact changes of sign, powers of two, permutations, and coordinate selection remain exact. Inputs are supplied real numbers; the low-precision multiplication rounds their **supplied** product, not the product of first re-quantized operands. Use centered, normal-range arithmetic with conditional relative variance parameters \(v^2\) for linear operations and \(w^2\) for leaf products, implementing the two encoder streams independently and child calls with independent new coins. Adjacent-neighbor binary SR is an example under the usual no overflow/underflow assumption. No relative magnitude bound on an innovation is needed.

Let \(N=4^k\), \(k\ge1\); choose \(s=4^h\) the least power of four at least \(k\). Write
\[
  S_0=\|A\|_F\|B\|_F,\quad
  D_s=\max\{2(h+1)+8,\ 4h\},\quad
  \epsilon=(1+v^2)^{D_s}-1.
\]
If \(0<w\le1/16\) and
\[
  \epsilon\ \le\ \frac{w^2}{56684(s^2+2)},
\]
then this genuinely rounded algorithm is unbiased and
\[
 \bigl(\mathbb E\|\widehat C-AB\|_F^2\bigr)^{1/2}
 \ <\ \frac{2.27}{\sqrt{s^2+2}}\,wS_0(\sqrt2)^k .
\]
It uses the same nominal \(s^2 48^k\) scalar products as D851 and \(O(s^2\log(2s)\,48^k)\) scalar linear operations. A simple sufficient condition is \(v\le w/\sqrt{113368(s^2+2)D_s}\), or approximately \(\log_2 s+\tfrac12\log_2 D_s+8.4\) extra **bits** in the linear stages. This is \(O(\log\log N)\) extra significand bits, not an unchanged-precision asymptotic guarantee, and the arithmetic count is not bit complexity or a timing result. For example, \(s=4,16,64\) require at most 13, 15, 17 extra bits by this conservative sufficient condition. No optimality claim for these constants or for the requisite precision. Compared to D851 this is an upper only: the exact-linear actual-SR lower does not automatically transfer to finite-precision encoders.

## 1. Two linear variance facts

A real linear addition/subtraction SLP with exact powers of two and maximum rounded path depth \(d\) has an absolute path matrix \(H\), summing absolute coefficients along separate primitive paths. For exact input \(x\) and output row \(j\), its exact result has expectation equal to its real linear map value and the variance is at most
\[
  ((1+v^2)^d-1)\,((H|x|)_j)^2 .
\]
Represent each rounded addition by one factor \(1+\theta\) multiplying the exact sum of its incoming (possibly rounded) operands, with \(\mathbb E[\theta\mid\text{history}]=0\), \(\mathbb E[\theta^2\mid\text{history}]\le v^2\), and \(\theta=0\) at exact zero. Every path uses chronologically ordered distinct round events; thus its coefficient multiplier has mean one and second moment at most \((1+v^2)^d\), by sequential conditioning. Then apply Minkowski for the RMS error of the sum of path terms. This remains true with fan-out/reuse and without assuming independent path errors. Summing rows gives a total energy bound using \(\|H\|_{2\to2}^2\); a single target row can use its squared row norm. The same holds for pointwise repeated stages on arrays, including their Frobenius norm normalized by \(1/s\).

A length-four normalized Walsh butterfly uses the exact halves of four second additions of the four first-stage pair sums/differences; implement with the common factor \(1/2\) after these additions. For an input vector its total variance is at most \((2v^2+v^4)\|x\|^2\), not an exponential-in-dimension path count: in each of the two layers an unnormalized pair sum/difference doubles total exact energy and adds variance at most \(v^2\) times that doubled energy. Both statements follow by conditional mean/variance and the pair sum-square identity; final multiplication by a half restores the energy scale. Hence the unbiased length-\(4^q\) Walsh transform has total squared error at most \(((1+v^2)^{2q}-1)\|x\|^2\), by composing its \(q\) stages on independent groups of four and using conditional expectation plus exact orthogonality. For the central expanded Walsh, \(q=h+1\); at the flattened trace leaf \(q=2h\). Final leaf summation is balanced of depth \(4h\).

## 2. Macro recurrences with exact reference encoders

Condition initially on the exact D851 orientation choices. Let \(A_i^0,B_i^0\) be the child inputs if the current macro's linear stages are exact, and \(\widetilde A_i,\widetilde B_i\) their rounded versions. The left encoder consists of its expanded Walsh when selected, plus signed permutations and the public L-map; the right likewise. Gauges use the same exact orientation on both inputs as D851, with independent arithmetic noise. For each child define
\[
 \ell_i=\|U_i\|_F^2,\quad r_i=\|V_i\|_F^2,\quad
 \lambda_i=\|H_{L,i}\|^2,\quad\rho_i=\|H_{R,i}\|^2,\quad c_i=\|W_i\|_F^2 .
\]
The two encoder errors are centered, with
\[
 \mathbb E\|\widetilde A_i-A_i^0\|_{\mathcal R}^2
  \le \epsilon\,\lambda_i\|A\|_{\mathcal R}^2 ,
\]
and the analogous right inequality. Indeed the exact linear map applied to the preceding Walsh error has squared gain at most \(\ell_i\le\lambda_i\), and its error is orthogonal to the new L-map innovation, which has its variance bounded conditionally on the rounded Walsh output. The two relative norm inflation factors multiply, and the total depth is at most \(2(h+1)+8\). The exact norm of \(A_i^0\) is bounded by \(\sqrt{\ell_i}\|A\|_{\mathcal R}\), using exact input orthogonality and the row Cauchy bound. This argument includes only the no-Walsh branch by setting that local variance to zero.

For two ring arrays, exact entrywise trace matrix multiplication obeys
\[
 \|\operatorname{tr}_s(XY)\|_F \le \|X\|_{\mathcal R}\|Y\|_{\mathcal R};
\]
expand each output entry as \(s^{-1}\sum_{l,p,q}X_{il,pq}Y_{lj,qp}\), use Cauchy, and sum over \(i,j\). No ring norm submultiplicativity is assumed. The change in the \(i\)-th exact child product from the current input perturbations is the sum of the three trace products
\[
  \operatorname{tr}_s(\Delta A_i B_i^0),\quad
  \operatorname{tr}_s(A_i^0\Delta B_i),\quad
  \operatorname{tr}_s(\Delta A_i\Delta B_i).
\]
They are centered and pairwise orthogonal in expectation by independence of the left/right encoder streams. Other slots can share rounding operations: no assertion of across-slot encoder independence is needed. Their total variance for this slot is at most \((\epsilon b_{1i}+\epsilon^2b_{2i})S_0^2\), where \(b_{1i}=\lambda_i r_i+\ell_i\rho_i,\ b_{2i}=\lambda_i\rho_i\). Also
\[
 \mathbb E\|\widetilde A_i\|_{\mathcal R}^2\|\widetilde B_i\|_{\mathcal R}^2
 \le \|A_i^0\|_{\mathcal R}^2\|B_i^0\|_{\mathcal R}^2
     +(\epsilon b_{1i}+\epsilon^2 b_{2i})\,S_0^2 .
\]
Here and below \(S_0\) at each node means the product of its given input norms. The right-hand side over all i is bounded by \(A_*=1056+7416\epsilon+10488\epsilon^2\) times \(S_0^2\); the constant term can use the coarse rowwise \(\sum\ell_i r_i\) when no output weights are needed.

Let \(M_j\) be a uniform coefficient for the entire recursively computed trace output, with squared error bounded by \(M_jS_0^2\) for arbitrary input ring arrays. Assume unbiasedness at level \(j-1\). Given all rounded child inputs, each child contributes centered error and their conditional cross covariances vanish. In the exact P-map, an individual child is copied/scaled with squared weight \(c_i\). Its sum after averaging current orientations has the exact-reference coefficient \(f_+=2+1/(2s+1)\) from D851, plus the input-perturbation correction \(\epsilon(3304+4216\epsilon)\), times \(M_{j-1}\). The error from the exact rounded-input child products, before child arithmetic, is handled separately, and is centered without assuming independent slots: the output P-map's squared norm cap \(11/2\) incurs at most \((11/2)\epsilon(7416+10488\epsilon)\) times \(S_0^2\) in source variance. Cross terms with child errors vanish by their conditional centering.

The final rounded P-map is centered conditioned on all of its supplied child outputs, so its independent-with-respect-to-previous-noise variance contribution is at most \(15\epsilon\) times the expected sum of squared child-output norms; by conditional unbiasedness and the trace product bound this is at most \(15\epsilon A_*(1+M_{j-1})S_0^2\). The output signs and permutation undo remain exact and preserve the norm. This proves unbiasedness at level \(j\) and, for \(\epsilon\le1/4096\), the recurrence
\[
    M_j\le (f_+ +19173\epsilon)M_{j-1}+56670\epsilon.
\]
Both finite constants are explicit: the pinned SLP depth maxima are \(6,7,8\), \(\sum \ell_i r_i=1056\), \((\sum b_{1i},\sum b_{2i})=(7416,10488)\), \((\sum c_i b_{1i},\sum c_i b_{2i})=(3304,4216)\), and squared Gram caps are \(11/2\) and \(15\) by exact row sums of the signed and absolute-path P Gram. The script certifies the two final cap inequalities at \(\epsilon=1/4096\) using monotonicity of the polynomial upper coefficients. Independent centering of the output contribution is **conditional on the history**, not a claim that the final output error and its input data are probabilistically independent.

## 3. Leaf and final constants

A scalar leaf, with flattened \(x,y\), applies the exact same orientation from the D851 leaf design but computes both Walsh transforms at precision \(v\). Conditioned on orientation, left and right errors are independent and unbiased; the leaf dot-product perturbation has squared expectation at most \((2\epsilon+\epsilon^2)\|x\|^2\|y\|^2/s^2\) by the same three-term argument. Newly rounded products (variance parameter \(w\)) incur conditional variance \(w^2\sum\widetilde x_i^2\widetilde y_i^2/s^2\). Averaging the orientations, D851 gives \(3/(s^2+2)\) for the exact part, and the correction is at most \(2\epsilon+\epsilon^2\): take the dot product of the two independent coordinate second moments, each having an exact energy plus a nonnegative variance vector with total bounded by \(\epsilon\) times that vector's original energy.

Finally sum the rounded products \(\widehat z_i\) with the balanced \(v\)-precision sum and exact final \(1/s\). Its independent-in-conditional-mean variance is at most \(\epsilon(\sum|\widehat z_i|)^2/s^2\). Given the rounded Walsh vectors, Minkowski and the bound \(\mathbb E\widehat z_i^2\le(1+w^2)(\widetilde x_i\widetilde y_i)^2\) give the expected bound \((1+w^2)\epsilon(\sum|\widetilde x_i\widetilde y_i|)^2/s^2\). Apply Cauchy and average the encoder norms. This part is at most \(8\epsilon\) times the squared input norm product for \(w\le1, \epsilon\le1\). The three source types (encoder, products, sum) have orthogonal conditional innovations. Therefore the unbiased leaf meets
\[
  M_0\le \frac{3w^2}{s^2+2}+14\epsilon .
\]

With \(g=f_++19173\epsilon\ge2\), the macro recurrence implies
\(M_k\le g^k(\frac{3w^2}{s^2+2}+56684\epsilon)\).
Our precision condition gives a prefactor at most \(4w^2/(s^2+2)\) for squared error. Moreover
\[
  g/2\le1+\frac1{4s}+\frac{w^2}{2(s^2+2)},\qquad
  (g/2)^k \le \exp\bigl(1/4+1/1024\bigr)
\]
using \(k\le s,\ w\le1/16\). Then \(2\exp((1/4+1/1024)/2)<2.27\). The simple sufficient \(v\) condition uses \((1+x)^d-1\le 2dx\) for \(dx\le1\), here with \(d=D_s\). All operation counts are the unchanged D851 trace-lift arithmetic counts; there is no assumption that each higher-precision addition has unit wall-clock or bit cost.

Reproduction: verify_D852_full_mixed_precision_trace_lift.py and verify-D852-full-mixed-precision-trace-lift.json. The script re-parses the three pinned published exact SLPs inertly, checks the rational charges, and verifies the normalized radix-four butterfly's variance identity on every 256 rounding sign choices of a fixed rational test vector. This is not a hardware test. Attribution matches D851: [Dumas–Pernet–Sedoglavic DPS48](https://arxiv.org/abs/2603.18699v3) and [Malik–Becker RandABC](https://arxiv.org/abs/1905.07439); the finite mixed-precision trace-lift calculation above is the specific extension.

