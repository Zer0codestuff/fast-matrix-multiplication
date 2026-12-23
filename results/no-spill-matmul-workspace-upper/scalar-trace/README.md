# Optimal arithmetic for a matrix-product trace needs less writable space than the full product

There are exact scalar schedules for \(\operatorname{tr}(ABC)\) on three immutable \(N\times N\) input matrices that use \(N^{9/4+o(1)}\) arithmetic and at most \(N^{16/9+o(1)}\) live writable words. The single final answer is written once. The construction works over every field. It also works over associative rings with the same upper exponents, using integer split matrix-multiplication seeds and ordered products. No symmetry of the three inputs is assumed. The claim is an arithmetic and workspace bound, not a practical performance measurement.

For the full matrix product under the same immutable-input, write-only-output convention, optimal arithmetic requires \(N^{2-o(1)}\) writable words by the [peak-workspace theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/4b15cc84fa9f5ceb82068eef683f6f09e25ea76e/results/matmul-writable-workspace). The difference rules out a general Baur–Strassen-type differentiation compiler that preserves both work and writable space to within subpolynomial factors in this model. It does not contradict the usual arithmetic-size theorem: classical reverse differentiation is allowed to hold the primal and adjoint tapes.

## 1. Cut recursion before allocating any oversized operand

Fix a square side \(d\) and a split formula for its multiplication with \(r\) products. Pair the output with an independent third matrix. The result is a trilinear scalar identity
\[
  \operatorname{tr}(ABC)=\sum_{j=1}^r U_j(A)V_j(B)W_j(C)
\]
on \(d\times d\) matrices. \(W_j\) is the original output-coefficient bank paired with the transpose index on \(C\). Linear combinations and products are in the indicated order, even when the ring is noncommutative. The tensor power on size \(N=d^t\) is literal reindexing of digit axes. Its scalar contraction is the same ordinary trace.

Choose \(0\le e\le t\). Take the first \(e\) tensor coordinates of the formula as one outer unit, with \(r^e\) rank labels. For each rank label in turn, construct only its three inner matrices of side \(d^{t-e}\). Each of their scalar entries is a linear combination of at most \(d^{2e}\) of the corresponding immutable input entries. Read them directly from the original matrix, and compute each outer coefficient as a product of the \(e\) fixed seed coefficients. The cost of this direct construction is at most \(O((1+e)N^2)\) operations per rank label. For an integer seed, apply the seed integer scalars one digit at a time by fixed addition chains; there is no need to store an array of coefficients or use commutativity of the input ring.

Evaluate the scalar trace on those three inner operands by the ordinary depth-first exact recursion using the same fixed seed. At every level keep only one child triple and an accumulating scalar. Each level shrinks the three live arrays by a common fixed ratio, so the residual call uses \(O(d^{2(t-e)})\) live scalars. Its work is \(O((1+t)r^{t-e})\), because the largest physical mode of the base formula is \(d^2\le r\). Add the resulting scalar to the parent sum and discard all three inner operands before constructing the next rank label. No \(N\times N\) output accumulator, array of rank products or transformed whole input is ever allocated. Padding input digits with implicit zeros handles arbitrary sizes.

The resulting bounds are
\[
 W=O\big((1+t)(r^t+r^e d^{2t})\big),\qquad S=O(d^{2(t-e)}).
\]
With \(w=\log_d r\), take \(e=\lfloor t(1-2/w)\rfloor\). Then \(r^e d^{2t}\le r^t\) and \(S=O(N^{4/w})\). Apply fixed seeds with \(w\) arbitrarily close to \(9/4\). The [exact all-field square exponent](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026) and [Uznański's all-ring integer split upper](https://github.com/izulin/thinmatmul/blob/f0ff8b1c08585df3914ebe0dfd036a4f5131fe49/main.tex) supply those seeds. Exponents are in the usual slack or diagonal-limit sense; coefficients of a fixed seed are constants, and on-demand macro coefficients cost the charged digit operations above. No asymptotic speed assertion follows for finite seeds used by hardware libraries.

The same proof applies to a rectangular cyclic contraction with logarithmic wire sizes \(a,b,c\). Let \(G=\max(a+b,b+c,c+a)\), and let \(w=\omega(a,b,c)\). The direct macro synthesis costs the largest full input size \(N^{G+o(1)}\) per label and the remaining physical banks are smaller by the same fraction in log size. Thus work exponent \(w\) is achievable at writable-space exponent at most \(G^2/w\). This is an upper, not a characterization of the minimum space for scalar contractions.

For square inputs, one can partition all three physical indices into blocks of side \(N^{9\mu/16}\) and apply the scalar construction to each ordered block triple. For \(0\le\mu\le16/9\) this gives \(N^{3-27\mu/64+o(1)}\) work at \(N^{\mu+o(1)}\) space; for larger \(\mu\) the \(9/4\) work exponent remains available. Combined with the exact full-product lower, there is a strict arithmetic-exponent gap at every identical workspace exponent \(5/4<\mu<2\).

## 2. A space-preserving write-only gradient conversion is impossible

For a field,
\[
  \frac{\partial}{\partial C_{ji}}\operatorname{tr}(ABC)=(AB)_{ij}.
\]
Ordinary Baur–Strassen gives the optimal arithmetic exponent for the scalar problem as well, because differentiating an arbitrary exact rational scalar circuit into an ordinary arithmetic circuit increases its size by at most a constant factor; that statement places no bound on writable workspace.

Suppose a compiler for all scalar schedules were to compute the entire gradient as write-only final values while preserving work and total live writable space to within subpolynomial factors. Apply it to the trace schedule and retain only the \(C\)-gradient. The unused \(C\) inputs can be generic read-only constants; if a finite base field has no admissible specialization, pass to its purely transcendental extension, over which the formal lower bound still holds. The gradient computes ordinary exact \(AB\). At workspace exponent \(16/9\) the full-product lower requires work exponent
\[
  3-\tfrac12\cdot\tfrac{16}{9}+\tfrac1{16}(\tfrac{16}{9})^2=\tfrac{187}{81}
     =\tfrac94+\tfrac{19}{324},
\]
contradicting simultaneous preservation. Conversely, keeping work optimal requires workspace of exponent at least 2, compared with at most \(16/9\) for the scalar input program. The obstruction is invariant under output order, arbitrary recomputation, and rational division in the compiled tape. It does not forbid gradient schedules that overwrite inputs, keep partial output sums in a writable output array, or spill additional scalars.

## Prior and replay

[Baur–Strassen](https://doi.org/10.1016/0304-3975(83)90110-X) and standard algebraic reductions supply the ordinary size equivalence. [Doney–Musco](https://arxiv.org/abs/2509.19528) use \(\operatorname{tr}(ABC)\) as the scalar bridge for query/time reductions in a different model. [Morrison Orozco–Sheffield–Williams, §4.3](https://arxiv.org/html/2610.24377v1) obtain small clean space by allowing \(N^{\omega+o(1)}\) writable dirty bits; that is not a bound on total live scalar workspace with immutable inputs. [Dumas–Grenet](https://doi.org/10.1016/j.jsc.2025.102523) allow reversible overwrite and output accumulation. The new comparison is about total live writable scalars, using direct synthesis of a growing outer set of rank labels without storing the large transformed banks. Current arXiv/GitHub/2025–26 comparison found no same-scope work-optimal scalar schedule or write-only differentiation separation.

Run `bash replay.sh` from the package root. It checks all ordered three-bank coefficients for multiple macro decompositions of Strassen's seed, noncommutative \(2\times2\) block-valued inputs, and the two exponent ledgers. Strassen is a small reproducibility fixture, not the seed claimed to have exponent \(9/4\).
