# Universal constant-leading rank-to-work compiler
28 December 2026. **Exact formal arithmetic over every field, using the named recent strict-rectangular upper-bound theorem.**

Let a bilinear tensor have local dimensions at most D and an explicit rank-r decomposition. For every fixed gamma>0, suppose D>=2 and r>=D^(1+gamma). There is a constant K_gamma such that every integer k>=K_gamma admits an algorithm for the grouped kth tensor power using **O_gamma(r^k) total field operations**, including all additions and scalar multiplications. The constant depends only on gamma, not on the field, dimension, rank, coefficients, or k. Exactly r^k scheduled bilinear products suffice for the explicit supplied decomposition. The same holds for any batch of B independent evaluations once B>=D^(1+1/gamma+eps) for a fixed eps>0, with O_(gamma,eps)(rB) total arithmetic.

In particular, for arbitrary exact square n-by-n rank-r matrix multiplication formulas with r>=n^(9/4), **every k>=10** admits a formal algorithm for n^k-by-n^k multiplication using O(r^k) arithmetic with an absolute constant uniform over fields, n, k and the particular decomposition. Under the November 24, 2026 square exponent theorem, the rank hypothesis is automatic. This removes the dimension-dependent factor in the general rank-to-work conversion. It is not a new rank upper bound, a new value of omega, an improvement to the exact critical-width logarithmic overhead, or a hardware performance claim.

The proof is nonuniform in the supplied base decomposition just as the rank-based comparator is. It does not charge discovering a rank identity; it charges evaluating every linear encoder/decoder and the bilinear core. The rectangular subroutine is a recent explicit uniform circuit theorem. The base algorithm may be an arbitrary rank decomposition with scalar coefficients in F; no sparsity, group structure, or special recursion of its maps is assumed.

## 0. Primary prior gate
* [Alman–Yu, Improving the Leading Constant of Matrix Multiplication, SODA 2025, arXiv:2410.20538v1](https://arxiv.org/html/2410.20538v1), Theorems 6.2 and 6.3 and Lemma 6.1. Their universal upper bound for a rank-t square side-n seed is n^{O(1/(log n)^{1/3-eps})} t^k, for k>=Omega((log n)^eps). They explicitly reduce the problem to fast rectangular batches in the encoder/decoder maps. This is the direct equal-scope general comparator; their other results exploit additional structure or the hypothetical omega=2. We use the same Kronecker-linear-transform principle and do not claim to invent it.
* [Uznański, Thin Matrix Multiplication in O(N^2) Time, December 16, 2026](https://github.com/izulin/thinmatmul), exact [LaTeX source](https://raw.githubusercontent.com/izulin/thinmatmul/main/main.tex), appendix “Work and product counts below the threshold,” theorem “Work below the threshold” (label th:scalar; source lines 1619–1648 in the checked main), plus “Universal circuit” (th:integral). For fixed a,b>0 and beta<ab/(a+b), the product with large sides N^a,N^b and thin side N^beta takes O_(a,b,beta)(N^{a+b}) field operations, uniformly over fields. The theorem explicitly normalizes unequal sides and uses a fixed positive gap; by permuting the legs it applies with the thin dimension in the middle or the large pair as the input dimensions. This is the essential new primary dependency. No appeal to mere equality of rectangular exponents (which alone would leave subpolynomial work overhead).
* [The matrix multiplication exponent is nine fourths, November 24, 2026](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), Corollary 1.2 as stated in the paper: square rank>=n^(9/4). Only the assertion that *every* square rank formula automatically meets the numerical hypothesis depends on this lower-bound preprint.
* Direct current searches across arXiv, GitHub and December 2026 preprints for leading-constant matrix multiplication, arbitrary-rank Kronecker-map compilation, and the Uznański strict asymmetric implication found the above ingredients (including Uznański's citation of Alman–Yu), not the uniform constant-factor general compiler at a fixed tensor power. Lee's Dec 4 quadratic-rank result at beta<0.172 is superseded by Uznański and is not used. We credit all inherited ingredients and claim only the exact general compiler implication proved below.

## 1. Constant-cost batch application of a dense fixed matrix
For integers D>=2 and rank r>=D^p, fix p>1 and a rational q>p/(p-1). Set R0=ceil(D^p), B0=ceil(D^q). For any arbitrary *fixed* F-matrix E with r rows and d<=D columns and any L>=1 variable right-hand sides, apply E to the L columns in O_(p,q)(r(L+B0)) scalar field operations.

Indeed split the r rows into at most ceil(r/R0)<=2r/R0 blocks and the L columns into at most ceil(L/B0)<=L/B0+1 blocks. Pad each call to R0-by-D times D-by-B0. Its shape has strict inequality 1<pq/(p+q), exactly because q>p/(p-1). By the December strict asymmetric upper theorem, with fixed p,q, each call costs O_(p,q)(R0 B0) in total over F. Integer rounding is by constant factors (or pad the base D by a fixed constant). Cropping and input/output formation cost at most the same area. Thus the bound claimed, uniformly over dimensions. In particular it is O_(p,q)(rL) once L>=B0.

The transpose map E^T also has the same cost on L right-hand sides, now from r inputs to d outputs per column. For each row tile of E, transpose that fixed linear circuit and sum the partial answers, paying at most O(R0 B0) per tile. The transposition principle for finite scalar linear circuits is elementary: reverse its weighted DAG and sum adjoints along incoming reverse edges, so work is at most a constant times forward binary work plus the input/output lengths. Equivalently permute the trilinear legs of the named rectangular upper bound; the largest pair (r_tile,L_tile) is now the leading input size rather than output size. The r tiles sum exactly the intended E^T products. In either direction, setting one input matrix equal to fixed coefficients only specializes a valid arithmetic circuit. Its operations are still charged, including every scalar scaling.

For arbitrary r>=D^(1+gamma), take p=1+gamma. Any eps>0 permits q between (1+gamma)/gamma and (1+gamma)/gamma+eps, proving the independent-batch assertion for sufficiently large D, with finite cases absorbed into the same constant. Apply all three encoder/decoder maps on B independent tensors around the componentwise rB products. This gives amortized O(r) work per evaluation at a polynomial batch size, for arbitrary fixed coefficient matrices.

## 2. Arbitrary tensor powers: universal constant factor
Let tensor T have three local dimensions d_i<=D and explicit rank-r decomposition with encoder matrices E_i in F^(r by d_i); the third map is transposed at decoding. The kth grouped tensor power has the literal rank-r^k formula with E_i^(tensor k) as encoder and (E_3^T)^(tensor k) as decoder. In the first two transforms, apply one digit at a time; before operation j (1<=j<=k), fixing the other coordinates gives
    L_j = r^(j-1) d_i^(k-j)
actual RHS columns, with each column having length d_i. The encoder's input/output banks have exactly the corresponding product dimensions, without adding rank products or rescaling the actual tensor decomposition. The decoder uses the reverse sequence of these same L_j sizes with the transposed maps. A coordinate reshape or reindexing at a step costs no more than its affected scalar bank sizes, which are bounded by O(r L_j).

Choose p=1+gamma and a fixed q>p/(p-1); choose fixed integer K with p(K-1)>q. For each of these three transforms, Section 1 gives
    total <= C_(p,q) r sum_{j=1}^k (L_j+B0).
The nonpadding sum is at most
    r^k sum_{h=0}^{k-1} (D/r)^h <= r^k/(1-2^(-gamma)).
For the padding sum divided by r^k, using B0<=2D^q gives
    kr B0/r^k <= 2 k D^(q-p(k-1)).
For k>=K, the last exponent is negative and decreases linearly in k, so this expression is bounded by an absolute function of p,q,K for all D>=2 and all k>=K. This proves O_gamma(r^k) scalar operations after choosing q,K from gamma alone. The bound also includes the r^k componentwise bilinear products; there is no hidden factor of k or n or map-generation cost in the nonuniform arithmetic model. The same proof works for three maps with different local dimensions and for real, complex or finite fields; no use of comparison, floor, or division by an input.

Output size and raw input are automatically <=r^k since each local mode <=D<r. The multiplication coordinates are obtained by the canonical tensor product of the supplied decomposition, not by approximating or searching for new coefficients.

## 3. Numerical square threshold k>=10
Use the original matrix side n as base rather than D. The fixed encoder dimensions are r by n^2; let R0=ceil(n^(9/4)), B0=n^19. The rectangular arithmetic surrogate is
    (n^(9/4), n^2, n^19)
with 2 < (9/4)*19/(9/4+19)=171/85, a strictly positive constant gap 1/85. The rank assumption r>=n^(9/4) allows row tiling and the same exact batch proof. In particular its absolute field-uniform constant can be very large, but is independent of n,r,k and the formula.

For k>=10,
    r sum_j L_j <= r^k/(1-2^(-1/4)),
    kr B0/r^k <= k n^(19-(9/4)(k-1)).
The latter is at most 10*2^(-5/4)<5: for increasing k its ratio is at most ((k+1)/k)2^(-9/4)<1; at fixed k the negative exponent makes n=2 worst. Thus both sums are bounded by an absolute multiple of r^k at every n>=2. The exact product count of the compiled square algorithm is r^k before the internal specialized scalar linear-map evaluations (those evaluations have no nonscalar multiplication after specialization to their fixed coefficient maps; charge their total work). Consequently for every square side n^k with k>=10 we obtain the claimed constant-leading arithmetic conversion. Compared to Alman–Yu Thm 6.3, the former universal subpolynomial factor becomes constant and the required minimum tensor power no longer grows with the base dimension.

No universal O(r^k) bound at k<=9 follows here. At k=9 and r=n^(9/4), the biggest final RHS count r^8 matches the exact flat-boundary threshold; the strict-gap subroutine does not allow simply inserting beta equal to the threshold. No claim is made for arbitrary non-power M without a padding/tiling charge, nor for the cost of the supplied seed itself.

### Consequence for uniform exact-rank bounds

Under the named square-rank lower bound, a uniform exact-rank upper bound R(n)<=C n^omega f(n) transfers to total arithmetic O(C^10 M^omega f(ceil(M^(1/10)))^10) for arbitrary square side M: choose n=ceil(M^(1/10)), tensor the supplied rank identity ten times, pad and crop. The ratio n^10/M tends to one and is bounded by an absolute constant for M>=2. Thus exact constant, polylogarithmic or stretched-logarithmic rank overheads remain of the same respective class in total arithmetic. This does not claim that such improved rank bounds are known, or improve the current critical-width or square overhead by itself.

## 4. Heterogeneous factors (same constant-leading principle)
Let T_i, i=1,...,k, have three local dimensions at most D_i>=2, rank-r_i supplied decompositions with r_i>=D_i^p for a fixed p>1, and R=product_i r_i. Keep the same fixed q>p/(p-1) and set B_i=ceil(D_i^q). Suppose there is fixed eps0 in (0,1) such that D_i^q <= (R/r_i)^(1-eps0) for every i. Then the grouped tensor product of all these possibly different factors costs O_(p,q,eps0)(R) total arithmetic, with precisely R componentwise bilinear products.

Indeed a forward transform at factor i has L_i=product_{j<i}r_j * product_{j>i} d_j actual columns on that local mode. Thus r_i L_i/R <= product_{j>i}(D_j/r_j) <= 2^(-(p-1)(k-i)); its sum is bounded geometrically. Transpose the full sequence for decoding. The extra padding term satisfies r_i B_i/R <= 2 (R/r_i)^(-eps0) <= 2*2^(-eps0(k-1)) since every other r_j>=2. Summing k such terms is bounded uniformly in k. Every fixed transform uses the same strict shape exponents p,q at its own base D_i, so there is no varying-shape constant hidden here. This covers the natural heterogeneous base identity case, provided no one factor exhausts the rank-times-batch budget.

## 5. Exact controls and adversarial scope
The deterministic standard-library verifier checks:
1. literal rank-seven Strassen maps and their complete tensor powers at small n and k against ordinary exact matrix products over integers and several finite fields;
2. arbitrary heterogeneous rectangular linear maps, direct Kronecker evaluation versus sequential tensor-slot contractions, in both encoder and transpose directions;
3. exact row/column batching with incomplete tiles (small artificial B0 and R0 for coefficient identities, not performance simulations);
4. integer fourth-power comparison r^4>=n^9, exact harmonic rational guard, and exact padding/geometric work ledger for many n,r,k>=10, including rounded ranks and oversized r;
5. the heterogeneous geometric and padded ledger with genuinely unequal ranks and leg sizes, exact integer exponent tests.

Run python3 -B verify.py and compare its deterministic output with verified.json. Numerical fixtures only check the algebraic identities and exact bookkeeping; they do not benchmark the asymptotic rectangular primitive or independently establish its theorem. Its current primary source and exact statement are explicit above. No GPU or fixed-precision performance claim. The stopping threshold uses a constant positive gap, not an asymptotic n^o(1) statement disguised as O(1). The ordinary matrix multiplication exponent and the critical-width logarithmic problem are unchanged.

Independent hostile review and byte-identical exact replays passed (94,291 controls).
