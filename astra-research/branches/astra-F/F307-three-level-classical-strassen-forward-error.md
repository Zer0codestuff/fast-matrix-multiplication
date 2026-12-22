# F307 — One exact three-level Strassen macro: absolute-kernel forward-error bases 3.120614 and 4.588

**Result.** With **one single** explicit three-level macro of the ordinary classical ±1 Strassen formula, repeated at every triple of depths, the F303/F304 forward-error arguments give
\[
 \|\widehat C-AB\|_{\max}
 \le 1.402\,\gamma_{5L+1}\,(3.120614)^L\|A\|_F\|B\|_F,\qquad
 \|\widehat C-AB\|_F
 \le 1.243\,\gamma_{5L+1}\,(4.588)^L\|A\|_F\|B\|_F.
\]
Here \(n=2^L\), \(\gamma_j=ju/(1-ju)\), usual relative rounding is assumed with no overflow/underflow and \((5L+1)u<1\). There are \(7^L\) products and \(O(7^L)\) additions, unchanged signs and primitive linear evaluation. The maximum-entry number is the output norm with **Frobenius inputs**. These bounds improve the F303/F305 **absolute-kernel** witnesses in both output norms. No optimality across macros, attained worst-case error, unrestricted stability, or hardware timing claim is made. D815/D817's sign-retaining operation-specific error proofs concern different, still tighter upper metrics for their tapes and are not superseded by this absolute-kernel result.

## 1. Physical macro and signed Brent certificate

Number physical row/column pair flips on the standard Strassen formula by \(g=2p+q\) as in F303. Start with one ordinary unrotated Strassen outer level. For each of its seven products use the F303 two-level macro with children \((0,3,2,3,2,1,1)\), but translate every orientation of that inner macro's two index digits by two independently chosen flips. Encode the pair by \(4g_1+g_2\). The seven encodings, in the standard term ordering, are
\[
 (0,7,11,11,7,12,12).
\]
Each inner translation is a row/column permutation of the exact 4-by-4 product computed in that macro. Composition therefore gives an exact signed noncommutative block formula with 343 products for 8-by-8 blocks, and with constant controller state when periodically repeated. The replay verifies all \(64^3=262144\) signed Brent coefficients by summing sparse exact leaf terms: precisely 512 target monomials of coefficient 1 and every other coefficient zero. Its absolute kernel has 15488 nonzero coefficients.

For \(L\bmod3=1\) use the ordinary unrotated tail; for \(L\bmod3=2\) use the exact F303 two-level tail. Both tails use the same local \(\pm1\) computational graph and add no further precision model assumptions.

## 2. Maximum-entry certificate

For each of the 64 output coordinates construct exactly the 64-by-64 nonnegative coefficient slice
\(E_x[i,j]=\sum_t|W_t[x]U_t[i]V_t[j]|\).
The norm \(\|E_x\|_{2\to2}\) equals the largest eigenvalue of its nonnegative symmetric dilation \(\begin{psmallmatrix}0&E_x\\E_x^\top&0\end{psmallmatrix}\). Generate a strictly positive integer comparison vector by repeated multiplications by the dilation plus \(I\), and check scaled row sums with exact rational arithmetic. All 64 top norms are \(<(3.120614)^3\). The largest certified intermediate rational is approximately \(29.34046584626\); the bound, not that displayed decimal, is from integer comparisons. Operator multiplicativity for the Kronecker product of macro slices and the F303 rounding path count give the result, with the odd-tail worst ratio at most
\(\max(4.373/3.120614,\ (3.338301/3.120614)^2)<1.402\).

## 3. Two parities and a tolerant inequality for Frobenius output

The full absolute kernel is exactly invariant under simultaneous XOR9 and simultaneous XOR36 on the three indices. These are commuting physical permutations of the tensorised coordinate indices. Apply D814/F305's orthonormal even/odd decomposition first for XOR9. The three non-main sectors have exact flattening norm \(<40\) after normalization by \(1/\sqrt2\); their 32-by-32 Gram matrices have rational positive-definite certificates against \(2\cdot40^2 I\) in the integer representation. The main sector has an exact separable test value \(>95\), so these side sectors are \(<\tfrac12\) its norm. F305's parity comparison proves equality of the full norm and the main 32-cube norm.

On the 32 orbit representatives of the first generator, the second generator is representative index XOR20 (sending the orbit of \(i\) to the orbit of \(i\mathbin{\mathrm{xor}}36\)). Reduce the 32-cube under it. The four surviving blocks are now integer 16-cubes divided by 2, the product of two \(1/\sqrt2\) normalizations. In each block use the appropriate absolute partial-transpose Gram (F304): the partial transpose represents the same quadratic form on tensor-product inputs even for signed block coefficients; its **entrywise absolute** matrix gives an upper on the Rayleigh value of any real vector. Exact integer Collatz certificates give \(K=96.504\) for the all-even block and \(J=49.317\) for all three other blocks. We do **not** assert the second parity reduction is exact, since these secondary bounds exceed \(K/2\).

Let \(\alpha=J/K>1/2\). For any three unit vectors their split-sector norms give the same comparison ratios \(x,y,z\ge0\) as F305. Put \(S=xy+xz+yz\). By \(\sum x^2\ge S\) and \(\sum(xy)^2\ge S^2/3\), the square of the norm ratio is at most
\[
 \frac{(1+\alpha S)^2}{1+S+S^2/3}
 \ \le\ 1+12(\alpha-1/2)^2 .
\]
The last step is ordinary Cauchy–Schwarz in the positive definite \(2\times2\) form \(\begin{psmallmatrix}1&1/2\\1/2&1/3\end{psmallmatrix}\); its inverse yields \(4-12\alpha+12\alpha^2\). Ratios with vanishing denominator coordinates follow by continuity. Thus the original macro norm squared is at most
\[
 K^2+12(J-K/2)^2=2331658179/250000<(4.588)^6.
\]
This tolerates the secondary blocks being slightly over half the main bound **with a quadratic penalty**, instead of making a fictitious second equality assertion. The exact separable lower witness on the doubly even sector also exhibits macro norm \(>4.576749^3\), so this upper is close on the kernel measure, not necessarily attainable as a numerical error. Multiplicativity of the **original nonnegative kernel's** injective norm (F304) under repeated macros yields the stated Frobenius bound. For the tails use \(5.700734\) from F304 or \(4.894320750^2\) from F305; both ratios are \(<1.243\).

## Reproduction and scope

`f307-replay/check_three_level_operator.py` reconstructs all physical permutations, signed coefficients, and exact maximum-entry Collatz comparisons; `check_three_level_two_parities.py` separately verifies the two parity actions, three first-sector Bareiss certificates, four second-sector Collatz certificates, and fixed rational separable lower witness. The C++ scout only motivates the fixed translations; no exhaustive optimality claim is derived from it. D814 supplied the initial parity comparison mechanism; F303–F305 establish the underlying rounding model and macro techniques. No publication.
