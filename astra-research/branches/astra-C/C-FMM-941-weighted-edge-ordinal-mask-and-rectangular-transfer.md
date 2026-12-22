# C941 — Arbitrary per-edge bilinear weights and rectangular aspect ratios

Two scope extensions of the signed ordinal masking theorem C940. Both count only ordered products of an A-derived data form with a B-derived data form. Neither counts fixed scalar pre/postprocessing toward this measure, nor claims a graph-independent low-cost total arithmetic schedule.

## 1. Independently weighted edges: use a raw rather than relative-label bank

For each requested edge \(e=(i,j)\), prescribe **before receiving any data** a \(w\times w\) coefficient matrix \(M_e\) with entries in the center of the data ring. The target is
\[
             \sum_{\ell,r} (A_{i,\ell}m_{e,\ell r})B_{j,r}.
\]
Matrices at different edges may be unrelated and need not be invertible. At every lifted matching position substitute \(B'_e=M_e B_j\) in the C892 tape, leaving the A position alone. Inside that particular physical matching the new B positions are valid linear forms and the same exact tape identity computes its altered diagonal. No extra paired data product is needed to form these B positions; scalar additions and scalings can increase.

A crossing correction involving A position i and the B-position attached to requested edge e' is \(A_{i,\ell}B'_{e',r}=\sum_s m_{e',rs} A_{i,\ell}B_{j,s}\). Each **raw** ordered monomial in this sum has a key already paid by the matching bank: projected macro crossing cell, ordered lanes, and the two physical tags. The transformed B lane can be requested by as many masks/types as desired without multiplying that saturation cost. Omitted outputs remain arbitrary; a nonzero prescribed bilinear form at each distinct pair makes the output flattening lower E as before. If all \(M_e\) merely permute lanes (or are signed permutations), coefficient identities remain signed-ternary: for each physical pair it is a bijection of the two lane indices on that fixed crossing, so no collision is created by the substitution, and the original signed factors/reconstruction keep their possible coefficient set. For more general signed matrices a linear decoder may no longer be signed ternary; the gate **count** and arbitrary central-coefficient scope remain.

This extends C940's all-ring rate-4 condition and expurgated signed-tape rate to arbitrarily weighted edges; in particular each \(\epsilon<2/5\) allows some strictly positive polynomial width in this setting. The same extension is possible for fixed positive characteristic using C903 private helpers plus the **full lane monomial bank**. Its private width is \(w\le k^{1-o(1)}\) at fixed rate and its bank costs \(w^2\Psi\), so the ordinary moment coefficient is **3** instead of 4:
\[
                      3\beta+(1+c_0/2)\epsilon<c_0.
\]
Fixed odd prime-power data use the constant-ratio p-power sublist/dummy construction of C903 §4; composite characteristic follows by combining whole circuits by CRT over the same weighted variables, with coefficients chosen in the prime subring or mapped componentwise by central CRT idempotents. Every expurgated rate in C940 using \(k^{1-o(1)}\) private width and then the raw \(w^2\) bank also transfers. The faster 2 or \(c_+\) C938/C940 coefficient uses a relative-row-form bank, and does **not** generally survive unrelated per-edge weights. If the **right-side weight matrix** is drawn from a palette of R matrices (not necessarily exact permutations), retain that faster bank by adding the weight's palette index to the right bank key and paying at most an extra factor R in the bank. Choose whichever bank is cheaper in the regime of interest.

The same count applies to two per-edge transforms on both sides (use the raw lane monomial bank and expand both sides with central scalars), but can again lose ternary decoding if the transformations are not signed permutations. The forms and all weights must be fixed; this is not a trilinear algorithm when weights are part of the variable data. When weights live in the center but are not given by integer constants, no uniform effective bit setup is implicit.

## 2. Rectangular mask with controlled aspect ratio

Let outer sizes be \(N\) and \(\Theta(N^\sigma)\), \(0<\sigma\le1\), let \(E\ge N^{1+\sigma-\epsilon}\), and \(w\le N^\beta\). Fix
\(u=\min(\sigma,(1+\sigma-\epsilon)/2)\). The ordinal transfer with a square macro code grid is valid in the ordinary generator regimes
\[
                         c\beta+\epsilon <u\,c_0
\]
where \(c=4,2,c_+\) have the meaning of C940 (or \(c=4,3\) for the corresponding weighted raw-bank variants above). One may take \(\epsilon=0\) as a dense special case; this does not improve the prior dense rectangular bounds. The rate conditions imply \(\epsilon<\sigma\) whenever \(\beta\ge0\), so heavy degrees can be split with polynomially large caps on both shores.

Proof: on the two shores use caps \(d_L=\lfloor E/(N^{1+\lambda})\rfloor\), \(d_R=\lfloor E/(\Theta(N^\sigma)N^\lambda)\rfloor\) (using the exact input side size in the denominator). Clone to approximately \(E/d_L\) and \(E/d_R\), pad each into a common number \(n=N^\kappa\) of blocks, \(0<\kappa<u\), allowing different tag counts \(D_L,D_R\). Then \(T_L=(E/d_L)(1+O(N^{-\lambda})+O(n/(E/d_L)))\) and analogously for \(T_R\); the last term is polynomially small since \(\kappa<\sigma\). Deterministic left degree cap bounds each left block sum by \(D_L d_L\). A random left partition gives right-clone local weights \(M=O(d_R/n+\log N)\) by the same union bound. Right weighted-cell averages concentrate because \(E/(n^2M)\) is bounded below up to constants by
\[
                   \min(E/(n d_R),E/(n^2\log N)),
\]
whose first term is at least \(\Omega(N^{\sigma+\lambda-\kappa})\) and second grows by \(1+\sigma-\epsilon-2\kappa>0\). Thus the number of ordinal slots \(J\) per cell is asymptotic to \(E/n^2\). The raw or relative bank saturation now multiplies by \(D_LD_R\), not \(D^2\); the excess multiplier \(D_LD_R/J\le T_LT_R/E=O(N^{\epsilon+2\lambda})\) is unchanged in exponent. Every remaining private and bank exponent is as in C940 with maximum tile scale \(u\); choose strict \(\kappa,\gamma,\lambda\) to absorb all padding and floors. Expurgated variants C939/C940 replace \(1-\epsilon/2\) by this same \(u\) and otherwise have the identical test. Notice that data independence across each proper physical row/column and order of each product is preserved despite artificial clone aliases.

No new lower bound on genuine tensor rank or general selected-output computation is claimed.

