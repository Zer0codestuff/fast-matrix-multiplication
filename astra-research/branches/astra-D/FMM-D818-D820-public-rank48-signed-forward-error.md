# D818–D820 — Signed forward error for the published 48-product DPS program

Consider the real, dyadic 4×4 rank-48 formula of [Dumas–Pernet–Sedoglavic, arXiv:2603.18699v3](https://arxiv.org/pdf/2603.18699v3#page=4), and specifically their efficient straight-line program at the pinned [coefficient and code archive](https://github.com/jgdumas/Fast-Matrix-Multiplication/tree/8d3f4339cd01c78fb1e939777453395b7c935281/FMM-plinopt-codegen/data). At N=4^k, execute that same program recursively with 48 children. The relative-rounding model assumes normal-range binary arithmetic, exact signs and exact powers-of-two scaling. For all finite levels k, the following are rigorous bounds on actual forward error, times \(u\|A\|_F\|B\|_F\):

| upper limit on unit roundoff u | Frobenius output | max-entry output |
| --- | ---: | ---: |
| 2^−10 | \(61(3.548)^{2k}\) | \(60(2.728)^{2k}\) |
| 2^−8 | \(65(3.829)^{2k}\) | \(63(2.924)^{2k}\) |

In the bound, the base **per binary size level** as u→0 is below **3.458 for Frobenius output and 2.663 for max-entry output**. These correspond to exponents about 1.790 and 1.413 in the matrix dimension in the limit of precision; the displayed finite-u bases above are what the theorem guarantees uniformly over depth. Inputs are Frobenius in both columns. This is not a measured error, a new product count or a new operation program. It uses exactly the published 284 non-product arithmetic operations per macro (256 add/subtract and 28 exact dyadic scalings), so it preserves the published leading constant \(316/32\) and exponent \(\log_4 48\) when the same cost convention counts those scalings. Padding a non-power-of-four dimension changes only the size-independent prefactor.

## 1. Matched primary benchmark

The source paper's Table 2 uses Euclidean norms of the vectorized coefficients for both inputs (equivalently Frobenius). For **the same L/R/P formula**, it gives local factors 91.21 for Frobenius output and 25.456 for max-entry output at 4×4, hence exponents 3.256 and 2.335 in N. The source coefficient triplet independently reproduces those values (91.214034…, 25.455844…) by the source termwise expression. D818–D820 improve the **certificates**, not their algorithm or observed accuracy. The report does not claim global optimality over arbitrary fast algorithms, and does not compare the result to classical multiplication (different product count) as though the two were interchangeable. DPS [2506.19405](https://arxiv.org/html/2506.19405v1#S4), Eq. 91–92 and Table 1, use the relevant termwise norm relaxation; recursive error analyses by [Brent](https://maths-people.anu.edu.au/~brent/pub/pub002.html), [Demmel–Dumitriu–Holtz–Kleinberg](https://arxiv.org/abs/math/0603207), and [Ballard et al.](https://epubs.siam.org/doi/abs/10.1137/15M1032168) are prior. For FPS8-like u=1/16 the coarse certified bounds here are significantly worse; no low-precision performance claim is made.

## 2. Exact program, signed bound, then independent path envelopes

Read the three public SLPs as inert arithmetic syntax. Initialize each input as a standard basis coefficient row, then propagate exact signed coefficient vectors. In parallel propagate rowwise absolute **path** coefficient vectors: at a ± instruction add the envelopes of its two operands; a sign change leaves the envelope alone; an exact dyadic scaling multiplies by its absolute constant. Count the longest number of additions on an input-to-output path, not the number of named intermediate assignment statements. This method keeps any cancellation in the signed coefficient while safely recognizing that actual roundoff can disturb those cancellations. A standard product expansion gives the pointwise perturbation bound by its absolute path envelope times \(\epsilon_d=(1+u)^d-1\).

The exact matching check covers 2304 coefficient entries and the 4096 Brent equations. Respectively for L,R,P the parsed rounded depth maxima are 6,7,8; explicit assignment arithmetic counts are 80,68,108 add/sub and 4,8,16 scales. The path envelopes are strictly larger than the signed absolute maps at 167,128,0 entries, respectively. Using absolute values of the final signed rows instead of those path envelopes for L/R would be unsound. A direct, larger alternative program with independently balanced sums is available in D818 (776 non-power-of-two/sign linear operations; different finite-u bounds); the table above uses only the efficient published SLP.

For signed Frobenius propagation use D815's weighted term Cauchy with W singled out and (U,V) paired. For max-entry use D817's exact signed weighted two-input Gram bound. The replay verifies rational positivity of 48+16 signed LDL pivots for the former and per-active-row pivots for all 16 outputs. At u→0 these give the local macro factors below the squares of 3.458 and 2.663, respectively; the actual published coefficient map is unaltered.

## 3. Sharper finite-u comparison with mixed signed and path factors

Let α,β,χ be \(\epsilon_d\) for the left, right, and output maps. In a realized execution the rounded output map is linear for its fixed primitive multipliers, so it has an exact algebraic adjoint acting on the dual Z, with perturbation controlled by χ times the output path envelope. This does not assume these multipliers were chosen independently of the inputs or child values.

For the Frobenius dual, choose DPS-specific positive weights D. Separate the W singleton from the U,V pair by weighted Cauchy. The singleton block norm is bounded by c+χc_+, with c from the signed W Gram, and c_+ from the path envelope. In the weighted product of left/right block forms apply Minkowski to the four terms in the tensor product of exact+perturbed block forms. Its norm is ≤p+αp_10+βp_01+αβp_11, with the indicated path replacement in the paired Grams. For example, the bound for the α term uses the Gram of the exact signed right array and the Gram of the entrywise-absolute left array tested under its **path** coefficient map. Both are positive semidefinite and have the expected Frobenius trace; the resulting upper bound is valid for any size of subblocks. All six constants are independently bounded by exact rational positive pivots after the same row-weight congruence as in D815. Consequently take
\[
 f=(c+\chi c_+)(p+\alpha p_{10}+\beta p_{01}+\alpha\beta p_{11}),\qquad g=cp,\qquad h=f-g .
\]
This controls the propagated recursive child errors by f and the error on reconstructing from exact perturbed products rather than exact unperturbed products by h: the latter sum contains every perturbation term in the product expansion except the all-signed leading term. Thus \(E_k\le f E_{k-1}+h\), with E_0=u.

For max-entry output, the P path envelope is exactly |P|, checked entry by entry with the cyclic trace transpose handled explicitly. For each output x use rectangular Cauchy
\(f_x=(1+\chi)(\ell_x+\alpha\ell_x^+)(r_x+\beta r_x^+)\) and \(g_x=\ell_x r_x\); each root bounds the weighted signed or path norm of the corresponding frame. The uniform recurrence again holds with \(f=\max f_x\) and \(h=\max(f_x-g_x)\), **not** generally \(f=\max f_x\) and \(h=f-\max g_x\).

For either output let \(g=\max g_x\) in the entrywise case. Then \(E_k\le f^k(u+h/(f-1))\), while \(f-1\ge g-1>0\). The coefficients of h as a polynomial of nonnegative u are nonnegative (or h is the maximum of such polynomials, with zero constant terms), so h/u is monotone. These facts give the stated uniform prefactors at the upper endpoints of u and the displayed finite-u bases by comparing \(f\) to their squares. The simpler D819 proof uses a full absolute path bound only for perturbation factors; D820 is its sharper mixed certificate.

## Replay

- verify_D818_DPS48_signed_forward_error.py, D818-dps48-signed-rational-weights.json and verify-D818-dps48-signed-forward-error.json.
- verify_D819_public_DPS48_SLP_signed_forward_error.py and verify-D819-public-DPS48-SLP-signed-forward-error.json, matching the public .slp files and exact .sms coefficients.
- verify_D820_DPS48_mixed_signed_public_program.py and verify-D820-dps48-mixed-signed-public-program.json for the table above. Numerical eigen computations in the replay only select rounded rational trial caps; the certificates use exact LDL and rational comparisons to accept or reject them. No runtime weights, norm computations or extra basis change are required.
