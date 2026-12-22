# Finite-precision RNE lower for dyadic formulas with exact linear stages

Local B quantitative delta to MASKED-ACTUAL-RNE-EXACT-DECODER-STRONGER.md, part B. It removes the precision-first limit **in that restricted architecture**. This does not quantify the fully rounded affine/entropy or FMA comparison.

## 1. Statement

Let an exact dyadic selected-entry multiplication formula at output count E, lane width w, and r paired products have effective dyadic input and output coefficients of absolute value ≤2^B, all with denominator dividing 2^B, B≥1. Let N denote the total number of input entries from both sides. Input coordinates are independently stored by binary p-bit rounding of uniform [−1,1] variables, with unlimited exponents. The input and output linear maps are exact, and each actual paired product alone is rounded to p bits. There exist absolute constants C,c>0 such that
```
 p ≥ C [ B + log₂(2+N+r+E+w) ]
       ⇒ RMS_relative_to_exact_on_stored ≥ c u sqrt(Ew/r),
       u=2^(−p).
```
The constants from this proof are conservative; no claim to a usable threshold for IEEE32/64 or rounded encoder/decoder. The point is logarithmic parameter dependence rather than an unspecified limit. Output and input coefficient heights are for the collapsed exact linear maps, not an arbitrary computed intermediate.

## 2. Compare pairwise moments to an auxiliary conditional Haar law

On stored input x,y set q_t=a_t(x)b_t(y). At a nonzero q_t write s_t=2×2^floor(log₂|q_t|); its scaled actual error is z_t=s_t f(2^p q_t/s_t), f=RN_to_even_integer−id. Put zero error when q_t=0. Define an auxiliary random error at the *same stored macro x,y*: group products rationally proportional (ordinary proportional here since dyadic), choose uniform independent representative phases across these classes, and within each class use the exact circular frequencies from common period clearing c_t/s_t denominators at these macro binades. Its per-pair law has Fourier coefficients 1 exactly when the corresponding integer combination of q_t/s_t,q_j/s_j as nominal polynomials vanishes, and 0 otherwise. Representative phases and common periods can depend on the pair/class macro binades; the Fourier characterization is independent of which clearing period is chosen. Zero q_t terms are again zero. The *entire product-only variance lower* for this auxiliary law is deterministic conditional on macro inputs and was proved by fundamental frequencies in the previous exact-decoder note: every proportional class contributes at least q_g² ||v_g||²/(2π² n_g). Thus unconditional auxiliary decoded risk is at least σ_p^4(Ew)²/(2π²r), where σ_p² is the common variance of the stored independent centered inputs. This formula requires neither nonlinear binade data convergence nor comparison between stored and ideal continuous expectations. σ_p² is bounded below by an absolute positive constant for p≥4.

We show with the above p≥CΛ, Λ=B+log₂(2+N+r+E+w), that each actual per-pair second moment of z_t,z_j differs from the auxiliary one by at most 2^(−20Λ). Here independent-class covariances need not be exactly zero at finite p, and exact nominal proportional repetitions need not receive independent physical noise.

## 3. Quantitative digital Fourier estimate with product-binade masks

For given two nonzero product binades e,f and Fourier integers m,n with |m|,|n|≤T, let D be the event that the stored values of q_t,q_j lie in those absolute binades, and consider
`I=E[1_D exp(2πi·2^p·(m q_t/s_e+n q_j/s_f))]`.
If the bilinear polynomial in parentheses is identically zero then I=P(D), matching its auxiliary moment exactly. Otherwise choose a position (i,k) of nonzero coefficient A_ik. Hold all storage coordinates except x_i,y_k fixed. Within each occupied sign/binade of each chosen coordinate, the input lattice increments are h_x2^(−p),h_y2^(−p); probabilities at interior nodes agree with uniform Lebesgue rounding-cell lengths times 1/2. Boundary nodes (± endpoints and input powers of two) in the finitely retained binades contribute O((K_x+1)2^(−p)) in total. Small-input coordinates |x_i| or |y_k|<2^(−K_x) contribute O(2^(−K_x)+2^(−p)) (independent of how the pair mask D restricts them).

For any fixed y_k and all other coordinates, D constrains x_i to a union of at most four intervals: each q is affine linear in x_i, and an absolute binade is the union of two intervals. Zero slope restricts all or no x. Thus the masked sum over x-grid nodes in one signed binade is at most four weighted geometric sums with phase increment α=h_x(A_ik y_k+offset). If dist(α,ℤ)≥δ they have total modulus O(2^(−p)/δ) when multiplied by their probability weights. Across the y-grid in one signed binade, α changes with nonzero step h_x A_ik h_y 2^(−p). Its interval length is at most |h_x A_ik| times the binade length, ≤|h_x A_ik|. The total (unconditional on D) y probability with dist(α,ℤ)<δ is at most
```
 C (1+1/|h_x A_ik|) δ + C(1+|h_x A_ik|) 2^(−p),
```
by covering by O(1+|h_x A_ik|) relevant integer neighborhoods, each with length O(δ/|h_x A_ik|) plus one endpoint grid cell. This bound is uniform in all held coordinates. Sum over the signed binades of these two coordinates only, then integrate the other coordinates; no enumeration over N-dimensional chart tuples occurs. With δ=2^(−p/2), the nonzero I obeys
```
 |I| ≤ C 2^(−K_x) + 2^[C(B+K_q+K_x+log₂(2+T)+Λ)] 2^(−p/2)
```
where we retained only product binades with |q_t|,|q_j|≥2^(−K_q). Here h_x≥2^(−K_x), and dyadic factors ensure
`2^(−2B−O(Λ)) ≤ |A_ik| ≤ 2^(2B+K_q+log₂(2+T)+O(1))`:
a nonzero dyadic sum of the two scaled coefficients has denominator limited by 2B and the *positive* binade exponent O(Λ), and its numerator magnitude by the smallest retained q binade and |m|,|n|. This avoids any dependence on the potentially large product of denominator clearings across many proportional copies. It is not necessary to have pairwise independent actual finite-p phases.

## 4. Sawtooth smoothing and global budget

For stored data |q_t|≤2^O(Λ) deterministically and |z_t|≤2^O(Λ). Dropping bins below 2^(−K_q) costs ≤2^(−K_q+O(Λ)) to either per-pair moment, since that term's error scale is below 2^(1−K_q). There remain O(K_q+Λ) binades per gate. Choose a jump window parameter ε=2^(−C₁Λ), with C₁ large enough; replace the RN sawtooth by its bounded continuous piecewise-linear smoothing in an ε-neighborhood of a half-integer, preserving equality elsewhere. The smooth function and a bounded continuous majorant of its error window of total support O(ε) have Lipschitz O(1/ε). Fejér averaging a T-degree trig polynomial then gives uniform error O(log T/(ε T)); the elementary bound is from the first moment O(log T/T) of its nonnegative convolution kernel. Take T=2^O(Λ) large enough for uniform error ≤ε. Sup norm and individual Fourier coefficients are bounded by an absolute constant. For each bin pair (a) the smoothed pair expectation is a weighted sum of O(T²) Fourier tests, (b) the actual error-window probability is bounded by the matching auxiliary Haar marginal O(ε) times P(D), plus O(T) times the nontrivial Fourier estimate and the uniform ε error times P(D). The auxiliary conditional marginals in nonzero bins are uniform, including for proportional pairs, so this controls both actual and auxiliary unsmoothing even if true discrete ties occur. Exact zero terms never enter nonzero bins.

Choose K_q=O(Λ) first large enough for discarded product tails, then ε=2^(−O(Λ)), T=2^O(Λ), and finally K_x=O(Λ) large enough to beat T², the bin pair count, and all s_es_f weights. The geometric estimate with p≥CΛ (C now sufficiently large absolute) beats the same weights and gives total per-pair discrepancy ≤2^(−20Λ). All choices are area/height estimates, not an exponentially large cost per input dimension. Sum over the exact decoder: difference of decoded scaled risks is at most
```
  2^(−20Λ) Σ_{t,j}|⟨C_t,C_j⟩| ≤ 2^(−20Λ) r² E 2^(2B),
```
negligible against σ_p^4 (Ew)²/(2π²r)≥const/r. Therefore actual mean-square is at least half the auxiliary lower after scaling by u². Normalizing by exact stored target energy σ_p^4 E w proves §1.

Nearest primary antecedents are standard Weyl/Fejér kernel estimates and exact scalar rounding variance; see the previous actual RNE notes for Kaneko–Liu and Constantinides et al. The distinguishing derivation is the uniform clipped product-binade geometric sum at actual input storage and its coupling to the mask's ordinary tensor-energy lower. Still excludes all earlier fused / affine or rounded-linear extensions from this finite threshold.
