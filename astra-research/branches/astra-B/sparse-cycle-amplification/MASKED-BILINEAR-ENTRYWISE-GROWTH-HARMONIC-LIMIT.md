# Intrinsic harmonic tradeoff for entrywise growth of fast selected dots

Internal exact theorem over real or complex data. For an ordered bilinear decomposition on a simple mask with E requested edges, width w, and R nonzero paired products, define the per-output absolute coefficient growth

    G_e = Σ_g |c_{g,e}| · ||a_g||₁ · ||b_g||₁,

where a_g,b_g are its numerical factor arrays in **physical entry coordinates** and c_g its output factor. Then

    Σ_e w²/G_e ≤ R,
    Σ_e G_e ≥ (Ew)²/R,             max_e G_e ≥ E w²/R.       (1)

The first is strictly stronger than a single worst-output estimate: at most tR outputs can have growth at most t w². In particular with leading-one products R=(1+o(1))E, any fixed fraction cutoff 0<t<1 leaves at least (1−t−o(1))E outputs with growth ≥t w². Classical separate scalar products have constant G_e=w. Thus leading-one arithmetic at growing width carries an **intrinsic width-factor loss in this coefficient-growth measure**, regardless of graph, tape construction, or unlimited vertex mixing. This is not a bound on every implementation's roundoff, physical stability, unrestricted rank, or time. It does not contradict normwise floating-point algorithms using increased precision, basis changes evaluated with cancellations, or wider numeric word lengths. The argument works in the specified physical entrywise coordinates.

## 1. Compress all required coefficients before Cauchy

For generality allow a weight ω_{e,l} on each requested edge-lane monomial (include zeros if useful). Write the tensor coefficient identity as

    ω_{(i,j),l} = Σ_g a_{g,i l} b_{g,j l} c_{g,(i,j)}.

Extend c_g by zeros on unrequested physical pairs. Put L_g=||a_g||₁ ||b_g||₁ ||c_g||₁. For any one gate,

    Σ_{(i,j), l} sqrt(|a_{g,i l} b_{g,j l} c_{g,(i,j)}|)
        = 〈sqrt(|a_g|) sqrt(|b_g|)^T, sqrt(|c_g|)〉_F
        ≤ sqrt(L_g).

The inner product here reshapes a,b as physical vertex×lane, and c as physical left×right (mask zeros kept). This is the triangle-index Frobenius inequality `||AB^T||_F≤||A||_F||B||_F`, for the entrywise nonnegative square roots. The latter is not a theorem about the original data ring or a numerical algorithm for square roots. At every required coefficient the triangle inequality and sqrt subadditivity give

    sqrt(|ω_{e,l}|) ≤ Σ_g sqrt(|a_{g,i l} b_{g,j l} c_{g,e}|).

Summing and applying one scalar Cauchy–Schwarz yields

    (Σ_{e,l} sqrt(|ω_{e,l}|))² ≤ R Σ_g L_g = R Σ_e G_e.       (2)

This controls exact accelerated solutions without using rank cuts or a restricted bank shape. Sign cancellations and off-mask monomials are fully allowed; taking absolute values is an upper bound on the contribution a gate can lend the required coefficient and gives the lower on growth.

Let s_e=Σ_l sqrt(|ω_{e,l}|), and ignore output coordinates with s_e=0. Apply (2) to the same factorization with each output scaled by arbitrary z_e≥0, leaving the gate count at most R. Then `(Σ_e sqrt(z_e) s_e)² ≤ R Σ_e z_e G_e`. On active outputs G_e>0, since the nonzero coefficient is a finite sum. Choose z_e=(s_e/G_e)² and cancel the common positive sum:

    Σ_{e:s_e>0} s_e²/G_e ≤ R.                                (3)

For unweighted masks s_e=w, so (1) follows (arithmetic mean ≥ harmonic mean). Conversely, **every** subset of outputs counts separately through (3) if desired: # with G_e≤t w² is at most tR. The result remains valid for variable per-output lane sets or arbitrary phases of coefficients.

## 2. Endpoint equality and extensions

In unweighted (2), a putative equality with R<n=Ew would make all inequalities equal everywhere. For each required monomial, equality of `sqrt(sum p_g)≤sum sqrt(p_g)` forces exactly one gate contributing a nonzero coefficient; the term has the target phase. For each nonzero gate, equality in the Frobenius triangle bound on its square-root absolute arrays makes both `sqrt(|a_g|)` and `sqrt(|b_g|)` rank one as physical-by-lane matrices, with a common nonzero lane factor, and makes `sqrt(|c_g|)` proportional to the product. This follows from the singular-value/Frobenius inequality: equality forces the top singular value to capture all squared mass on both input arrays and aligns their right singular vectors. Thus its absolute supports are S×L, T×L and S×T, with the last a full biclique in the actual mask. Every coordinate of S×T×L is a required monomial in the unweighted case. If the gate covers more than one such monomial, vary one factor index at a time:

- if two different lanes occur, the product contains an off-target monomial (i,l),(j,l'), output (i,j), l≠l';
- if two left vertices occur, it contains an off-target monomial (i,l),(j,l), output (i',j), i≠i'; similarly for right vertices.

In each case cancellation would require another gate contributing that off-target term, but any other gate's above support structure containing it necessarily contributes at least one of the first gate's **same required monomials**, violating uniqueness. So every gate covers exactly one required monomial; R=n, and the classical coordinatewise decomposition attains equality. This strictness is only for the unweighted standard tensor with all w lanes present per requested edge; the weighted inequality itself is unconditional. No quantitative gap beyond (2) for R<n is asserted here.

Approximate coefficient version: let T̃ be represented by the algorithm and suppose its full coefficient Frobenius error from target T is at most ε. Apply the same proof to just the prescribed monomial entries of T̃. Off-target entries do not enter the lower bound. In the unweighted case `sqrt(|T̃_m|)≥1−|T̃_m−1|` on each required coefficient. Thus `(n−sqrt(n) ε)_+² ≤ R Σ_e G_e`; also `Σ_e (Σ_l sqrt(|T̃_{e,l}|))²/G_e≤R` ignoring output rows whose selected coefficients are all zero. This statement measures approximation of the coefficient tensor, not a componentwise floating-point error lower bound.

Interpolation: for 1≤p≤2, replace each square root of the amplitude by the p/2 power. It is still subadditive, and the same Frobenius proof gives per-gate bound L_{g,p}^{p/2} with `L_{g,p}=||a_g||_p||b_g||_p||c_g||_p`. Concavity gives

    Σ_g L_{g,p} ≥ R^(1−2/p) (Σ_{e,l}|ω_{e,l}|^(p/2))^(2/p).

At unit weights this is `Σ L_{g,p}≥Ew·(Ew/R)^(2/p−1)`. It ranges from (2) to the ordinary Euclidean nuclear lower at p=2, for which the distinct sharper residual inequality is in `MASKED-BILINEAR-RANK-FROBENIUS-GROWTH-TRADEOFF.md`. Only p=1 has the simple harmonic per-output law above, since Σ L_{g,1}=Σ G_e by linearity in absolute c coefficients.

## 3. What grows and what does not

For a square dense N×N multiplication (E=N²,w=N), (1) gives max-output coefficient growth ≥N⁴/R and a harmonic mean bound of the same size, whereas the classical scalar formula has G_e=N. If an exact family uses R≤N^{ω+o(1)}, the max growth must be at least N^{4−ω−o(1)} in this norm; the inequality also applies to every mask in the local sparse-output construction at leading R≈E. No two-by-two exact rank, rectangular exponent, or floating-point practical tradeoff is being newly claimed.

In the current signed tape, each private good gate has input ℓ₁ factor size `1+(w−1)(√K−1)` for matching size K, and coefficient −1 for only its own output. Therefore its contribution **per such output** is `[1+(w−1)(√K−1)]²`, already Ω(w² K) for w≥2 and K→∞. The intrinsic (1) is only order w² under leading rank, leaving a large stability-optimization gap. The present compiler is exact all rings and designed for operation count, not coefficient growth. Fixed factor rescaling cannot change these product norm summaries.

Matched prior: [Ballard–Benson–Druinsky–Lipshitz–Schwartz, Improving the Numerical Stability of Fast Matrix Multiplication](https://doi.org/10.1137/15M1032168) defines the same worst-output absolute coefficient parameter (there called a stability factor), in a larger rounding analysis that also accounts for addition chains. [Miller, Computational Complexity and Numerical Stability](https://doi.org/10.1137/0204009) already gives a classical-operation obstruction for a different strong componentwise roundoff condition; the present claim is instead quantitative for the coefficient parameter, across arbitrary masks and weighted outputs. [Dai–Lim](https://arxiv.org/abs/2207.08769) concerns Euclidean/nuclear growth, not the harmonic bound. [Demmel–Dumitriu–Holtz](https://arxiv.org/abs/math/0612264) proves normwise stable fast algorithms in a different numerical sense, not contradicted here. No claim is made of absolute priority or of a measured stability advantage against a specific implementation.
