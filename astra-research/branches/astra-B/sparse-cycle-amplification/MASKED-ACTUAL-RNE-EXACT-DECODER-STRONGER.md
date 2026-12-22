# Actual isolated products: a stronger rank lower for an exact decoder

Local B. Separate from fully rounded decoder entropy: that remains Ω(E log w), while this more restricted decoder yields a polynomial arithmetic cost. Inputs are p-bit real storage from independent centered continuous coordinates of common fixed variance, e.g. iid Gaussian or bounded uniform; benchmark the exact operator on the stored data, fixed formula and p→∞ first, unlimited exponents. The formulas have nonzero nominal product polynomials and a final **exact** linear decoder, and all paired products use actual p-bit RNE. For result A allow dyadic p-bit rounded pregate circuits; for B pregates are also exact. No claims for a generally rounded decoder or fused terminal products.

## A. Rounded pregates + exact decoder: stable RMS requires Ω(E sqrt(w)) products

For a fixed mask with E output entries and w lanes, product count r and γ=r/E, actual asymptotic relative RMS coefficient satisfies
```
   liminf RMS_relative/u ≥ sqrt(w)/(sqrt(96) γ).
```

Group proportional nominal bilinear product polynomials into classes, writing q_t=c_t q for each class with representative rank-one q=a(X)b(Y), and v=Σ_t c_t C_t for its aggregate exact decoder vector. Here C_t are original decoder columns. The exact dyadic prelinear model gives c_t rational. On each macro chart with fixed input residue classes, s_t=2×2^floor(log₂|c_t q|) in scaled ulps and pregate offsets β_t=f_t/s_t are deterministic continuous functions of the macro inputs. Choose an even common dyadic-period multiple L enlarged by any odd denominators needed to make all a_t=L c_t/s_t signed integers. (It need not be dyadic itself after the clearing.) By the audited digital Weyl lemma, θ={2^p q/L} is Haar conditional on macros/classes. Errors across this class have the vector-valued limiting form
```
   F(θ)=Σ_t s_t C_t f(a_t θ+β_t),   f(x)=RN_to_even_integer(x)−x .
```
Conditioned on macros/classes each term is centered. For any two different proportional classes, their representative matrices are nonproportional, so their phase pair is jointly Haar and the class errors cross-uncorrelated. There is no full independence claim, and the total first-order pregate perturbation after the exact decoder is deterministic in this conditional calculation, so cannot change the summed conditional variance.

On a circle the F curve is piecewise affine, and its derivative between jumps is −L v. There are at most M=Σ_t |a_t| discontinuity points, counting possible collisions only once. If a jump is not located at 0, join the two endpoint arcs by periodicity; their common lifted derivative persists. A length-ℓ arc contributes at least L²||v||² ℓ³/12 to the integral of ||F||², since centering the affine segment minimizes integrated squared norm. If there are no jumps, periodicity forces v=0 and the claimed lower is trivial. Summing and Jensen give L²||v||²/(12M²). As s_t≥|c_t q| and M/L≤n/|q| for a class of size n, this is at least |q|² ||v||²/(12 n²). This bound holds even with arbitrary macroscopic shifts β_t, and after applying any fixed output projection to C_t,v.

Choose orthogonal projection P killing the aggregate vectors of classes of size n>2γ; there are at most r/(2γ)=E/2 of them. The original error's norm dominates its projected norm. Even if large classes have nonzero projected individual columns and error, exact macro cross covariance is zero, so their noise can be dropped from the lower. The projected exact mask decomposes only in small classes as Σ a_g⊗b_g⊗P v_g, has squared Frobenius energy w dim P≥Ew/2 and injective norm ≤1. By tensor pairing
```
 Ew/2 ≤ Σ_g ||a_g||||b_g||||Pv_g||,
 (Ew/2)² ≤ (Σ_{small} n_g²) Σ_{small} ||a_g||²||b_g||²||Pv_g||²/n_g² ,
 Σ_{small} n_g² ≤ 2γr .
```
Since E_data[q_g²]=σ_X²σ_Y²||a_g||²||b_g||² and stored exact selected energy tends to Ew σ_X²σ_Y², divide through to obtain the constant 96. Macro truncation and almost-everywhere Haar convergence justify the lower for expected squared errors as in the main digital torus note. Q-proportional and R-proportional grouping agree for dyadic coefficients.

## B. Exact pregates too: stable RMS requires Ω(Ew) products

If all pregates and decoder are exact, offsets β_t vanish. In this case even arbitrary **exact real coefficients** may be used: group by rational proportionality, so pairwise distinct groups have no nonzero integer combination and hence the pairwise Haar claim remains. The group mean is zero as above. Within each rational proportional class and macro binades,
```
 |a_t| = L |c_t|/s_t ∈ [ L/(2|q|), L/|q| ) .
```
Consequently no distinct positive frequency |a_t| equals any other such frequency times an integer ≥2. Since f is odd away from jump points, define U_j=Σ_{|a_t|=j} sign(a_t) s_t C_t. Then F=Σ_j U_j f(j θ), and the class decoder is v=L^(−1) Σ_j j U_j. The first Fourier coefficient of f has magnitude 1/(2π), by direct integration of its centered unit-slope affine sawtooth and jump. At positive frequency j, no other base class frequency can enter by a harmonic after grouping equal j. Parseval for ±j gives
```
 E||F||² ≥ (1/(2π²)) Σ_j ||U_j||² ≥ |q|² ||v||²/(2π² n) .
```
The second inequality is Cauchy with j/L<1/|q| and at most n distinct j's. No result about higher harmonics is required. Repeat tensor pairing with **all** classes and γ weights n_g instead of n_g²: Σ_g n_g=r, so
```
 liminf RMS_relative/u ≥ sqrt( Ew / (2π² r) ).
```
In particular repetition of proportional products at many different exact rescalings cannot fake a stable near-leading count with exact linears. This is stronger than assuming independently perturbed products, and only uses covariance established under digital input phases. A compensated algorithm with a rounded nonlinear-in-errors decoder may respond to the observed coarse residues; it is not covered.

## Prior and boundaries

The sawtooth and Parseval computations are elementary, and older rounding literature models product noise (see the digital-torus main note for Kaneko–Liu 1973, Dahlqvist et al. and related primary work). The point of the present result is the exact scaled-class moment lower plus the total masked-specific product-count consequences, not a new scalar quantizer rule. Exact stage linearity is a real restriction, not a free comparison to arbitrary decoder implementations. The vector sawtooth bound A cannot simply be substituted in a fully rounded pipeline because the decoder discrepancy can depend on joint coarse residues of dependent gates. No uniform precision threshold or hardware claim.
