# Shared operands: Gaussian macro correlation survives, but exact RNE phase changes regimes

Local B multivariate extension of e4a58549… and 655ee27a…. These are **exact stored dots followed by one deterministic p-bit RNE operation**, not inner product-wise rounding or stochastic rounding inputs. A fixed finite set of selected outputs sharing rows or columns has correlated Gaussian macro values; in the high-resolution limit their actual normalized RNE phases nevertheless become independent. At the positive width crossover, two outputs sharing a row/column have a genuinely **positive** limiting covariance of deterministic errors in ulps. Disjoint edges remain independent. No rank or hardware performance claim.

## 1. Multivariate stored dot and lattice local law

Take d distinct chosen graph edges, d fixed as p,w grow. For lane l, all row and column stored integer significands (X_{i,l},Y_{j,l}) are independent uniforms on [H,2H), H=2^(p−1), and different lanes are independent. Same binade product scale on every lane (binary scaling of exact dots is harmless). On each lane use a common deterministic sign ε_l across the chosen outputs; balanced means Σ ε_l=0 and positive means all plus. Set
```
      W_e = Σ_l ε_l X_{i,l}Y_{j,l},     Z_e=W_e/H²,
      m_H=E[X/H],   v_H=Var(X/H),
      Σ_H = v_H² I_d + m_H² v_H (P_L P_Lᵀ+P_R P_Rᵀ),
```
where row e of P_L/P_R indicates its actual left/right endpoint. A single normalized lane vector has covariance Σ_H: the same-edge variance is (v_H²+2 m_H²v_H), and shared-endpoint covariance is (m_H²v_H). Disjoint covariance zero. This matrix is uniformly positive definite for fixed d and H≥8. The limit has m=3/2 and v=1/12.

For arbitrary fixed edge pattern, w≥C_d log H suffices for the uniform pointwise local law
```
   Pr(W=k) = (H²√w)^−d [ g_{Σ_H}((k−H² m_H²(Σε_l)·1)/(H²√w))
                                      + O_d(w^−1/2) ],
```
where (g_Sigma) is the centered normal density. The error is (O_d(w^{-1})) when the signs are balanced. For a fixed star (all chosen edges have one shared endpoint), including **any pair of overlapping outputs**, the law holds uniformly in H for all sufficiently large w dependent only on d, **without** a log H requirement. Disjoint pairs follow directly by independence and the scalar local theorem.

### Gap and central integral

For one lane, take frequency θ∈[−1/2,1/2]^d. If some θ_{ij} has magnitude≥κ/H², condition on all variables except X_i,Y_j. The phase as function of those two is exactly θ_{ij}X_iY_j+αX_i+βY_j+γ. Average over Y_j first: the normalized geometric sum has phase step θ_{ij} X_i+β, whose modulus is ≤1−c_κ wherever distance to an integer is ≥η/H, for fixed small η<κ/16, as in the scalar proof. If |θ_{ij}|≤1/(8H), the X progression lies within an interval of length≤1/8; at most 1+2η/(H|θ_{ij}|)≤1+H/8 positions are within η/H of an integer (at most one such neighborhood intersects). For |θ_{ij}|≥1/(8H), two consecutive bad positions are impossible, since they would imply |θ_{ij}|≤2η/H. Thus a fixed fraction is good, giving uniform gap ρ<1 outside the κ/H² central cube, independently of fixed conditioned offsets. Simplicity of the mask guarantees the one θ_{ij} cross coefficient is not a sum from duplicated edges.

On the central cube the centered log characteristic function is `−2π²H⁴ θᵀΣ_H θ+O_d(H⁶ ||θ||³)` after choosing sufficiently small κ depending on d, from bounded moments and the covariance lower bound. Pairing signs removes odd terms in the balanced case. The integral comparison with the normal kernel is exactly the d-dimensional version of e4a58549… §4, giving an absolute error O_d((H²√w)^−d w^−1/2), or O_d((H²√w)^−d w^−1) in the balanced case. On the minor region the crude absolute bound ρ^w suffices when w≥C_d log H (increase C_d to absorb the polynomial power of w; if w far larger than log H, its exponential cost dominates automatically). Keep d fixed here; no claim all E outputs have a high-dimensional Gaussian torus.

### Uniform H-independent energy for every star

For a fixed same-row star of d outputs (same-column transposes), the lane vector is (XY₁,…,XY_d). Take a fixed integer r with 2r>d+1 and r≥2. The `2r` Fourier moment is the probability that two independent sums of r such lane vectors agree. Condition on all 2r shared row factors, denoting the first and second groups by (a_1,…,a_r) and (c_1,…,c_r). Let (D=gcd(a_1,…,a_r)) and (g=gcd(a_1,…,a_r,c_1,…,c_r)). For a single column's given RHS (	au), the left equation (sum a_i Y_i=	au) is impossible unless D|τ and has conditional probability ≤C_r D/H² when D|τ. Indeed modulo a_r, the first r−1 variables have residue atoms ≤2/a_r because a_r∈[H,2H); the linear map on their residue vectors has fiber size D·a_r^(r−2). Thus compatibility modulo a_r has probability ≤2^(r−1)D/a_r and thereafter the last uniform Y_r is one prescribed integer (probability ≤1/H). The RHS (sum c_iY'_i) is divisible by D with probability ≤(3^r g/D), using its residue atom bound ≤3/D and fiber size g·D^(r−1) modulo D. The collision probability for that column after RHS averaging is ≤C_r g/H². Different columns have independent nonshared factors **after** conditioning the two row-factor lists, so all d equations have probability ≤C_d g^d/H^(2d). Averaging `E[g^d]≤Σ_{k≤2H} k^d (3/k)^(2r)=O_d(1)`. Hence ∫|φ|^(2r)=O_d(H^(−2d)). Multiply this integral by ρ^(w−2r) on the minor arcs, removing the log H condition by the same uniform argument as the scalar additive energy proof. For d=2 one may take r=2. This also handles the fixed d=1 scalar case. For a complex edge pattern with cycles, this stronger energy bound is not claimed.

## 2. High-resolution joint actual phases and error decorrelation

Take all p,w→∞ under the applicable conditions above. In the balanced case normalize each macro by its standard deviation (s=σ_H√w/H²), and each residual by its **local** binade ulp Δ_e(Z_e) as in 655ee27a…. Then the joint law of the d standardized macros and d normalized residuals converges to the Gaussian with pair covariance above (standardized) and **independent uniform** phase coordinates on [−1/2,1/2]^d, independent also of the macro vector. In the all-positive case in the high-resolution range w=o(H²) center the macros by their mean first; the same phase conclusion holds, even if an output can cross a binade boundary.

To prove this, use the lattice local law to replace the joint integer law on any compact standardized box by the Gaussian grid density with error tending to zero in total mass. Marginal Hoeffding bounds provide tightness without assuming the edges independent. Remove neighborhoods of zero in the balanced case and trim each box by exact binade boundaries along each axis (finitely many on fixed compact-away-from-zero ranges, uniformly in the binary phase). On every remaining product of complete quantizer cells the Gaussian density and the continuous macro test vary by o(1): cell diameter O_d(1/H) balanced, O_d(√w/H) positive. Uniform product lattice sampling inside that rectangle gives independent residual grids coordinate-by-coordinate, with each grid tending to uniform; ties occupy at most a vanishing fraction per cell. Partial cells at the finitely many cuts are negligible, as justified by the local law and Gaussian density bound. This is the multivariate counterpart of high-resolution quantization (compare [Gray–Neuhoff](https://www.3dcompression.com/-gray/q.pdf)); the proof here actually uses the fixed-word lattice, not a generic independence assertion for nonlinear roundoff.

In particular for two distinct edges the actual final absolute errors, after scaling by the appropriate common RMS unit (balanced s/H; positive mean/H), have covariance tending to zero. On compacts, multiply each normalized residual by its local binade scale and use that the cell multiplier depends only on the macro; then product residual averages vanish. The tails of scaled squared errors are uniformly integrable by Höeffding and the bound (|RN_p(Z)-Z|≤|Z|/(2H)). Limits are uniform over graph topology for any fixed d; they do not justify pretending all E final errors jointly independent or bounding the RMS of a maximum without a further union/tail calculation.

## 3. Crossover positive dots: covariance strictly survives for shared operands

Suppose two distinct edges share exactly one endpoint. Let all signs be positive and w≈λH² with an interior-binade mean, as in 655ee27a…; choose a subsequence with a=s/Δ→a₀∈(0,∞) and phase u={m/Δ}→u₀. Both margins use the same m,s,Δ since each dot has the same width and input law. The standardized macro pair tends to a centered bivariate Gaussian (G₁,G₂) with correlation
```
      ρ = (m² v)/(v²+2m²v) = 27/55 .
```
Here m=3/2 and v=1/12 are limiting **one-factor** mean and variance, not the dot mean. Both local residuals have the joint limit ((r(u₀+a₀G₁),r(u₀+a₀G₂))), where (r(x)=Q(x)-x) is the centered nearest-integer sawtooth. The mapping is continuous almost surely under the Gaussian law; off-bin events vanish under the stated interior margin. RNE tie parity therefore does not alter this limit. Disjoint outputs are actually independent in every finite p,w (no shared variables) and remain so.

For the overlapping edges, write (G_i=sqrtρ,U+sqrt{1-ρ},V_i) with independent standard Gaussians. The limiting covariance equals
```
      Var_U( E_V[r(u₀+a₀(√ρ U+√(1−ρ)V))] ) > 0.
```
Conditional independence gives the equality. The inner function is a continuous nonconstant function of U: Gaussian convolution of the periodic sawtooth multiplies its kth Fourier harmonic by (exp[-2π² k² a₀²(1−ρ)]), and its first harmonic is nonzero. Since a₀√ρ>0, the Gaussian U with full real support sees this variation and the variance is strictly positive. Boundedness (and the bounded off-bin scaling for positive dots) gives moment convergence, so this is a genuine positive limiting covariance in ulps, not just dependent macro variables. At high resolution §2 gives vanishing normalized covariance even though the same macro correlation persists. This shows precisely how the crossover can invalidate uncorrelated deterministic-final-roundoff approximations on overlapping output coordinates. It does not assert such error persists for unrelated exponent profiles or for internal circuit rounding.

## 4. Replay

Run `python3 verify_selected_shared_operand_rounding_covariance.py`. It enumerates the histogram of the shared row, exactly convolves each column's conditional dot law, and computes the resulting actual covariance via the variance of the conditional mean (no Monte Carlo). Observed positive finite covariances include 0.00052025 ulp² at p=3,w=12 (limiting Gaussian diagnostic 0.00052770) and 0.00532379 ulp² at p=3,w=23 (diagnostic 0.00553387). Some smaller or boundary-near sizes differ materially from the limiting Gaussian, as expected. The proof, not these diagnostics, establishes the limiting covariance and local law.
