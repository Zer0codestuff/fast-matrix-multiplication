# A uniform local limit theorem and sharp exact-tie intensity for homogeneous stored dots

Local B numerical probability result building on 3e448acd… and 829d1165…. Here **all** active mantissas in a selected dot are independent uniform stored p-bit mantissas in a common binade product scale, with fixed signs. For wide dots this identifies actual exact p-bit RNE midpoint rates, not just a rare event upper or an ideal stochastic rounding model. No claims about hardware performance, independent coordinates across a matrix, or numerical conditioning of arbitrary mixed-exponent dots.

## 1. Statement

Let p≥4 and H=2^(p−1), let X_l,Y_l be iid uniforms on the integers {H,…,2H−1}, and let
```
       W=Σ_{l=1}^w ε_l X_l Y_l,   Z=W/H²,   ε_l∈{−1,+1}.
```
Put μ_H=E[XY] and σ_H²=Var(XY); then σ_H∼H²√55/12 and is Θ(H²) uniformly. If b=Σ ε_l, the following pointwise **uniform lattice local limit** holds (w≥4; the constant is absolute):
```
   sup_{k∈Z} | P(W=k)
       − [exp(−(k−b μ_H)²/(2wσ_H²)) /(σ_H √(2π w))] |
       ≤ C/(H² w).
```
No term exponential in H and no requirement w≥log p or w≥log H. For w above an absolute constant there is also a pointwise Gaussian-tail envelope
```
    P(W=k) ≤ C/(H²√w) exp(−c (k−b μ_H)²/(wH⁴)).
```

Consequences for exact p-bit halfway values:
- **All positive signs**, absolute large w with w≤c₀H² (fixed small c₀): Pr(Z midpoint)=Θ(1/(H w)). If w→∞, √w/H→0, and the mean of Z lies a number tending to infinity of standard deviations from the nearest binade boundary, the leading term is 1/(H·2^j), where 2^j is that mean's binade. This is sharper than the width-two Θ(1/H) fixed-width result and specifies the binade-dependent leading factor.
- **Balanced signs**, even w above an absolute constant: Pr(Z midpoint)=Θ((p+log₂ w)/(H√w)), and more precisely
```
       2H/(σ_H√(2πw)) · [p + (1/2)log₂ w + O(1+(p+log w)/w)].
```
In particular if both p,w→∞, this is asymptotic to `24/(√(110π)) · (p+(1/2)log₂w)/(H√w)`. The p-term reflects true cancellation exposing a long string of smaller binades, while the independent summands spread density at scale √w. Exact zero is **not** counted as a midpoint. Multiply the entire dot by any binary power without changing the tie event.

## 2. A minor-arc gap independent of H

Use the cycle-frequency convention e(x)=exp(2πix) on θ∈[−1/2,1/2], and φ(θ)=E e(θXY). For `min_{m∈Z}|θx−m|≥κ/H`, the normalized inner sum `H^{-1}Σ_{y=H}^{2H−1}e(θ x y)` has modulus ≤1−c_κ for fixed sufficiently small κ>0, uniformly H≥8. To see it, for distances ≥1/H the geometric bound ≤1/(2H dist) suffices. For distances in [κ/H,1/H], square the modulus and take a constant fraction of ordered y,z pairs with |y−z| between H/4 and H/2, adjusting floors by harmless constants for small H. Their cosine phases lie at a fixed positive angular distance from zero modulo 2π, giving a uniform gap.

If κ/H²≤|θ|≤1/(8H), every x∈[H,2H) is good by no wrapping. If |θ|≥1/(8H), two consecutive x cannot be both within κ/H of an integer: subtracting the two near-integral residues would put θ within 2κ/H of an integer, impossible with θ∈[−1/2,1/2], κ<1/16. At least a constant fraction of x are therefore good, so averaging inner sums gives a uniform ρ<1 at every |θ|≥κ/H². No equidistribution of products modulo a potentially growing denominator is required for this step.

The central-limit core is ordinary Fourier analysis, cf. [Petrov, *On Local Limit Theorems for Sums of Independent Random Variables*](https://doi.org/10.1137/1109044). The non-fixed distribution regime and the needed H-uniform minor-arc integral are supplied explicitly here.

## 3. Additive energy gives the H⁻² integral, not a spurious log factor

We need the size of the minor arcs, not just their spectral gap. By orthogonality,
`∫|φ(θ)|⁴dθ = P(X₁Y₁+X₂Y₂=X₃Y₃+X₄Y₄)`, with four independent products. Condition on X₁=a,X₂=b and let d=gcd(a,b)≤2H. For a fixed integer target C, the equation aY₁+bY₂=C has no solutions unless d|C, and at most 1+d pairs in the box: changes of Y₁ along solutions are spaced by b/d≥H/d. Its conditional probability is ≤(1+d)/H² times the divisibility indicator.

For C=X₃Y₃+X₄Y₄, each operand modulo d has individual atom ≤3/d because the input interval length H is at least d/2. For each fixed residue c, the number of ordered pairs uv≡c mod d is at most `Σ_u gcd(u,d) ≤ d τ(d)`. (The sum equals d·Σ_{h|d} φ_Euler(h)/h.) Thus a single product residue has probability ≤9τ(d)/d for any c, and convolving the second independent product preserves that upper cap. Averaging the compatibility d|C above leaves O(E τ(gcd(a,b))/H²). Finally
```
      E τ(gcd(a,b)) = Σ_{r≤2H} P(r|a,r|b)
                      ≤ Σ_{r≤2H}(3/r)² = O(1).
```
Hence the integral is O(H⁻²) uniformly. In particular for w≥4 the absolute minor arc integral of φ^a `conj(φ)^{w-a}` is O(H⁻² ρ^(w−4)) = O(1/(H² w)), including mixed signs. A bound based only on φ's pointwise gap would need w≫log H. A multiplicative collision L² estimate carries an avoidable log H. The simple additive energy bound is what removes both.

## 4. Local inversion and spatial envelope

Center the single product: ψ(θ)=e(−μ_H θ)φ(θ). The bounded product range gives
```
     log ψ(θ)=−2π²σ_H² θ² + O(H⁶|θ|³),     |θ|≤κ/H²
```
after shrinking the absolute κ. This follows by the third moment Taylor expansion (third central absolute moment O(H⁶)), followed by log(1+z) in its neighborhood of zero. The same with conjugated imaginary sign holds for a negative term, giving the total phase factor e(b μ_H θ) and Gaussian exponent independent of b. Variance Θ(H⁴) follows for example from E[Y]² Var(X) as a lower bound and the product range as an upper; the displayed limiting constant is (7/3)²−(3/2)^4=55/144 for normalized variance. On this interval the difference to the Gaussian characteristic function is bounded by
`C w H⁶ |θ|³ exp(−c w H⁴ θ²)`, using the log expansion and κ small so the cubic remainder is absorbed into quadratic real decay. Its integral is O(1/(H²w)). The normal tail beyond κ/H² is exponentially small in w, hence also O(1/(H²w)). Invert the Fourier kernel exactly on integers and use §3 on the complement to get the local limit uniformly for all k and sign patterns.

In the exactly balanced case the logarithms pair with their complex conjugates. The odd Taylor terms vanish, so the centered log expansion has remainder O(H⁸θ⁴), rather than O(H⁶|θ|³). Integrating the same comparison with wH⁸θ⁴ gives O(1/(H²w^(3/2))); the exponential minor arc error again fits this bound. This sharper balanced error will be used in the explicit midpoint expansion.

For the Gaussian spatial envelope, split W into two independent sums of comparable lengths (at least four), each with supremum point probability O(1/(H²√w)) from the same local limit. If their total equals a value deviating by s from the combined mean, one half deviates by ≥s/2. Factor that half's tail by the other half's supremum density and sum the two cases. [Hoeffding's bounded-variable inequality](https://doi.org/10.1080/01621459.1963.10500830) yields the announced exp(−c s²/(w H⁴)) tail. This proof allows any mixture of signs in either half.

## 5. Counting the p-bit midpoint grid with the local law

In bin [2^j,2^(j+1)) for |Z|, the midpoint grid corresponds to W=(k+1/2)H·2^j, with exactly H values if the grid is integral there. It is integral precisely for j≥−p+2. No actual midpoint from integer W lies in lower binades, and zero is excluded. Endpoints of the bin are not midpoints.

All positive: deterministically Z∈[w,4w), so signed-negative bins never appear and the minimum gap between midpoint numerator values is Θ(Hw), including at a change of binade. The local envelope summed on such a separated set is O((1+H/√w)/(H²√w))=O(1/(Hw)) for w≤H². For the lower, an interval of fixed times H²√w about the mean contains Θ(H/√w) midpoint values, because spacing is also O(Hw) (it is enough to use the longest segment in one of at most three binades). Taking c₀ small ensures at least one such value and a uniform proportion of the spacing estimate. Each has mass ≥c/(H²√w) by the local limit for w sufficiently large. The claimed interior-bin leading term follows by a Riemann sum on the one grid with spacing Δ=H2^j=o(H²√w): restrict to a growing multiple of the standard deviation remaining inside that bin, use the local limit error small compared with the main after the number of grid points is counted, and use the pointwise Gaussian envelope for discarded values. Concretely choose a growing restriction slower than both distance-to-boundary in standard deviations and w^(1/4).

Balanced signs: Gaussian center zero. The full positive/negative midpoint support fits in O(p+log w) bins, each with H points. Applying the sharper balanced local error to all those points costs O((p+log w)/(Hw^(3/2))). The main term summed on the positive side is H/(σ_H√(2πw)) times
```
     Σ_{j≥−p+2} average_{grid points in j} exp(−W²/(2wσ_H²)).
```
Put Q₀=σ_H√w/H²=Θ(√w). A bin j≤floor(log₂ Q₀) contributes 1+O((2^j/Q₀)²), whose total correction is O(1); bins above have a summable doubly exponentially small contribution in distance from log₂ Q₀. Extending beyond actual support |Z|<4w changes the Gaussian sum only by O(e^−cw), already inside O(1). The sum is therefore p+(1/2)log₂ w+O(1). Double for negative values, add the uniform local error, and obtain the displayed asymptotic. No separate rounding rule at binade junctions enters because those are not halfway values.

The exact p-bit midpoint statistics here are sharply different from deterministic worst-case failure probabilities, error accumulation across evaluated circuits, or the conditional Θ(p²2^-p) possible by pinning a subtractive offset. They concern the exact dot of already-stored uniformly sampled mantissas. We did not find a primary previous result for these exact midpoint rates and constants, while the generic Fourier local limit method and Hoeffding estimate are classical.

## 6. Reproduction

Run `python3 verify_homogeneous_dot_local_limit_ties.py`. It obtains exact numerator-lattice probabilities by carry-free integer polynomial powers for p=4,…,7 and w=8,…,48, both positive and balanced. The total mass and means are independently checked; exact integer half-point tests give tie counts, compared with Gaussian approximations only for diagnostics. These eight paired fixtures cover 378,648 lattice-index evaluations. The uniform local limit estimate, energy bound and asymptotic constants are analytic, not inferred from the small sizes.
