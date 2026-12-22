# Coarse-split architecture: first-order correction needs almost E output directions

Applies to the specific coarse/small-input construction of MASKED-FMA-ALL-P-STABLE-TWO-CALLS.md, not to all FMA algorithms. Under its fixed G coarsening with b guard bits, the one balanced width-double call is asymptotically count-optimal **inside a separately computed low-amplitude linear-output correction architecture** when b grows. More precisely, if the correction's leading output values belong to a fixed q-dimensional subspace of the E requested physical output slots and the final relative RMS coefficient at base u is at most K, then
```
              E−q ≤ [(K+2)^2 / (2·2^(2b))] E .                  (A)
```
A separately evaluated homogeneous bilinear correction on bounded scaled small operands, with r_cross paired products and fixed exact output linear map, has q≤r_cross at first order even when evaluated with ordinary RNE (which contributes only O(u²) in the balanced stage). The implemented width-double call provides q=E and uses E+o(E) products. This does not lower-bound other algorithms that mix the coarse/private/cross computations in the same fusion, use non-fixed output spaces, or use large internal cancellation specifically to create first-order numerical effects.

## 1. Centered coarse quantization noise on the stored grid

Use iid continuous X,Y ∼Uniform[−1,1] coordinatewise and store at p by genuine RN_p. Coarsening follows the previous proof, G=2^(b+1)u, and X_L=X_p−X_H, Y_L=Y_p−Y_H. Away from the measure-zero input binade boundaries, local actual stored spacing is s u, s=2^(e+1)≤1. Rounding input onto the coarser G-grid uses ties to even; over one complete pair of G-periods the stored mantissa residue is conditionally uniform as p→∞, jointly with the nominal continuous value, by elementary equal-cell Riemann sums on each binade. The even-period overcomes ties and is independent across coordinates. Write B=2^(b+1), N=B/s (an even integer). The limiting scaled residual X_L/u has a symmetric law: interior points j s, −N/2<j<N/2 each have probability 1/N, and the endpoints ±B/2 each 1/(2N). Consequently its conditional mean is zero, and conditional variance is
```
                 ν²(x) = B²/12+s²/6 ≥ B²/12 .
```
Using a single G-period would get the wrong mean at positive-mass ties. This is the actual p-bit coarse grid, not a hand-assigned independent roundoff model.

## 2. First-order cross covariance and orthogonal cost

Write Z_e for the limit of Θ_e/u at edge (i,j), where Θ=T_w(X_L,Y_H)+T_w(X_H,Y_L). In the combined limiting data, let U,V be the left/right scaled residuals. Coarse arrays tend to X,Y, so Z_e=Σ_l (U_il Y_jl+X_il V_jl). Conditional residual independence and centering imply cross terms between the two kinds of summand are zero. Same-kind residual terms can correlate only for common physical left row (in U·Y) or common right column (in X·V), and independence/centering of the other macroscopic side kills mismatched edges and lanes. Thus Cov(Z)=λ I_E, λ=2w (1/3) E_macro[ν²(X)] ≥ w B²/18. This remains exact even when the mask edges overlap arbitrarily; no independence of different outputs is claimed.

For any fixed output subspace S of dimension q and any cross estimator taking values in S to first order, the expected squared correction error is at least λ(E−q) u² asymptotically by orthogonally projecting onto S^⊥. In the fixed-circuit proof the contrast can be justified directly at each p (projection kills all exact first-order outputs; ordinary balanced evaluation contributes O(u²)); second moments of the bounded macro/residue features converge. Alternatively if leading estimators are arbitrary measurable functions in S, the same inequality uses just projection and no condition on how they were fitted.

The constructive coarse FMA and final rounded addition, with that alternative low-amplitude correction (^Θ=O_size(u)), contribute error relative to T−Θ+^Θ of pointwise ≤2u|T|+O_size(u²) by the same two leading rounding terms. The uniformly negligible low×low target is absorbed. If the total RMS relative to exact stored target energy sqrt(E w)/3 is ≤K u in the limit, then by Minkowski the cross-estimation error relative to the same energy is ≤(K+2)u. Combine with λ(E−q) u² to obtain (A). For b(w)→∞ this forces r_cross≥E−o(E) under the stated homogeneous separately computed correction scope. Neither the global exact rank nor an unrestricted numerical arithmetic lower follows from this argument.
