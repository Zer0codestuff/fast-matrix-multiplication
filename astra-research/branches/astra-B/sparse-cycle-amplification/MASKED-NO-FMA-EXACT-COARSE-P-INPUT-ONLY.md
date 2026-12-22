# Simpler all-p unfused upper: only the input scalings depend on p

Local simplification to the constructive half-grid two-call theorem a00f7f3…. Assume the pinned fixed-gap polynomial **all-wire** magnitude/path certificate a4efaba2… for the affine substrate. Then compensation, TwoSum, Dekker, and a special output-owned private implementation are all unnecessary for the no-FMA variant. This is separate from the fixed-coefficients FMA upper, which genuinely uses fused compensated operations.

## Statement

On the same pinned Q=q^950 family, E=Q³ and 2w≤Q^(1/285000), for p≥C log₂ Q and bounded stored real inputs, there is an exactly specified no-FMA p-bit algorithm using 2E+o(E) paired products and O(E) arithmetic and satisfying the pointwise
```
        |computed_e−exact_e(stored)| ≤ u |exact_e(stored)| + Q^C u^(3/2).
```
Only O(Q²w)=o(E) input-setup operations use p-dependent constants (coarse input split and the two inner-leg scaling calls). Every bulk pregate, product, decoder and final addition simply runs a fixed integral circuit or one standard p-bit operation. The p-dependent constants and the exponent-range/operation-count assumptions are essential. This statement remains conditional on the independent audit of the pinned all-wire path bound; it does not claim physical formats at arbitrary Q.

## Entire coarse tape exact

Choose b=O(log Q) so that **every exact intermediate magnitude on bounded [-1,1] inputs in the original width-w integral tape**, including each scalar-constant wire and each linear pregate or decoder subwire, is <2^(b−2); include explicit operand coefficients in the bound. The fixed-gap source certificate bounds these by Q^C. Set k=floor(p/2) and G=2^(b−k); pick the same large interior-binade R so RN_p(R+x) rounds x to G, then subtract R exactly. Thus X_H,Y_H are p-bit grid G multiples in [-1,1], and X_L=X_p−X_H, Y_L=Y_p−Y_H are computed exactly with uniformly O(G) magnitude. This uses p-dependent R once at each input. Divisibility of ±1 by G for sufficiently large p preserves the bounded box.

Now evaluate the **entire** width-w coarse tape normally at p:
- All pregate wires have integral linear maps. Exact work on the G-grid stays on that grid, including multiplication by any fixed integer c. Every such exact value has integer coordinate |wire/G|<2^(k−2), so it is exactly representable and all real p RN operations in those pregates return it.
- Every variable-paired product lies on G²-grid and is exactly representable (product of two ≤k-bit significands, or direct G² coordinate). The integer decoder sums/scales remain G²-grid. Every exact intermediate there has |wire/G²|<2^(2k−b−2)≤2^p by the same all-wire bound, hence **decoder evaluation is also exact**. Inputs from constants were chosen representable at p, and integer scalar multiplications respect the grid; no implicit rational division is allowed (the pinned theorem is integral over arbitrary rings).
- The argument is inductive over actual arithmetic wires: it uses the magnitude of all reference exact operations, not just simplified final output coefficients. It remains valid for cancellations and highly unbalanced nominal wire magnitudes. No added compensation or special leading private data instruction is used.

Thus T_w(X_H,Y_H) is returned as an exact p-bit stored value at each selected output despite the thin circuit's original conditioning.

## One ordinary balanced cross call and final output rounding

Exactly as in the earlier half-grid construction use A=[2^ℓ X_L | 2^(−ℓ) X_p] and B=[2^(−ℓ)Y_H ; 2^ℓ Y_L] with ℓ=floor(p/4). Inputs are O(Q^C u^(1/4)), exact exponent shifts. Their exact width-2w selected product equals T(X_L,Y_H)+T(X_p,Y_L), i.e. *all* omitted pieces including low×low. Ordinary rounded evaluation of that width-2w circuit has absolute error O(Q^C u^(3/2)) by homogeneity and the pinned polynomial norm bound. Add it once at p to the exact coarse output. The absolute final rounding bound is u|T_e|+O(Q^C u^(3/2)), yielding the result. There is no operation on high components hidden in correction; one coarse tape plus one cross tape gives the two leading E budgets.

The pure no-FMA entropy lower for fixed dyadic coefficients is therefore sensitive even to a p-dependent preprocessing of just the O(Q²w) data entries, despite a fixed integral structure for all E bulk outputs. If the norm certificate were unavailable, each fixed member still has finite all-wire reference bounds so the precision-first version with size-dependent b and threshold remains. This construction needs neither physical fused multiplication nor any change to the user's underlying sparse operator.
