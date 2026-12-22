# F305 — Near-exact Frobenius kernel constant for the F303 Strassen macro

**Main result.** For the same explicit two-level classical Strassen macro of F303, the true nonnegative absolute tensor kernel has trilinear injective norm whose **per-level** base \(\beta\) is rigorously bracketed by
\[
 4.894320748 < \beta < 4.894320750 .
\]
This certifies the tensor-kernel quantity on both sides, not merely a safe upper. By the F304 nonnegative tensor multiplicativity and F303 actual hierarchical rounding bound,
\[
 \|\widehat C-AB\|_F
 \le 1.165\,\gamma_{5L+1}\,(4.894320750)^L\|A\|_F\|B\|_F
\]
for the constant-state repetition of that macro, with its usual one-level odd tail, real relative-error arithmetic, \((5L+1)u<1\), and no overflow/underflow. This keeps \(7^L\) scalar products, the same addition circuit, and the same max-entry-output upper from F303. It does **not** make a lower claim on any actual rounding error, require adverse rounding to achieve the tensor norm, or prove that this macro is the best among logically allowed Strassen recursions.

The new upper combines **D814's symmetry reduction** for the F303 macro with a signed rectangle certificate, strengthening the nonnegative full-Gram certificate in F304. The lower is an exact rational rank-one contraction witness.

## 1. Exact reduction of the 16-by-16-by-16 kernel to its 8-cube even sector

For the F303 absolute kernel \(E[x,i,j]\), let \(P\) permute the coordinate \(i\) to \(i\mathbin{\mathrm{xor}}5\) in each of the three tensorised physical modes. Exact replay verifies \(E\) invariant under \(P\otimes P\otimes P\). Use orthonormal even and odd bases \((e_i\pm e_{i\mathbin{\mathrm{xor}}5})/\sqrt2\) indexed by the eight representatives \(i<i\mathbin{\mathrm{xor}}5\). Only sectors with an even number of minus signs survive. Each sector is an integer 8-cube \(B_\sigma\) divided by \(\sqrt2\); invariance gives its entries as the four signed terms at one output representative, summing over the other two orbit coordinates. The even \(+++\) block is nonnegative.

For completeness the D814 reduction has the following proof. If the norm of the even block is \(t_0\) and each of the other three surviving blocks has injective norm at most \(t_0/2\), split an arbitrary unit vector in each mode into plus and minus parts. For positive ratios \(x,y,z\) of their minus to plus norms, the absolute trilinear contraction is at most \(t_0\) times
\[
 \frac{1+(xy+xz+yz)/2}{\sqrt{(1+x^2)(1+y^2)(1+z^2)}}\le1 .
\]
For the inequality, expand the squares: the degree-two part of the denominator square exceeds the cross term by \(\sum x^2-\sum xy\ge0\), and the degree-four part exceeds \((xy+xz+yz)^2/4\) by Cauchy–Schwarz on the three pairwise products. The degree-six term is nonnegative. Vanishing plus norms follow by continuity. Since testing even vectors achieves \(t_0\), the full norm equals \(t_0\).

Exact 8-by-8 flattening Gram positive-definiteness certificates in the replay bound each of the three mixed blocks by \(10\). The rank-one lower witness below has even-block norm \(>20\), so the condition is verified with margin. This is a true norm equality across the parity decomposition, not an assumption that all maximizers are even.

## 2. A signed 64-by-64 Gram certificate and a matching rank-one witness

Use the integer even block \(B_0=\sqrt2\,E_{+++}\) and flatten it with output as rows to form its 64-by-64 Gram \(G\). For each unordered pair of distinct rows \(i<i'\) and columns \(j<j'\) in the two input legs, write \(A=((i,j),(i',j'))\) and \(B=((i,j'),(i',j))\) for the rectangle's diagonals. As in F304, on every separable real vector \(a\otimes b\) the terms for these two Gram entries have the same monomial. Consequently replacing them by **any signed rational pairs** conserving \(G_A+G_B\) preserves the same quadratic form on \(a\otimes b\). Equal-row/column entries remain unchanged. The resulting symmetric \(H\) need not be entrywise nonnegative and may have negative eigenvalues.

A numerical smooth top-eigenvalue optimizer suggests rational allocations with denominator \(2^{20}\). The stored allocations include all 784 rectangles, and the replay counts signed entries (so this is not a Collatz certificate in disguise). It verifies exact rectangle conservation and symmetry. Put \(c=4.894320750\) as an exact decimal rational. The **integer-scaled** matrix
\[
 2c^4 I-H
\]
has 64 strictly positive leading principal pivots by fraction-free Bareiss, so \(H\prec 2c^4 I\). Because the Gram was formed from \(\sqrt2\,E_{+++}\), the upper for the original kernel norm is \(c^2\) per macro. The approximate optimization is not trusted by the proof and no eigenvalue rounding tolerances enter the certificate.

For the other side, the replay lists three fixed positive integer vectors of length eight. Evaluating \(B_0\) at their product and dividing by the product of their Euclidean norms and by \(\sqrt2\), the **square** is an exact rational. It is strictly above \(4.894320748^4\), giving the displayed lower bound on \(\beta=\sqrt{\|E\|_\sigma}\). These vectors are a deterministic exact witness, not a local maximizer assumption. The interval width \(2\cdot10^{-9}\) pertains to the coefficient kernel norm, not to the total error prefactor.

## 3. Forward stability scope and replay

F304 proves multiplicativity of the **original nonnegative trilinear kernel** under grouped Kronecker products, by slicing each input vector and using the other tensor's bound slice by slice. There is no assumption that the *signed replacement Gram* retains its separable quadratic after taking Kronecker products on entangled across-level test inputs. Apply multiplicativity to the result of the single macro certificate, and use the F304 one-level tail \(<5.700734\); the odd overhead is \(<1.165\). D814's separate exact one-level spectral reduction may refine that prefactor, but it is unnecessary here. The exact rounded-addition bound \(\gamma_{5L+1}\) and all arithmetic counts are F303's unchanged implementation, not derived from this abstract tensor norm alone.

`f305-replay/check_tight_even_gram.py` independently reconstructs the exact signed macro (4096 Brent), the XOR symmetries, the data of the even and odd sectors, all signed Gram constraints in `signed_even_allocations.tsv`, the 64 strict rational positive pivots and both numerical inequalities. Each of the 3 mixed sectors has its own 8 exact pivots. The chosen upper is not compared to other macros, norm conventions, search families, or hardware. Attribution: D814 supplied the even-sector reduction, while F303/F304 supplied the macro, error model, multiplicativity, and Gram mechanism. No publication.
