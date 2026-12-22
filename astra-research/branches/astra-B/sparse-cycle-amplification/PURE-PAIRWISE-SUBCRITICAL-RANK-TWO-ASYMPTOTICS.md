# The subcritical coherent rounding error has two explicit singular scales

This strengthens the certified growing-precision wrong-ulp basin 1732a566… for the same independent full-binade uniform factors, ordinary separately rounded nearest-even products, and balanced additions. Write λ=H/√w and Δ=2w/H. For the ordinary nearest-even additions or the matched policy changing only exact addition midpoint preference to odd, let E be the physical error from the exact stored matrix product. Divide its singular values by Δ√(n_A n_B).

For all sufficiently small realizable ratio values λ on the dyadic lattice, whenever n_A,n_B,w→∞ at that fixed ratio, the largest two normalized singular values are within O_N(λ^N) in limsup probability, for **every** fixed N, of

    (√(9+3λ²)+3)/8,   (√(9+3λ²)−3)/8          ordinary ties-even,
    (√(1+3λ²)+1)/8,   (√(1+3λ²)−1)/8          exact addition ties odd.

The third and all further normalized singular values are O_N(λ^N) at this scale. The statement also admits a nested limit (first physical sizes then λ→0). Along arbitrary joint λ→0,n_A,n_B,w→∞ the same approximation has an additional sampling and finite-mean term; a relative λ² second singular edge in simultaneous limits requires these finite-size terms to be negligible, as below. This is a true rank-two approximation of the **error matrix**, not exact matrix multiplication rank or a timing result. It does not claim that the error is exactly rank two or resolve the full critical singular law.

## 1. One-defect erasure accelerates the already-certified basin

Use the translated charts of 1732a566… with the selected correct or wrong even attractor at count 0. For every H sufficiently large the physical size m0=64H² enters a fixed strict basin below 1/44, uniformly on both policies, by the critical certificate. Thus all subsequent count laws K_j at sizes 2^j m0 have uniformly bounded means and a uniform centered sub-Gaussian bound: in normalized count units a size level's centered direct-error sum has sub-Gaussian norm O(√(relative size)) by disjoint-node independence, and summing the geometric estimates over levels gives O(1). The centered exact macro has independent bounded seeds and normalized variance proxy O(H²/m)≤O(1). The certified Lyapunov basin says E f(K_j) uniformly small and f(k)≥|k|/4, so the absolute mean is bounded. Consequently for absolute t larger than a fixed threshold,

    P(|K_j|>t) ≤ C exp(−c t²)

uniformly in H≥H0 and j. This uses the ideal exponent model and range [1,4] of normalized positive subtrees, not a practical underflow/overflow assumption.

A single nonzero input count k paired with an exact zero baseline, in either translated physical kink chart, changes to Q(k,0) with |Q(k,0)|≤(2/3)|k|; once its magnitude is ≤1 it is exactly erased at the next step. This is the same literal one-defect comparison as the quadratic part of the basin, which uses only direct rounding ≤1/2 upper ulp for large |k| and the even local baseline at small k. Let p_j=P(K_j≠0). Take p_j sufficiently small, and let r be the first integer for which (3/2)^(r−1)≥C_1√log(1/p_j), with C_1 large. For a block of 2^r independent starting words, at most one defect of size ≤(3/2)^(r−1) implies exact zero after r levels. Thus

    p_(j+r) ≤ (2^r choose 2) p_j² + 2^r C exp(−c (3/2)^(2(r−1)))
             ≤ p_j^(3/2),

while at intervening depths the union bound gives p_(j+u)≤2^u p_j. Here r=O(log log(1/p_j)). The initial p small enough uniformly is ensured after a fixed number of post-entry levels by the earlier geometric second-moment collapse. If a p ever equals zero the rest vanish and the following bound is trivial.

For a succession of the r-step accelerations, log(1/p) increases by at least 3/2 and their time up to any current acceleration is O((1+log log(1/p))²): number of completed steps grows at most linearly in log log(1/p), and each earlier step is bounded by the current one. At any intermediate time the crude union loss subtracts only O(log log(1/p)) from log(1/p). Hence uniformly for large j,

    p_j ≤ exp(−exp(c'√j)),    E K_j² ≤ C exp(−c'' exp(c'√j)).

The second inequality follows by Cauchy from the uniform fourth moment and rare nonzero traffic. Precise constants and sharp exponent in j are not asserted; every power of λ is beaten because λ=(1/8)2^(−j/2). At each fixed λ this estimate is uniform over sufficiently large H for the true physical tree (not a Gaussian process initialization), so it applies to any limiting physical count law and to finite matrices with those physical operands.

## 2. Exact macro gives coherent row and column directions

Let A_il=X_il/H and B_lj=Y_lj/H. Expand the exact stored-product count relative to the chosen attractor's word. Write a=E A, b=E B, u_il=A_il−a, v_lj=B_lj−b. Define

    U_i = (Hb/(2w)) Σ_l u_il,       V_j = (Ha/(2w)) Σ_l v_lj,
    W_ij = (H/(2w)) Σ_l u_il v_lj .

Its nominal constant part is the exact stored mean count relative to the attractor, tending to −3/4 for ordinary or +1/4 for odd. Thus the exact-dot error from the computed word equals the signed negative of that constant plus the row/column and residual contributions, and plus the computed deviation K_ij. The signs of the row and column contributions may be negated for the singular calculation.

The centered arrays U and V are independent across rows/columns, respectively. Their respective empirical means tend to zero and empirical variances tend to (3/64)λ², uniformly at fixed λ as both matrix dimensions grow: exact finite entry variance is λ² b² Var(A)/4 for U, similarly V, and fourth moments are O(λ⁴). Consequently the normalized operator of the constant plus U_i+V_j has two singular values tending to those of the real 2×2 block

    [[c, t],
     [t, 0]],        |c|=3/4 or 1/4,   t=√3 λ/8.

This comes from using the constant left/right vectors and the centered row/column vectors as orthogonal bases, with the empirical means and norms converging as above. Its positive singular values are (√(c²+4t²)±|c|)/2, giving the displayed formulas.

The residual W divided by √(n_A n_B) has negligible operator norm, with explicit fourth-trace bound

    E ||W/√(n_A n_B)||₂^4
        ≤ C λ⁴ (1/w + 1/n_A + 1/n_B).

Indeed the rectangle product for distinct rows i,i' and columns j,j' has nonzero expectation only when all four summation lanes coincide: centered variables for a fixed row require its two lane indices equal, and the same for each column, forcing the match. Its size is O(λ⁴/w). Repeated row/column rectangles are fewer by the corresponding inverse dimension and have bounded fourth-product scale O(λ⁴) by Hölder. This argument is purely physical and does not rely on the multi-edge critical convergence.

Finally the computed deviation matrix has expected squared Frobenius norm after the same dimension normalization equal to the one-entry E K_j². Its squared normalized Frobenius norm concentrates, since two disjoint-endpoint output entries are independent and overlap is O(1/n_A+1/n_B) with bounded fourth moments. It is smaller than every power of λ by §1. Apply singular-value perturbation to obtain the formulas and the subsequent bound. To turn the joint λ→0 second singular value into an asymptotic equivalent at scale λ² one sufficient regime is (1/w+1/n_A+1/n_B)^(1/4)=o(λ) for W, plus finite empirical centering/covariance effects o_P(λ²); for example n_A,n_B≫λ^−4 with w≫λ^−4 and H sufficiently large for the entrance cert and N_H phase. The exact mean phase differs from its limiting constant by O(1/H); its contribution to the **second** singular value is O(λ²/H) by the displayed 2×2 block, whereas for the largest singular value it need not be negligible versus all powers of λ in simultaneous limits. Keeping the exact finite mean in the block removes that obstruction.

These two explicit coherent singular scales are more informative than just the factor-three limiting largest norm in 1732a566…. The second scales as λ² and arises from shared **row and column** sample means. A model with outputs independent except for their common signed bias would miss it even qualitatively.
