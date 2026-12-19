# The exact limit of deriving componentwise accuracy from diagonal scaling
     
Power-of-two row and column equilibration can turn a normwise bound into a bound relative to each output's own input row and column. It does **not** in general turn this latter guarantee into full componentwise accuracy against |A||B|. The exact best loss of that implication under all diagonal scalings is computable by difference constraints; even dense 2×2 examples give unbounded loss.

## Optimum over all diagonal gauges

Let a,b be the nonnegative entry magnitudes and S=ab. For an inner scaling D=diag(d_j) with d_j>0, the row/column Max-norm product at (i,k) is

    H_ik(D) = max_j(a_ij d_j) max_l(b_lk/d_l).

Outside row and column factors cancel from H/S when the output is unscaled. For positive S entries, the worst amplification is Γ(D)=max H_ik(D)/S_ik. Write x_j=log₂ d_j and define edges l→j with weight

    β_lj = max over i,k with S_ik>0 and a_ij b_lk>0
                log₂(a_ij b_lk / S_ik).

Discard a nonexistent edge. The condition Γ(D)≤2^λ is exactly the system

    x_j − x_l ≤ λ − β_lj    for every edge.

Summing around each directed cycle C gives λ≥mean_C β. The converse follows by adding a source with zero edge to every vertex and using shortest-path distances with lengths λ−β; a directed negative cycle is exactly a violated cycle mean. In particular with any nonzero positive product there is a self-edge, so the greatest mean is finite and attained at a (possibly singleton) simple cycle. This proves

    log₂ min_D Γ(D) = maximum directed cycle mean of β.

Rounding every optimal x_j to a nearest integer increases every x_j−x_l by at most one, so power-of-two scales come within a factor two of the best real scales. If S_ik=0 but both the relevant input row and column have at least one nonzero entry, H_ik(D)>0 for every D. No implication of the structural zero is then possible from the row/column guarantee itself; an actual algorithm may still detect or preserve that zero.

## Dense 2×2 obstruction and an exact rational replay

Up to swapping the columns of the second factor, this is [Ballard et al. (2016), Example 24](https://www.osti.gov/servlets/purl/1356986). The calculation here optimizes over all gauges for the stated proxy, not just the scalers considered in their example. For 0<z≤1, take

    a = [[1,z],[z,1]],   b = [[z,1],[1,z]].

The two diagonal entries of S are 2z. The cross-products in H_11 and H_22 give respective factors at least (d_1/d_2)/(2z) and (d_2/d_1)/(2z). Their geometric mean is 1/(2z). Choosing d_1=d_2 attains this bound, since the offdiagonal entries of S are 1+z²≥2z. Thus every diagonal choice incurs loss at least 1/(2z), despite full support and the freedom to choose D adaptively from the inputs.

For dyadic z=2^−L, the best loss is exactly 2^{L−1}. The replay checks this at L=1…96 using rational arithmetic; for L≥1 it verifies the two opposing edge inequalities and equality at D=I. This is a sharp limit on **a proof or error-control strategy that only supplies the row/column-scale bound**. It is not a claim that every scaled arithmetic implementation necessarily incurs this actual error. The max-plus reduction in the main packet is the barrier that applies irrespective of strategy.
