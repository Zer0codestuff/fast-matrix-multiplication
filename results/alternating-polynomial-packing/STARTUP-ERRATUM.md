# Erratum: the alternating packing's startup factor does not disappear

The original note claimed a self-improving boundary recurrence starting at its equation (5). This step is unsupported. The preliminary O((log n)^(3/4)(log log n)^(3/4)) overhead in equation (4), the exact common quadratic inequality, and the O(c^-2) fixed-arity exponent slack are unchanged. The stronger power (sqrt(10)-1)/3 and its corresponding seed exponent are withdrawn.

## Where the proof fails

The cost of the central chain has a separate factor `(x_k+y_k−1)^(6d)`, where x_k and y_k are its final polynomial lengths. Replacing the outer and innermost ordinary matrix multiplication tapes by faster exact boundary tapes improves those tapes' rank counts only. It does not change the final coefficient lengths or eliminate the interpolation factor. The proved upper estimate `x_k+y_k−1 ≤ C c lambda^k` still leaves an additive O(d log c) startup term in the logarithm. Thus the two boundaries do not by themselves give the old equation (5). Even a warmup that reduces this term to O(d) does not make it O((d log c)^theta) for theta<1.

## An exact optimum for variable-arity startup in the effort-count model

Here is an additional check that changing only the length schedule cannot simply drop all order-d startup effort. This concerns the per-direction packing counts and **separate terminal evaluation** of the published construction, not the unrestricted rank of its terminal coefficient tensor or of ordinary matrix multiplication.

A legal y-update replaces (x,y) by (x,y+t), with integer c,t≥1 and `ct≥x+2y−1`. Its optimistic one-direction lane ratio is `1+2/c`: this is the availability ratio before discarding or rounding any list. Put A=x+2y−1. Then

    1+2/c ≤ (A+2t)/A = ∏_(j=0)^(t−1) (A+2j+2)/(A+2j).

The right side is achievable by unit updates with the corresponding c=A+2j. The same applies to an x-update. So with no bound on the number of steps, unit steps maximize the product.

For two adjacent unit updates in opposite coordinates, put A=2x+y−1 and B=x+2y−1. The ratio of (x-then-y) to (y-then-x) products is

    f(A)/f(B),    f(z)=(z+1)(z+2)/(z(z+3))=1+2/(z(z+3)).

Since f decreases, it is at least as good to increment the smaller coordinate first. At any point where both coordinates still have an unfinished quota, bring the next increment of the smaller coordinate left across the intervening increments of the larger one. Each exchange stays in the region where the smaller coordinate is no larger. This gives an optimal schedule that stays balanced until one coordinate reaches its quota and then extends only the other. In particular, from (1,1) to (n,n) the maximum product is

    P_n = ∏_(m=1)^(n−1) ((3m+1)(3m+2))/((3m−1)3m).

For unequal endpoints 1≤x≤y it is `P_x (x+2y−1)/(3x−1)`, since the remaining factors telescope. For fixed x the normalized effort ratio below is nondecreasing in y≥x: differentiate its natural logarithm, obtaining `3(y−x+1)/((x+y−1)(x+2y−1))>0`.

With the same tensor-power count d in each half-step as in [Pass v2, Lemma 3.2 and §4](https://arxiv.org/html/2610.28627v2), the optimistic per-axis size gain is at most `P_n^(2d)` at (n,n). Multiplying the logarithm of the gain by 9/4 does not pay the full prescribed `(2n−1)^(6d)` terminal effort. Indeed

    P_n ∼ K n^(4/3),      K = 9/(2 Gamma(1/3)),
    6 log(2n−1) − (9/2) log P_n → 6 log 2 − (9/2) log K = 1.8249277...

The first equivalent follows from the gamma-ratio asymptotic, or by writing the two factors as (m+1/3)/(m−1/3) and (m+2/3)/m and using Stirling. Positivity is not dependent on a numerical approximation: the ratio `(2n−1)^6/P_n^(9/2)` is increasing for n≥1. Raising successive ratios to the power 2/3 reduces this to the polynomial inequality

    (2m+1)^4*((3m−1)3m)^3 > (2m−1)^4*((3m+1)(3m+2))^3

for integer m≥1. Their difference has strictly positive coefficients after substitution m=u+1; the independent integer replay multiplies the polynomials and checks that fact. Already at n=2 the ratio is larger than 3. If x=1 and y>1 the optimal ratio is y^(3/2)≥2^(3/2), using the displayed separate evaluation bound, not the intrinsic tensor rank at that special shape.

This obstruction is to the stated accounting strategy. A different startup shape, an oblique terminal computation using fewer products, or a different exact separator could lead to another quantitative upper bound. None is claimed here.
