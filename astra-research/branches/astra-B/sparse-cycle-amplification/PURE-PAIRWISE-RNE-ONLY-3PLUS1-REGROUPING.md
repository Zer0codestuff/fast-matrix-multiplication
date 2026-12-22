# The wrong-ulp attractor can be repaired by regrouping alone

On the original full-positive-binade uniform inputs and dyadic width w, every operation in this algorithm is ordinary nearest-even at the **same precision**:
1. Put the first 3w/4 products in groups of three. Within a group evaluate RN(RN(p1+p2)+p3) from the individually rounded products. Then use an ordinary balanced tree across those w/4 group words.
2. Sum the remaining w/4 individually rounded products by the usual balanced tree.
3. Add the two outputs once in ordinary nearest-even.

This uses exactly w products and w−1 additions, as the ordinary balanced tree, with only one additional worst-case addition depth. It changes no rounding mode and requires no data-dependent test. In the growing-precision regime H→∞ but H/√w→0, it selects **9w/4−2w/H** with probability→1, the correctly rounded exact stored dot. The usual balanced ordinary tree instead selects 9w/4. The scaled exact-dot errors converge in L² to −1/4 and +3/4 respectively. This is a structure-only repair for this modeled operand family, not a generic summation optimality theorem or a measured speedup.

## 1. Three-product seeds create a favorable even chart

Write n=w/4, dyadic. For a block of n triplet groups, scale its stored output by its nominal mean-binade spacing 4n/H. Its real normalized average per group lives in [3,12], and nominal mean is 27/4 in [4,8]. The even origin for this chart is

    N_H^(3)=27H/16    (even for large power-of-two H).

Its exact normalized mean count relative to N_H^(3) is −9/8+3/(16H), since one actual exact stored-product mean is 9/4−3/(2H)+1/(4H²). Translate instead by the even word N_H^(3)−2. The mean phase is now +7/8+o(1), closer to even count 0 than to the next even. This is the intended new attracting word for the first branch. We certify it rather than arguing attraction merely from the nearest even grid point.

The interior critical law 3af968fa… extends to the fixed triplet seed tape used here. Every complete block of B groups has exactly 3B independent raw products, and the seed's centered forward perturbation is bounded O(1/H) per group. Disjoint groups are independent. Its exact group macro is the sum of those three raw products, not a higher-precision seed word. The upper complete block mean stays a fixed relative distance from both 4 and 8 in group-average units, so its physical grid is the flat doubling schedule above any large anchor except with Hoeffding-small probability. The period-even monotone staircase, large-anchor phase discrepancy, and independent-at-one-level estimate are unchanged after replacing the size count by groups and the nominal grid by 4n/H. At fixed lower sizes, the finite positive triplet tree (including the product roundings) has jointly uniform raw product phases independent of exact fixed macro grid schedule in the high-H limit, by the clipped interval proof of ff4b0fe8… §3. Therefore reflection gives zero limiting normalized fixed-size means even though the triplet group is not balanced. It is included as one bounded, disjoint seed contribution in large-scale centered estimates. Lower-size and upper-size mean bounds of faaf817d… then give the same supercritical parity washout and macro factorization, with no bias added by silently treating the seed as exact. The plateau proof and W1 critical coupling of 3af968fa… use only these properties, a fixed number of bounded independent raw products per group, and the Gaussian macro CLT. After shifting to N_H^(3)−2 the applicable critical comparator has continuous mean 7/8, variance from the exact 3n products, and ordinary parity q_*.

Choose group entrance size n0=256H². The critical Gaussian root standard deviation in this chart is sqrt(165)/768, because sd raw macro = √(3n0)σ and scale is 4n0/H. The compensated critical certification of 1732a566… §§2–4 works for this other fixed mean and positive spread: the variance correction is independent of the mean and channel offsets, all broad-stage constants apply identically. Its D=34 certified comparator starts with spread ≈2192.253 and ends with the **strict** Lyapunov upper bound below .001889 in the basin described next. The two count histograms for original full width and triplet groups are not interchangeable.

## 2. Basin with the triplet chart's larger remote upper ulp

In group-average counts relative to N_H^(3)−2 the fixed preferred word is 0, and a normalized group-average step is always the actual average of two words in [3,12] then precision-p RNE. This is literal homogeneity under dyadic scaling, not fixed-grid translation through a binade. For H≥128 all counts of magnitude ≤35 are in the single flat interior chart with even origin. The actual scalar rounding of the average in the whole range [3,12] has absolute error at most one nominal count unit (on the remote upper binade the spacing doubles).

Use an even Lipschitz-one defect weight f with f(0)=0, f(±1)=1/4, f(±2)=3/4, f(±3)=7/4. For z=|k|≥4 set f(k)=z−2 for z≤8, z−5/2 for 9≤z≤16, z−3 for z≥17, with linear interpolation across the intervening integer boundaries. No half-grid words occur in the interpolated intervals near the center. For the actual normalized operation Q,

    2 f(Q(k,0))≤f(k)−1/4 for k≠0,   f(Q(k,j))≤(f(k)+f(j))/2+4.

For the first check |k|≤35 by literal integer nearest-even; for larger |k| the result's magnitude is ≥|k|/2−1≥17, so the common tail weight z−3 leaves at least one unit of slack even in the outer binade. The second follows from the one-count error bound and 0≤|k|−f(k)≤3. A normalized radius c=E f(K)<1/68 therefore gives a fixed open basin (as in 1732a566…): p=P(K≠0)≤4c and
    
    E f(next) ≤ c−p/4+(17/4)p².

The summed p over upper levels is bounded uniformly under any fixed strict margin. Also |Q(k,0)|≤(2/3)|k| for all nonzero k, checking the small chart exactly and using |k|/2+1 for |k|≥6. On two defects |Q(k,j)|²≤2(k²+j²) (nonzero magnitudes at least one). Thus E next²≤(8/9+4p)E K². The product of those factors goes to zero geometrically with uniform basin initial bounds, as in 1732a566…. The compensated certificate at this new n0 uses the exact f above and has a substantial strict margin, so the actual count of the triplet branch attracts to 0 in L² whenever n/n0→∞. This is guaranteed by H/√w→0.

For unusually small error probabilities, the stronger upper energy proof of 7961b66d… also extends: ψ(k)=|k|−(2−φ) on |k|≥2, ψ(1)=1, and its φ contraction uses the same check in the finite interior chart. At remote t=|k|+|j|≥12 use |Q|≤t/2+1 instead of +1/2; the worst two-large-child affine margin is positive at t=12 and increasing. Cases with zero or magnitude-one mate have larger margin for t≥12. The critical entry tail is uniformly sub-Gaussian in normalized triplet counts by the same per-level centered estimate, with constants adjusted for the remote one-count bound. The single-defect erasure ≤2/3 feeds the §2 improved tail/gauge induction. Consequently the triplet branch's nonzero probability and mean square are at most exp(−c(w/H²)^log₂φ) after fixed prefactors, uniformly for large H and w/H², with no need for a matching lower rate. The ordinary branch has the original energy upper bound.

## 3. Combine the two exact words

With high probability the three-group branch returns (N_H^(3)−2)·(4n/H)=27n/4−8n/H. The remaining n=w/4 branch returns 9n/4 by the ordinary basin. Their sum is 9w/4−2w/H and is itself representable on the output binade, so the final addition is exact on this event. The correct terminal rounding converges to this word by the exact stored dot's normalized count. Away from the event the final count discrepancy is at most the sum of the two scaled branch discrepancies plus a bounded rounding displacement (which is identically zero on the successful event). The branch L² bounds therefore give the asserted exact-dot L² error at the final output.

The positive-count replay certify_pairwise_rne_only_3plus1_regrouping.py uses the same audited Gaussian initial enclosure, compensation and exact packed convolution as 1732a566… but the new mean 7/8, spread √165/768, and f. Its test E f≈.00035003, final W1 radius <.00153876 and strict total <.00188879 versus 1/68≈.01470588. This is the new critical entry certificate, not a finite-p extrapolation or a reliance on the previous odd activation strategy.
