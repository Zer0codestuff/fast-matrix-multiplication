# F607. Infinite family of natural run masks separated by one-bit lookahead

For each integer L≥2, consider square binary-indexed masked matrix multiplication where A forbids a run of L consecutive pair-symbols 00, B forbids a run of L symbols 10, and the C trace mask forbids a run of L symbols 11. The L=2 member is F606. The masks are on ordinary input/output coordinates, none redundant; every physical axis index still appears in a valid monomial (choose complementary unmarked triples at every digit). This is an infinite physical family, not a phase-label construction.

There is an exact one-bit-lookahead algorithm of asymptotic base a_L, where
     
    1 = 6 sum_{j=1}^{L−1} a_L^(−j) + 2 a_L^(−L),     6<a_L<7.

In the matched conventional binary most-significant-bit partition with **any adaptively selected full rank-seven exact 2×2 stencil or classical block stencil**, after deleting null projected factors in both algorithms, the exact optimum base b_L is strictly larger for every L. Its root identity is

    b_L^(L+1)−7 b_L^L−2 b_L²+18 b_L−10=0,     a_L<b_L<7.

This does not claim optimality of the lookahead algorithm for all L>2 or a lower bound for arbitrary masked/local stencil reranking at those larger L. For L=2 the stronger optimum has its independent F606 certificate. No claim for unrestricted sparse or dense matrix multiplication.

## 1. Adaptive lookahead upper proper to the natural support

For the common previous-run phase r=0,...,L−1 in all three legs, use at r≤L−2 the same local reindexing as F606, a=b₀ xor b₁ on all axes, keeping the suffix coordinate unchanged. Use the same exact Strassen gauge with one term whose all three factors are supported solely on algorithmic pair 00, and six terms such that every leg of each contains some nonzero pair symbol. If the physical suffix begins at the marked pair, a=00 forces the preceding physical pair also marked, increasing the prior run from r to r+1. If suffix first symbol is not marked, any preceding count is reset automatically. Thus the special term inherits common prior run r+1. In any other term, for each leg choose one supported nonzero algorithmic symbol: when physical suffix first symbol is marked this makes physical preceding symbol different, hence a reset is in the support union; when next is unmarked the reset is automatic. Since r≤L−2 no choice of the preceding symbol alone immediately exceeds the inherited bound. So each of the six terms genuinely has the unrestricted prior-run-zero suffix mask, not a swapped abstract label.

At r=L−1, use the conventional classical top partition, where each of the three marked pair symbols must be excluded. There are exactly two good digit triples (those activating no marker), each resetting all legs to r=0. Thus the independently paid recurrence has rows r<L−1 equal to (six children of state 0, one in state r+1) and the last row two state-0 children. The PF equation in the statement follows by unwinding the positive eigenvector recurrence. It has a unique positive root >1 and is irreducible. Actual length-one base handles absent lookahead directly and yields consistent positive costs. Over Q this algorithm consists solely of invertible index permutations and known exact small stencils, with O(n²) local linears and Pareto-meaningful exponent (base >4).

## 2. Matched optimum in ordinary fixed-partition dyadic full-r7/classical catalogue

For the ordinary unsheared partition, a factor with some unmarked top support symbol returns its leg to prior run zero; solely marked support increases that leg's run by one or is killed if already saturated. From F589's complete de Groote orbit support list, no full rank7 or classical term has more than one marked leg, so reachable conventional states have either all runs zero or a unique leg with run r≥1. All such states are physically meaningful masks, not arbitrary future algorithm flags. The three leg choices are symmetric up to coordinate flips/transposes.

Let v₀=1, v_r common weights for a sole run r. The chosen policy uses the symmetric projected Strassen stencil S from F589 in all unsaturated states and classical in saturated states. Its eigenvector equations read

    b v₀=4v₀+3v₁;
    b v_r=4v₀+2v₁+v_(r+1)       for 1≤r<L−1;
    b v_(L−1)=2v₀+4v₁.

At unsaturated states no top blocks of any operand are forbidden. All 1,196 full gauge support patterns have the root-row distribution proved in F589: the S row [4,1,1,1] or variants obtained by replacing some marked slots by an unmarked slot. The marked children go to r+1 if the same leg was marked, or to run 1 on that leg otherwise. If every marked child weight ≤1, all other rank7 rows cost at least S. The classical row [2,2,2,2] is no cheaper than S because the sum of the three marked child weights is >2. At a saturated state the projected matrix rows are exactly the corresponding F589 single-marker rows; their future nonzero runs are all fresh run 1. Classical [two zero and four fresh] is then cheapest when v₁≤1, by the explicit finite row list from F589. This proves an entrywise lower Bellman inequality once the weight claims are checked.

Substitute v₁=(b−4)/3 and solve the backwards recurrence for higher ages, starting from last v=(2+4v₁)/b. The equality for v₁ becomes the polynomial displayed above. At a=a_L the lookahead equation is equivalent to a^(L+1)−7a^L+4a+2=0; subtracting it from the conventional polynomial at a gives −2(a−1)(a−6)<0. The conventional polynomial is +18 at 7. Hence a root b exists strictly between a and 7 (and is the only one there by the positive-eigenvector characterization). At this root v₁<1 and v_(L−1)=(4b−10)/(3b)>7/9. Backwards recurrence monotonically increases from v_(L−1) toward the hypothetical equilibrium (2b+4)/(3(b−1))>1, and its maximum for r≥1 is exactly v₁. So all marked weights lie in (7/9,1), justifying both comparisons above. The matrix of this chosen policy is irreducible (all positive run ages accessible and can return to zero), so its eigenvalue is exactly b. For an arbitrary adaptive choice of the stipulated standard dyadic rules, the same positive weight gives the lower; matched chosen phase policy attains it.

The gaps tend to zero in this family (the supports approach dense as runs become more permissive), but remain strict. From the two displayed polynomials, 7−a_L ~30/7^L and 7−b_L ~18/7^L, so b_L−a_L ~12/7^L. For this asymptotic use convergence of both roots to 7, with (7−root) exponentially small (both≥6), so (root/7)^L→1. This is scope-appropriate: no contradiction to the rank-seven uniqueness theorem for unrestricted 2×2 MM.

## 3. Exact recurrence tests

F607_verify_run_mask_family.py checks a_L and b_L by rational brackets for L=2..16, checks the **exact** integer transition recurrence of both policies and limiting numerical ratios as illustrations, and verifies that the boolean support transitions from the same rational Strassen/classical stencils are those used in the theorem for L=2..5 and every reachable state. The proof for all L is analytic above and uses F589's exhaustive full-gauge support atlas for all alternative stencil rows. This provides a natural scalable family rather than only one sparse mask choice.
