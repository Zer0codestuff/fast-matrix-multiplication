# A1409 — Exact rank of the physical nine-packet two-plus core

A1375 physically executes the two plus starts and subsequent exact shared-factor bridges up to nine packets. Its active core consists of the 17 original slots [0,3,7,10,12,31,34,45,67,92,95,102,105,128,131,146,149]. A1403 isolates the unchanged outside terms from the 155-product tape and verifies the active identity. A1403 extracts five scalar blocks separated in two factor modes and leaves the explicit 6×8×10 residual. A1404 replays the legitimate deletion-by-projection construction for both the original and the physical tapes: the original gives a 12-product residual, and the 155-product physical tape gives 14 products in the same residual. No smaller residual is being claimed.

## Quadratic cap on rank-two differences

In the orientation with ten slice coefficients, the slice space S of 6×8 matrices is 10-dimensional. The exact minor certificate A1409 verifies:
- every rank-one slice has x₂=x₃=x₄=x₅=0, since their squares are linear combinations of the 2×2 minors;
- every rank-at-most-two slice satisfies both x₂³−x₂x₅²=0 and x₃x₅(x₂−x₅)=0, as certified by linear combinations of the 3×3 minors.

Consequently any rank-at-most-two slice satisfies q=x₃(x₂−x₅)=0: this follows from the second equation if x₅≠0 and from the first otherwise. Let N be the six-dimensional coordinate kernel of (x₂,x₃,x₄,x₅), which contains every rank-one line of S. The nonzero quadratic q descends to S/N.

A trial length-11 decomposition would span S in its paired-factor dyads, within a space E of dimension ≤11. If E=S, all dyads lie in N, contradiction. Otherwise normalize each exterior dyad to the same nonzero class of E/S. Their pairwise differences have rank at most two and belong to S, hence satisfy q modulo N. Differences from any fixed exterior dyad must span S/N (native dyads are in N). But if q(v_i)=q(v_j)=q(v_i−v_j)=0 for all such differences, polarization also gives zero mixed coefficients and q vanishes on their whole span. This contradicts that q is nonzero on the 4-dimensional S/N. Thus the residual rank is exactly 12 (over Q and C, and the displayed geometric obstruction also works in any field where the verified slice dimension and projection assertions hold). The five scalar charges restore exact rank 17 for this physical active core.

This rules out an improvement by arbitrary rational or complex recompression of the current nine-packet active core only. It does not show that the full 129-packet abstract envelope is reachable physically. In A1410 all 16 next abstract contact directions failed the bounded preparation check; none is declared unreachable in a longer trajectory. The exact rank lower bound here uses no numerical result. A1406’s numerical rank-11 pilot did not find an exact witness.
