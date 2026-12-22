# The half-transfer tape may use the exact nominal constant stride 9H/4

An optional schedule variant of PURE-PAIRWISE-RNE-HALF-TRANSFER-PHASE-BLIND-DOT.md. Instead of the growing dyadic period and q≈4C/9 positions, use one transfer every **K=9H/4** slots in the donor half, placing it into the corresponding receiver slot. K is an integer for sufficiently large dyadic H. This is the exact nominal density for opposite half-ulp phase shifts, improves the deterministic layout error from O(H^−1/2) to O(1/H) at fixed critical scale, and requires no rounding of a quota. It keeps all exact counts and the literal final exact join, with no side tree. The main note's dyadic periodic construction is sufficient for all its conclusions; below is the needed **heterogeneous upper basin** if choosing the non-dyadic stride.

## 1. Uniform count and entrance across arbitrary starts

Every length-m nominal interval contains m/K+O(1) marks with count error at most one, regardless of its start. At m≍H² its actual raw phase before rounding is therefore a∓q_m μ_H H/(2m) with

    q_m μ_H H/(2m) = 2μ_H/9 + O(H/m) = 1/2 + O(1/H)

for the explicit fixed-a input families with μ_H=9/4+O(1/H). At a retained critical frontier m/2^D the same uniform o(1) holds for each **fixed** D. Exact raw variance changes by only O(1/H+1/m). The independent leaves in different subtrees thus give asymptotically identical frontier parameters, despite their literally different mask offsets. The phase gap, moment bound and fixed-small-size touched fraction used in §2 of the main note all hold uniformly across these offsets. For an anchor of b slots at least b−O(b/H+1) active products survive, and normalized aggregate bias charges O(j/H+j/b) of any fixed nominal j-size direct errors for irregular subtrees.

The large-scale absolute W1 entrance argument applies with these uniform bounds and with potentially **different child laws**. In the retained upper transfer use independent near-optimal W1 child couplings. Change the child wires one at a time; the exact expectation of signed monotone difference has factor ≤(1+C|φ_mate(1/4)|)/2, by the modulo-four mean identity. With both changes the parent W1 is ≤(1+C max_mate|φ|) times the worst child W1. The high-digit estimates are uniform over all mask offsets, and their sum over broad dyadic stages remains bounded (the same geometric spread sum). The fixed number of narrow top levels costs the usual constant. This is the only uniform change needed in the Gaussian coupling. In particular at a fixed outside critical block size chosen by the phase proof, the approaches to the desired flat-model Lyapunov radius are uniform over all offsets (a violating sequence of offsets would still satisfy the same anchor estimates and hence the same two-limit entrance).

## 2. A heterogeneous strict even basin

Uniform entrance lets all terminal blocks start in the **same chosen even chart** of the considered half, but their error laws need not coincide. Use the same piecewise f and outer-ulp estimate as in b63ba51e… §2. For independent child error words define M_i=E f(K_i), p_i=P(K_i≠0); note p_i≤4M_i. The literal same-precision Q inequalities give

    M_parent ≤ (M_1+M_2)/2 − (p_1+p_2)/8 + (17/4) p_1 p_2.

Indeed on a singleton defect use 2f(Q(k,0))≤f(k)−1/4 and on two defects use f(Q(k,l))≤(f(k)+f(l))/2+4. If all entrance M_i≤1/500, all p_i≤.008 and the negative linear part dominates (p_1p_2≤.004(p_1+p_2)). The same radius is inherited by every node. The exact squared-distance bound analogously gives

    max upper-level E K² ≤ (8/9+4·.008) max previous-level E K².

For singleton defect |Q(k,0)|≤(2/3)|k|; for two defects |Q(k,l)|²≤2(k²+l²); independence of disjoint slots suffices. Thus the supremum L² decays geometrically without identical distributions or a martingale argument. For every fixed nonodd adjusted phase choose sufficiently far into its limiting Gaussian basin to make the strict radius 1/500; the two canonical finite certificates already meet it. This supplies the physical exit for arbitrary offsets under the non-dyadic schedule. No new asymptotically sharpened tail law is required.

The original tree count, only-order-of-slots claim, formally exact dot, known receiver paired-seed bias control and exact final join are unchanged. The variant is not required for the phase-blind result itself, and no new finite-phase uniformity at thresholds follows from the smaller deterministic shift error.
