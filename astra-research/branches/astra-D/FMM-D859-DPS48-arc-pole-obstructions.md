# D859 — Gauge-invariant coordinates on the fixed-output DPS48 arc

For the D858 arc (q(t)=q_0+tq_1+t^2q_2/(1+t)), every physical (U_i(t)V_i(t)) is literally constant, not just its aggregate squared norm. The coefficient replay verifies all (48cdot16cdot5) cleared comparisons. Hence (Psi(t)) is 192 in the printed chart, and as a function of arbitrary common external polar gauges it is *the same function* as for the original tape: (U_iV_i) and (W_i) are the same before external transformations. In particular its physical-gauge lower remains 192 by the frozen DPS invariant from D847. This does not imply the same for the (Phi)-part of the variance invariant under arbitrary far gauges.

A more robust obstruction holds at the two ends of the rational chart. For a balanced set of triples ((i,j,k)) in which the multisets of first, second, third labels agree, the polynomial in the raw arrays
[
  mathcal I = prod_{(i,j,k)} operatorname{Tr}(U_iV_jW_k)
]
is invariant under common physical GL changes on all three axes and under independent per-term scalings whose product in each term is one. Physical gauges telescope inside each cyclic trace. Per-slot scalings cancel in the full product by the multiset condition. Here exact zero-based choices give
[
egin{aligned}
 mathcal I[(0,12,12),(12,28,0),(28,0,28)] &= (t+1)^{-1},\
 mathcal I[(0,31,12),(12,0,0),(31,12,31)] &= t+1.
end{aligned}
]
They are checked by multiplying the exact individual traces in the cleared numerator polynomial representation. The first blows up at (t=-1), the second at (t=infty). No t-dependent physical and reciprocal-term gauges make all factors simultaneously bounded at either pole: a polynomial in bounded arrays would remain bounded. This is stronger than failure of a fixed diagonal gauge search, and applies in real or complex norm or a formal valuation interpretation. Finite term permutations do not affect boundedness. More general nonlinear refactorizations outside these equivalences are not covered. The same invariants give a genuine coordinate distinguishing all **labeled** gauge classes at regular (t), and hence infinitely many unlabeled such classes (at most finitely many term permutations within an orbit).

Together with D858, any two-term exact refactor from a regular t is trivial up to product labeling/scaling. All pairs in each leg are nonproportional; an independent pair in all three modes gives uniqueness of a rank-2 CP decomposition (or apply the elementary Kruskal rank test (2+2+2=2r+2) at (r=2)). Thus this is a continuous family of pairwise generically inequivalent exact 48-slot isolated vertices for the two-term move graph. It gives no rank-47 scheme or general graph classification.

Exact replay: verify_D859_fixed_output_dps_poles.py and verify-D859-fixed-output-dps-poles.json, whose full polynomial coefficient arrays use original tape pins from D858.
