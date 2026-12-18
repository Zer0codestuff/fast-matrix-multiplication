# E26: an exact hidden deformation of the 24-product edge scheme

Use the 13-variable abstract edge model in E25. Its d27 concrete tensor and every integer d>=8 packet are isomorphic to that model on the factor supports: the three 13x13 retraction minors are
    -1/4, -2(m+5)(m+6)/(m+4)^3, +1/4,
so all are regular and nonzero for m=d-6>=2.

The full Jacobian of the 24-product decomposition at the pinned form has 936 columns and rank at least 851 (exact modular certificate). All gauges and all elementary shared-factor pair flips give 84 independent tangent directions. A missing 85th direction has a simple exact integration. In the four core cycles only, perform
    u -> u - a S,  p -> p + a S,  U -> U - a s,  P -> P + a s.
Do not alter other occurrences, e.g. k/L outer cycles. The tensor variation is
    a * [Cyc(s,S,D) - Cyc(s,D,S)] = 0
because D=s-S. Hence the full tangent dimension at the pinned 24-term decomposition is exactly 85, and the added direction is genuinely nonlinear in the sense of lying outside the span of elementary flips and gauges, although this particular curve is linear in a.

At any generic nonzero a, there are exactly six disjoint sharing pairs (two per physical mode, shared s or S) and all their two-parameter constant-matrix flips commute across the six pairs. The relative coefficients between member terms can use any GL2 factorization of their matrix. These flips are independent of the 48 gauge variations. The hidden a direction varies the common-factor block sums and is independent of gauges and those flips. Exact Jacobian at each tested nonzero rational a has rank at least 875, so at those points the rank is exactly 875 and tangent dimension 61. The hidden parameter together with these six GL2 off-diagonal freedoms and gauges gives the expected smooth local branch there. The exact possible new collision roots of all affine columns were solved; the only nonpermanent root is a=0, and a=0 restores original shared-factor pairs rather than a two-factor merge.

The identified generic branch does not admit a rank drop by degeneration of any one individual term to zero. The 12 outer terms stay invariant. Each of the six independently split pairs has rank-two fixed-factor matrix at every finite a and also a rank-two leading coefficient as a goes to infinity. E.g. the shared-s block is, up to orientation,
    t ⊗ (u-aS) + (p+aS) ⊗ n.
Its finite rank 2 follows because t and n are independent special variables and u-aS and p+aS are nonzero base variables; its leading rank 2 follows from t,S,n independence. The shared-S block has the same argument with T=n+D,N=t+D and s. A vanishing term in a two-product expression would force that two-product matrix, or its normalized leading limit, to have rank at most one. Other rank-24 fibre branches through the singular original point and ungraded rank 23 remain open.

Exact finite d27 exploration applying this hidden deformation independently to all 210 unordered edges (2,520 varying terms) found no immediate proportional-pair gain in the searched shared-axis/pencil candidates. This does not exclude subsequent moves or simultaneous structured couplings with other classes. No direct or one-exact-flip W-state border-rank gain was found in the complete d27 E20 collision graph (1,580 both-flipped-term candidates and 6,018 one-flipped-term candidates). The large matrix multiplication rank stays unchanged.

Reproduction: edge_pair_tangent_geometry.py; edge_pair_hidden_exact_deformation.py; scout_hidden_edge_deformation_merges.py; scout_border_W_packets_complete.py; corresponding JSON artifacts.
