# D1212 — independent audit of B's sparse periodic RNE repair, sections 2–3

Audited revision a4fad2f797a17f853ae61a14c719f0a50b4a2ce5831513b9d405b58126a8451f.
**Pass for §§2–3, conditional on the punctured entrance and phase diagram
invoked in §1.** I did not redo §1, the 28 replays or the numerical laws.

1. For the original ensemble, the per-product mean is
   (3/2 − 1/(2H))², so exact full-root phase is −3/4 in the limit.
   For K = 2H, removing one lane per period subtracts 9/16,
   giving −21/16. Its closest even is −2. The restored branch
   adds 9/16 in full-root upper ulp units, leaving −23/16
   strictly in the −1 cell, margin 1/16 at −3/2. For K = 4H
   the main phase −33/32 is still in the −2 basin, but the
   restored phase −55/32 rounds to −2. Main basin alone is
   insufficient, as asserted.
2. Let n = w/K be the one-class side size. If n ≤ m₀ = a H²,
   the deterministic side error divided by Δ = 2w/H is bounded
   by a constant times (1+log H)/K, so no relation such as
   log w = o(H) is required. If n > m₀, center at the original even
   baseline and clamp upward/downward at fixed even ±J. The
   conditional premise of uniform second moment at m₀ suffices:
   f has at most linear growth, and the defect first moments of
   max(X,J)−J and min(X,−J)+J are bounded by E[X²]/J.
   Choose J once to enter the W1 even basins uniformly. Their
   second-moment estimates propagate to all remaining levels;
   pointwise monotonicity of the physical RNE average couples
   the actual law between the two chart laws, hence retains its
   own uniform count second moment about the original baseline.
   Side and exact side count therefore differ by O_L²(1/K) in
   full-root units. The argument never assumes an odd phase
   has an even one-word attractor.
3. The total addition count is (w−w/K−1)+(w/K−1)+1=w−1,
   with all w products used exactly once. A nearest-even tree
   using precisely w=2^d distinct iid products, depth at most d,
   must be full perfectly balanced; changing leaf order
   cannot change the joint law of its output and the exact sum.
   The final router raises max depth by at most one. For fixed
   q classes, summing q balanced substreams and combining their
   words uses exactly qw/K−1 side additions; total depth of
   that side remains at most d eventually because K≫q.
   Altered ancestry is bounded by the union of q paths per
   period below K, plus O(w/K) upper nodes and side nodes.
4. If nearest exact count k is odd and a is in (k−1/2,k+1/2),
   every restored phase ρ in (1/2,3/2) satisfies
   a−ρ in (k−2,k). Hence nearest even is k−1,
   while k−1+ρ lies the required final cell. The lower
   architecture phase budget is exactly ρ>1/2 (at equality
   midpoint rounds to the even word), giving threshold
   q/C>4/9 as μ tends to 9/4. The tunable product population
   selects the endpoint with the correct sign and probability
   Θ(1/H) unless the target already agrees to this order.
   Conditional product mixture retains its spectral gap by
   triangle inequality. These are architecture/ensemble
   claims, not arbitrary positively stored computations.
