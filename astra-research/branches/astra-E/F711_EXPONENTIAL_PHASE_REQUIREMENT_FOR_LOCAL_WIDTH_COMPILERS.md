# F711. Exponential phase-state lower bound for narrow APA width compilers

Private corollary conditional only on the proof of F710 (pending independent audit) and on the explicit local architecture assumptions of F704/F705. No general complexity lower or exponent claim.

For a=b=k, let P_k be the product of primes k<ell<2k−1. For a finite-palette fixed-window border algorithm with common k×k L and t columns, use as before the overlap graph with central charge w−(2k−1). If arbitrarily long valid interior tapes have cost at most (2k−1)t+O(1) with bounded-support endpoints:
- a critical zero-charge cycle exists;
- each zero-charge cycle length is divisible by P_k, by circular folding and F710;
- every recurrent SCC of the critical graph (edges on zero-charge cycles) therefore has graph period divisible by P_k and at least P_k vertices.
Indeed shortest-path reweighting shows every critical edge has reduced charge zero. This applies to globally chosen nonperiodic tapes through the same finite state set, not just fixed periodic schedules.

So a finite local controller needs exp((1+o(1))k) critical states, equivalently at least (1+o(1))k/ln 2 bits to name the states there. If the local alphabet has at most poly(k) symbols and the overlap memory is r symbols, at most |alphabet|^r controller states exist; then r=Ω(k/log k). More generally r log |alphabet|≥log P_k. This only rules out architectures that try to keep the width slope at the ordinary Koszul bound 2k−1 with O(1) in width. The O(1) and the permitted stencil may depend on k.

The F704 rational-ramp model does not have a finite alphabet, but F710 in characteristics different from the chosen ell still folds its P-cell after reduction modulo a sufficiently large good chi distinct from ell. Thus each prime in the interval divides P itself. One simultaneous choice of chi can avoid the entire finite interval. A slope-saturating fixed-window rational ramp with bounded Laurent exponent support cannot avoid the exponential phase period by making coefficients depend rationally on position or length. Length-dependent/unbounded jets, genuinely nonlocal routing and nonrational dependence are outside the statement.
