# F149 — exact two-block precision rule for F147's gauge obstruction

The F147 anisotropic neighborhood can be enlarged again. The 16 originally fractional simple tensors may still each change by any integral ambient error. Among the 32 originally integral tensors, choose up to two from **each** of the two fixed blocks of 16 indices; those chosen may change by any ambient multiple of 2, and only the other anchors require multiples of 4. In all 13 rational reference formulas the same ordered partition applies. First block (0-based):

`0,1,4,13,20,23,25,26,28,29,30,32,41,44,45,46`.

Second block: the other 16 of the 32 original integral indices. There are exactly `C(16,2)^2=14,400` maximal four-anchor choices. Any family of perturbed simple tensors obeying one of these choices retains **exactly 16** nonintegral terms under homothetic physical gauges and **at least 28, attained by the elementary shift**, under all other physical gauges over Q₂. No exact-decomposition hypothesis is needed to apply this obstruction.

Proof and strength. A mixed incompatibility can only be used in the guaranteed-error certificate when its integral endpoint has the stricter precision. Thus the same cross-only graph of F147 is intersected with the selected precise-anchor set. For each distinct union `m` of forbidden-anchor sets of a fractional subset, let `k` be the largest size of a fractional subset achieving this `m`. The list is computed by exact union-neighborhood dynamic programming (4 distinct unions in each adjacent-pair mode, 70 in the separating-pair mode). Each common invariant-subspace mask `q` restricts the integral anchors under that gauge pair. If `S` is the relaxed-anchor set, the necessary number of terms allowed by these certificates is bounded by the maximum of `k+|q\(m\S)|`. Requiring that every scenario stay at most 20 is equivalent to the integer upper inequalities

`|S∩m∩q| ≤ 20 − k − |q| + |m∩q|`.

Retain only effective inequalities and keep the smallest bound for each mask: 6,426 masks on every reference formula. An independent checker confirms that every inequality follows from “at most two from each block,” by maximizing its left side separately in each block. Conversely every one of the `2 C(16,3)=1120` within-block triples violates a certified inequality. This is a complete characterization of which precision patterns **this graph/subspace certificate** verifies, not a claim that perturbed integral completions exist when a pattern violates it. A separate exact monotone subset enumeration independently finds the same 14,400 maximal patterns and excludes all size-five relaxed sets. The one-leg proof and sharp elementary attaining gauge still work because all anchor errors remain divisible by 2.

Replay in `class-seeds/arbitrary-single`: `strassen_nested_anisotropic_gap_ball_minimum_anchors_input.py`, `..._minimum_anchors.cpp`, `..._minimum_anchors_partition_verify.py` and matching `..._m0` files. No global rank claim.
