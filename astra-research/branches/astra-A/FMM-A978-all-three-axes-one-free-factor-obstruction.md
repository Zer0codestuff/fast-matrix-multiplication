# Exact one-free-factor obstruction extends to all three axes

This extends A973 from the middle axis to each of all three physical axes in the same eight A675/A849 five-helper packets. If an exact 18-product decomposition exists for any one residual, **each** mode must contain at least two products whose factor direction is absent from that mode's original line inventory. They may be the same products across modes. Nothing about unrestricted rank 18 of the packet, or global rank 312, follows.

For each mode, native multiplicities are unrestricted, the possible outside product is arbitrary, and the proof is over Q and C. A971 gives 718 support/rank witnesses and 1,910 saturated-slice OR clauses across all 24 charts, with no speculative blocks. A972's two e=1 runs recompute every contraction rank and every contradictory row/column intersection exactly, using the physical slots directly. A978's independent C++ monotone-capacity checker proves infeasibility in all 24 charts, visiting 720,216 branch states in total; its input is corresponding native masks, ranks and clause indices, and its result is in the A978 summary log. It does not import Z3. Its branch at an unmet lower bound enumerates all minimum additions; for an unmet disjunction one of its lower bounds must first be met. This covers all feasible descendants by monotonicity. A973's earlier Python e1-axis02 replay hit its finite deadline after ten charts; the C++ replay is complete.

Replay:
```sh
clang++ -O3 -std=c++17 fmm_a978_hybrid_cover_verify.cpp -o tmp/fmm_a978_hybrid_cover_verify
tmp/fmm_a978_hybrid_cover_verify < FMM-A978-hybrid-cover-verifier-input.txt
```
For the independently checked matrix geometry, see A972's e0-axis02-e1-axis1 and e1-axis02 replay results. In those tables 'proved: false' for an e=1 chart only means that its *linear rows alone* are too weak; the overlap OR clauses were replayed but solved by A978.
