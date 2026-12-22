# F198 — Independent targeted audit of B's shared-error path packing

Read SHARED-ERROR-PATH-PACKING-THEOREM.md and checked the pinned isolated-cycle baseline. **No gap found** in the ordered five-product primitive, its terminal correction bank, the three affine edge bijections, output non-overlap, or the resulting count. I did not redo the cap-set flat sampling/round bound, by assignment.

## Exact over noncommuting entries

Expansion in the free ordered-word algebra Z⟨a,b,c,d,u,v,w,x⟩ gives:
- P0+P1+P3 = au + bv + bw − bx;
- P3+P4 = cu + dv;
- P0+P2+P4 = cw + dx − aw + bw.

There are exactly 48 possible ordered coefficients (four A entries times four B entries times three destinations); all verified independently. Subtract H0=b(w−x) only at L and add H1=(a−b)w only at R. All factors remain linear, all monomials have A on the left and B on the right, and no coefficient requires division or moving a data letter across another. Hence the identities are valid over any associative unital data ring, including when -1=1. The input coefficient list stays ternary because each path's two rows, and its two columns, are distinct. Within one bank the correction products depend only on the ordered leaf-row and remote-column indices; each destination is a unique output edge, so combined fanout does not produce a ±2 coefficient. If implementing the schedule separately per round, identical correction banks can be paid twice (the stated bound), or fused as an optional improvement.

## The three inverses, and exact non-overlap

Fix a nonzero s,t with nu=st and [s],[t],[s+t] distinct nonzero. The two incidence lines are (alpha,beta) and (alpha+s,beta+nu−s alpha); the first point has abscissa alpha−t and the remote point has abscissa alpha. Substitution verifies both required common incidences and the leaf-remote nonedge (difference nu). The respective abscissa-minus-slope values are −t, −s−t, −s. For edge 1 the routing on the line pair is the identity. For edges 2 and 3 the routing is the same affine bijection on line pairs:
    (A,B)=(alpha+s, beta+nu−s alpha);
    (alpha,beta)=(A−s, B−nu+s(A−s)).
Given the output line and its unsymmetrized type, the point is unique. Thus each one of the three position routes fills its specific q² outputs once, and the negative choice (−s,−t) fills the other three distinct sign types once. For a selected unordered root-class pair, choose one concrete s as the representative, then use s and −s; do not instantiate both choices s and t because they would cover the same six types differently. Different packed triples have disjoint signed types even when nu differs, proving non-overlap across all leaves, rounds and banks.

The product ledger 10Nq²+2Tq²+2(q³−6Nq²) follows: two paths per six-cycle, N cycles per q² leaves, at most q² shared pairs of correction products per chargeable nu-round, and every uncovered incidence gets its own two ordinary products. The pinned control really packs (q³−q²)/6 cycles and leaves q² incidences, giving 11q³/6+q²/6; the claimed asymptotic fraction 1/11 follows if the separate round bound is invoked. My replay uses a deliberately different simple deterministic greedy order, so its counts are not comparisons to B's optimized schedules.

The deterministic conflict prerequisite also checks: at fixed nu, pair coordinates form an involution matching, and equal third signed coordinates imply identical unordered root classes via the quadratic with given product and sum up to sign. Each triple can conflict with at most three others. No claim about max packing, dense matrix multiplication, the exponent, actual runtime or priority.

Independent replay under audit-B-shared-path/replay_ordered_path_and_affine_inverse.py: 48 free ordered coefficients, 1,376,352 affine output inverses over independently implemented F9/F27, plus exact full routed/unrouted partitions for q=3,9,27. All local, no writes to B or the repository.
