# F200 — Reciprocal lift / shared terminal bank audit (B)

Checked only the requested delta from F198, treating the published 24-position quotient tiles as provided input and not re-proving the group/coset step (assigned to C). **Positive audit.**

For nonzero a,c with a≠c, leaf line (a,b) and terminal point (a,b) have the same two labels but live in the two different vertex sets; they are nonincident because the discrepancy is a². The center line (c,b−ac) passes through the terminal since ca+(b−ac)=b. Its intersection with the leaf has x=ac/(c−a), nonzero and distinct from a, and if A=a⁻¹,C=c⁻¹ then x⁻¹=A−C. Thus path-order quotient outputs are (A,A−C),(C,A−C),(C,A), with the first output at the leaf intercept b and the other two at center intercept b−ac. The three inverse pencils are unique: b is literally the first intercept or the center intercept plus ac for each of the other two. Every fixed quotient edge therefore expands to q distinct outputs and different quotient edges cannot collide.

For fixed leaf (a,b), the remote column **always** accesses B at the point labelled (a,b), never the point (a,b−ac); the latter intercept is part of the center row only. Thus in the free ordered tape both terminal corrections depend on the exact same input data for every center c in that bank. The H0/H1 fanout has no overlapping requested destinations under the disjoint quotient path assumption; none needs circuits across quotient edges or reordering ring multiplication.

Assuming the quotient path frequency recorded by B and audited separately by C, there are q(q−1) nonempty banks when q≥9, each with (q−3)/3 paths, and q(4q−3) fallback outputs. The independent physical audit consumed B's given quotient tiles, then verified nonedge/intersection and the forward/inverse intercept for every emitted case; it matched the complete physical partitions through q=81 and counted the entire quotient and bank ledger at q=243. In particular:
- q=27: 702 banks ×8 paths, 2,835 fallback, 35,154 products;
- q=81: 6,480 banks ×26 paths, 26,001 fallback, 907,362 products;
- q=243: 58,806 banks ×80 paths, 235,467 fallback, 24,110,946 products.

The derived count is q(q−1)(q−3)·5/3 + 2q(q−1) + 2q(4q−3) = (5q³+10q²)/3−3q. Compared with the pinned exact same-mask cost, the saving is indeed q(q−1)(q−18)/6. At q=3 there are no active banks and the actual fallback is 54, not the h≥2 formula 66; the statement has the correct h≥2 domain and the fixture reports both.

Replay only under audit-B-shared-path/replay_reciprocal_lift_only.py and its result JSON. No changes were made to B's files or to the repository.
