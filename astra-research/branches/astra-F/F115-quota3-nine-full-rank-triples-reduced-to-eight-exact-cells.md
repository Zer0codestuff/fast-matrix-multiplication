# F115 — a remaining tripled class cannot be a sum of two occupied labels

Scope: arbitrary independently gauged binary nested Strassen², q=3,k=9, full coefficient rank six. By F112/F114, if any class has a triple, the only remaining footprint possibilities are indices 7539, 8216 and 8237 (270 physical footprint selections); m≥4 occupied classes. Each candidate triple's two within-class incidence covariants are independent.

Let t be a tripled class. If occupied x,y satisfy x+y=t, pick any exterior dyads S,T of the latter two classes, and a triple representative P. Then P+S+T lies in W. Also S,T cannot share either pair factor: an elementary flip would give a fourth dyad in t unless it could cancel/merge, in which case k would decrease. Both are excluded. Hence S+T has rank exactly two. The bridge word P+S+T has a singleton coordinate in each of two classes distinct from t, hence its incidence must fall outside the span of the two triple corrections.

The exact F82 atlas leaves 36 literal triple endpoint records at each of the three geometries, 18 distinct anchors in total. For these nonzero-relaxed anchors, the complete normalized rank-three anchor atlas gives 26,280 matrices; completion/reconciliation passed for all 18. Check the rank-two correction cases with the full F77 rank-two atlas filtered by row/column perturbation, and recover all three ordered-up-to-swap splits of every rank-two bridge endpoint matrix. The exact leaf-gauge compatibility test, excluding actual native endpoints, gives **zero** eligible bridge covariants outside the two-dimensional triple span in all 108 trials. No budget or heuristic rejection is used in this exclusion.

Thus t is not the sum of any two occupied labels. Of the six other nonzero Fano labels, translation by t pairs them into three pairs; at most one label in each pair can be occupied. Therefore **m=4**. At the three geometry representatives the overall reduction leaves only **eight cells**:
- (7539,34), (7539,43), (7539,45);
- (8216,43), (8216,45);
- (8237,34), (8237,43), (8237,45).

Code 34 has occupancy (3,3,2,1) and four affine-cap labels; code 45 has (3,2,2,2) and four affine-cap labels. Code 43 has (3,2,2,2) with the three doubled labels forming a line, and the tripled label outside its span.

All eight cells force all 36 left/right factor distinctness inequalities. In both cap cases any two different labels sum to an absent one. Choose a flip replacing a point from a nonsingleton class whose removal leaves a triple elsewhere: always possible for code 34 (there are two triples), and choose from a doubled class for code 45. It creates five classes while keeping a triple, impossible. In code 43 the same reasoning applies to a triple-endpoint/double-endpoint pair by replacing the latter. For two distinct doubled labels their sum is the third doubled class; the flip would create a new triple on the line while retaining the original triple, contrary to the just-proved no-bridge theorem. Equal labels are already covered by minimum exterior count.

Replay in `class-seeds/arbitrary-single/`: `strassen_nested_quota3_nine_d6_triple_core_{anchors,high_anchors,bridge}_m0.*`, `strassen_nested_quota3_nine_d6_triple_core_bridge.cpp`, and `*_triple_core_live_m0.json`. Full exact native-XOR and independent graph closure of these eight cells are next; no claim that every triple, every k9 case, or any integral rank48 result is resolved.
