# A1756 — Six width-13 reciprocal cores are exact rank 13

The next six literal reciprocal two-plus subtotals (rotations of dimension 10×8×8) have ordinary rank exactly 13 over the algebraic closure of Q. A replay verifies five compatible rank-one contractions and an exact quotient rank ≥8 in each. This is a lower bound for each specified subtotal with the rest of the 153-product tape frozen, not a general six-square bound.

The same simultaneous reservation lemma as A1742 applies. A1755 rebuilds every physical coordinate tensor, checks the literal contraction identity for each chosen pin, independence within each mode, and both directions of annihilation between pins held in different modes. In an arbitrary width≤12 formula, reserve these five terms. For each of them choose one of its *fixed paired factors* (not the free one), as recorded. Quotient all three modes by the spans of the selected factors. Every reservation now vanishes regardless of its free factor, so the resulting literal tensor would have rank at most seven. No upper constraints on the possible free factors are introduced.

The quotient format, up to rotation, is 5×7×4. Its degree-one Koszul flattening, taking the exterior factor in dimension five, has exact rank 29 in all six cases. A single rank-one tensor contributes at most four, whereas seven products could contribute only 28. A1754 finds the choices via bounded search, and A1755 independently constructs the wedge operator and computes the ranks over Q. Thus the original tensor has rank≥13, which the given formula realizes.

The smallest remaining literal candidates from the broader A1743 pilot begin at width 17; rank-153 remains the full exact construction. A1744's final rational saturation catalogue supersedes the earlier unfinished intermediate coverage counts. None of these local results implies full rank at least 153.

Independent A1755 replay SHA-256 `ba177cebfcd35bd55fc79c3c66bb55f1e6494ba807c25d869850cdd554eaf5ca`.
