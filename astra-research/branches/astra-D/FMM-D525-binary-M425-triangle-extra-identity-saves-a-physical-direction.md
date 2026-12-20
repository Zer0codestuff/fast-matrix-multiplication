# A genuine bad-triangle identity lowers the cleaned coordinate-space cap by one

Use D524 notation. K_bad has dim m, K_orth dim k, and their identity dimensions are r_b,r_o respectively. Write C=∩ X_i for the actual orthogonal physical common subspace (dim r_o). If
  r_b > m−k+r_o,
then the cleaned physical E-cap in D524 improves by **one**:
  dim E ≤ k−r_o + 2(m−k) + 3(q−m) − 1.

Proof. Each actual bad wrong syndrome lies in one of the three coordinate planes. Within each plane subtract its linear canonical lift from each actual projected mixed/orthogonal lift; the discrepancy lies in tr(K_bad), since the two possible linear sections differ by trace. Zero total wrong then requires a sum of one vector from each actual plane span. As in D286 this is a triangle of the form (0,f,g),(e,0,g),(e,f,0), and its canonical lift sum is I⊗e up to a trace correction. Since dim tr(K_bad)≤m−k and the orthogonal identities physically span C, the strict r_b bound guarantees at least one such triangle with e outside tr(K_bad)+C. Its three syndrome vectors must be nonzero distinct, spanning a two-dimensional W⊂K_bad: a zero side would make e zero or a trace of another side.

Put t=dim(W∩K_orth).
- t=0: choose two W directions as part of the additional basis of K_bad over K_orth. Their joint physical coordinate space is contained in span(e,f,g) of dimension≤3, rather than the ordinary allowance of four for two additional mixed directions. Extend the rest by actual mixed syndromes as in D524.
- t=1: a nonzero trace-zero member of W has its two nonzero coordinates equal. Thus among e,f,g two are equal; their entire physical span is at most two and already at least one nonzero direction belongs to the orthogonal physical coordinate span. Adding one W vector costs at most one new direction rather than two.
- t=2: all sides are trace-zero, forcing e=f=g. If the orthogonal coordinate space attained its D524 cap k−r_o, the X_i/C would sum directly: their summed dimensions are k−2r_o and their physical sum has exactly that dimension. In that quotient, any orthogonal-span wrong vector with its i-th coordinate zero requires its other two equal-coordinate directions to lie in X_i/C, by comparing the other two independent color components. Since the W triangle lies in the orthogonal span, e+C lies in all three X_i/C and hence is zero. This contradicts e∉tr(K_bad)+C. Therefore in this case the orthogonal cap itself drops by at least one.

All coordinates are eventually lifted by literal bad/high tags generating the *same* E; the abstract triangle basis need not itself have rank-one representatives. Only its proven dimension bound is used.

Apply this strictly when the lower bound rbmin from D524 already exceeds m−k+r_o. The exact integer replay binary425_D525_canonical_triangle_savings_census.py and adjacent log dramatically narrow canonical hypothetical d21 from 13 original families (7 after D524) to four: (18,0,7,7), (18,1,5,8), (20,0,3,9),(20,1,1,10). In particular (19,0,5,8), (18,2,3,9), and (16,3,5,8) no longer survive the cleaned-stripe cap. d20 retains precisely the same three known families. This is purely a general structural strengthening, not a proof of d≥21 or d≥22.
