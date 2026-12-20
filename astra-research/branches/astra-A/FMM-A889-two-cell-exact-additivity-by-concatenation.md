# A889: two rank-15 cells cannot save any product

A direct sum of k copies of ⟨3,2,3⟩ has rank at least that of ⟨3,2,3k⟩.
Indeed map every input X_b (a 3×2 matrix) to the same X, concatenate the
independent 2×3 matrices Y_b horizontally, and bijectively reshape the
k output blocks likewise. Equivalently map the basis e_(b,i,s)→e_(i,s)
in the X mode and (b,s,j)→(s,3b+j), (b,i,j)→(i,3b+j) in the other two
modes. This is a linear restriction (not a degeneration) over any
field, so rank cannot increase. The transposed construction identifies
the other six-dimensional input instead. The accompanying Python
replay checks both maps entrywise; no coefficient multiplicity arises.

Theorem 1 of Yang, https://arxiv.org/html/2609.14393v3, gives the
arbitrary-field lower bound ceil((24m+2)/5) for ⟨3,2,m⟩. At m=6 this
is 30, equal to the sum of the two known 15-term ranks. Consequently all
ten native A884 pairs are *globally* rank 30 over Q as isolated local
tensors, and no search for a pair-only 30→29 (in any gauge or with any
exterior dyads) can succeed. This supersedes the scoped A885 pair
barrier; A885 still applies to larger binary partitions.

At k=3 the same bound is 44, while 45 is constructive. Thus the first
plausible cell-only reduction is 45→44 for three cells. This establishes
neither existence nor impossibility. For three genuinely direct modal
summands, each of the three cuts (one cell versus the other pair) is
a 15+30 split of known exact ranks. By A885 every proposed 44 scheme
needs off-diagonal dimension at least 3 and at least three doubly
diagonal-support atoms for **each** mode in **each** cut. Three-way
directness must be checked separately: pairwise intersections alone
do not imply it. Helpers outside the cells, greater cell unions, and
any other rank-312 algorithm for ⟨7,7,9⟩ are not excluded.
