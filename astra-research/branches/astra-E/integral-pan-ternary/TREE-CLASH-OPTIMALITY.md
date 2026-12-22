# Minimum collision count in the same-sign-class-clean chart family

Let w comprise h+1 positive and h negative unit weights. Suppose E
(d×2h) and P (2h×d) are ternary, have w^T E=0 and P w=0, and
P diag(w) E=I. Say a pair of rows of E clashes if some column has
two equal nonzero signs on that pair. Assume no clashing pair is
within a weight class (this is precisely the clean condition that
keeps the repeated-pair ternary ledger unchanged). Then at least
h+1 distinct positive–negative pairs clash. Our three tree charts
attain this individually. This kills the whole route of merely
reducing the mixed edge count by another clean chart, not only
their tree subfamily.

Proof. Each column has at most one +1 and one −1 inside each
weight class. Since the column is weighted-balanced, its
unweighted sum on the negative class equals that on the positive
class. The common sum is in {−1,0,+1}. A column with nonzero
common sum is necessarily ±(e_p+e_m) for a positive label p and a
negative label m. The associated mixed pair is a clash, and cannot
recur among such columns because E has independent columns.

From the weighted chart identities, E P = diag(w) − 11^T:
E P diag(w) is projection onto w^⊥ along the all-ones vector,
using Σw=1. Fix any negative coordinate j and sum column j of this
matrix over all negative rows. Its value is −(h+1).
Alternatively it is the sum, over nonzero-common-sum columns e
of E, of (negative-class sum of E_e)·P_ej. Each summand is an
integer of magnitude at most one. At least h+1 different
nonzero-sum columns are thus required, and their mixed clashes
are distinct. QED.

The unrestricted problem allowing within-class clashes is not
settled here; those clashes also change which repeated coefficients
need splitting, so they cannot be priced by the clean formula.
An exhaustive integer scout (now redundant) checked this clean
statement for h=2 and h=3, with 235 and 258,204 balanced candidate
bases after capping mixed edges at 2 or 3. No unit basis with a
ternary dual passed.

## Equality classification

If exactly h+1 mixed pairs clash, normalize the h+1 bridge columns to
have both signs +1. The negative row-sum identity saturates at every
negative argument j, so each matching dual row is −1 at **every**
negative label. It is −1 at all but one positive label, where it is
zero (positive coordinates sum −h). Biorthogonality of bridges
forces its unique zero to be its own positive endpoint, and the bridges
therefore use all positive labels exactly once. For any remaining
balanced E-column, pairing with the bridge row at p is exactly its
coefficient at p; it vanishes. Hence all remaining h−1 columns are
supported on negative labels, with precisely one +1 and one −1.
Independence gives the incidence basis of a negative-label tree.
Consequently every optimal clean chart is of the negative-spine/tree
plus positive leaves type; non-path trees are allowed. Its negative
vertex has at most two positive attachments: orient each full tree
edge toward its balanced component. The number of incoming edges
at a vertex v is 1−w_v, since the non-balanced opposite cut
components each have weight one. Thus each negative vertex has just
two incoming edges altogether, bounding its number of attached
positive leaves. In particular every mix-edge paired product
count must respect this degree-two constraint.
