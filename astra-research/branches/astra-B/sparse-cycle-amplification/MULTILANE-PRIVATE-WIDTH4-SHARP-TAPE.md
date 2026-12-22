# Sharp signed width-four private matching tape from graph edges

**Exact construction, scope restricted to the private matching tape.**
Let k disjoint desired row–column diagonals have contracted width 4.
Let \(n\ge2\) be least with \(\binom n2\ge k\). There is a tape over
every associative unital data ring using \(k+n+1\) private/shared
ordered products, with signed-ternary input factors, signed-ternary
routing, and signed-ternary corrections **only** on crossed physical
pairs. The bank of these corrections still needs to be billed.
Over every field of characteristic two the previous general
[compound bound](MULTILANE-PRIVATE-EXTERIOR-CORRECTION.md)
gives \(\binom{r-k}{2}\ge k+2\), so the construction is sharp
at \(k=\binom n2\) or \(\binom n2-1\), and is otherwise within one
private gate of that bound. The leading surplus is
\(\sqrt{2k}+O(1)\), rather than the \(\sqrt{6k}\)-scale
Steiner triple bound from treating three endpoint lanes symmetrically.
No full masked-unrestricted rank, dense exponent, addition/runtime
claim, or priority claim. All products keep every A factor before B.

## 1. Exact signed factors

Label the positions j by k distinct unordered pairs \(E_j\)
on n vertices; at j, the two vertices label lanes 1 and 2 in
some fixed order \(\ell_j(v)\). Let lane 3 be the common
lane and lane 4 private. Pay one shared gate per vertex v: for
each j incident to v include \(+A_{j,\ell_j(v)}\) and
\(+B_{j,\ell_j(v)}\) in its left/right sums; otherwise
include \(-A_{j,3}\) and \(+B_{j,3}\). Pay one global shared
gate F with factors \(\sum A_{j,3}\) and \(\sum B_{j,3}\).

For output i add its two vertex gates and F. Additionally pay
its private gate with the following summands at j:
- j=i: \(+A_{i,4},+B_{i,4}\);
- \(j\ne i\) and \(E_j\cap E_i=\{v\}\):
  \(-A_{j,\ell_j(v)},+B_{j,\ell_j(v)}\);
- \(E_j\cap E_i=\varnothing\):
  \(+A_{j,3},+B_{j,3}\).

On diagonal i the three shared products give the first three
lanes and the private gate gives the fourth. Any other diagonal
with one overlap receives its endpoint contribution and no net
common lane (+F and the negative nonincident vertex cancel);
the private gate cancels its endpoint. A disjoint diagonal
receives only −lane3 from the shared part and +lane3
from the private. This proves the claimed output modulo crosses.

For crossed pairs j,h at a fixed output i, classify each endpoint
as i itself, disjoint, overlaps endpoint a, or overlaps endpoint b.
If neither equals i, opposite overlap endpoints give four distinct
signed monomials, and **every other pair type cancels entirely**:
- disjoint/disjoint: common-lane coefficients \(1-1-1+1=0\);
- one overlap and one disjoint: the nonincident common-lane column
  or row cancels with F and the endpoint monomial cancels with the
  chosen private sign, in each order;
- same overlap: endpoint/private cancel and other vertex/F cancel.
If one equals i, the four products have distinct lane labels
on that side (including its private lane), so their coefficients
are ±1. The negative of each surviving cross monomial is the
bank correction. This list checks signedness, not only diagonal
correctness. A local repetition across outputs uses the same
literal ordered input pair regardless of the correcting sign.

The targeted difference vs old Steiner triples is that nonincident
vertices intentionally write into the *same* common lane with the
opposite sign. One F gate supplies its positive offset, so pair
intersection one yields 0 in that lane, and pair intersection zero
leaves exactly one rank-one common-lane error to cancel.

## 2. Wider signedness trade (separate integer-weight consequence)

Let q be a label prime power, and use distinct affine lines in
\(\mathbb F_q^a\) (\(a\ge2\)) as position labels, with contracted
width \(q+2\). Each line's q points index q endpoint lanes.
Pay a shared gate for every ambient point and one global F gate
on the common lane \(q+1\). For each j, quotient the ambient
space by its direction, center the zero coset at line j, and select
one nonzero coset from every 1-dimensional projective direction
of that quotient. Call the union of selected cosets \(U_j\).
A shared point gate v has at j the \(+,+\) endpoint if it is
incident, the \(-,+\) common lane if \(v\in U_j\), and 0 otherwise.
Output i adds its q point gates and F. For j=i this supplies
the first q+1 lanes, and the private gate adds lane q+2.
For an intersecting j≠i, precisely **one** point of i other than
the intersection is in \(U_j\): i projects to a 1D direction and
goes through all q quotient points. Its contribution cancels F.
Thus there is exactly its shared endpoint monomial, priced away
by the private factor (−,+). For a disjoint j the shared
diagonal contribution is \((1-|L_i\cap U_j|)\) in the common
lane and nowhere else, so the private factor may insert
\((|L_i\cap U_j|-1,+)\) there. This is an integer linear scaling,
possibly not signed ternary (even q=3 may need 2).

At full \(k=q^a(q^a-1)/(q(q-1))\) lines, this uses \(k+q^a+1\)
gates, surplus \(\sqrt{q(q-1)k}+O(1)\); subsets use the same
tape. For q=3 it gives width five with surplus
\(\sqrt{6k}+O(1)\) on the full sizes, over every data ring with
bounded integer coefficients. The geometry is the elementary
affine line incidence design, not an assertion of a new block design.
Only q=2 has the independently verified signed all-coefficient
statement of §1. Adding only common fixed feature coordinates
to the width-four edge design cannot give width five with a
single private slot per position: moving between adjacent edge
labels changes only two rank-one shared terms, so one rank-one
off-diagonal value implies own shared rank at most three.

## 3. Replay

Run `python3 replay_multilane_private_width4_sharp_tape.py`. The finite
dictionary checker exhausts 1,910,848 ordered coefficients and
196 integer matrix outputs; it verifies every ordered coefficient
on several width-four edge layouts (complete, path/truncated and
random subsets), compares the exact residual support to its lane
classification, and verifies all integer M2 data outputs after
explicit bank correction. The width-five affine-line extension
is checked separately with arbitrary integer correction weights.
No publication.

