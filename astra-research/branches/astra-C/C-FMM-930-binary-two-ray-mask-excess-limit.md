# C930 · A binary width-two mask cannot save two products in a two-dimensional exterior chart

Use C928 notation: $U_0$ is the span of the $2e$ classical allowed
same-lane monomials, and d is the dimension of the images of an
exact formula's dyads modulo $U_0$. For **any output graph**, over F2,
$$
  d\le 2\quad\Longrightarrow\quad R\ge 2e-1.
$$
This strengthens C928 in the two-dimensional chart. The
one-dimensional lower $R\ge2e$ still holds. In particular any
rank-14 exact binary formula for the eight-cycle (width two,
$e=8$) must have exterior dimension at least 3. This is not a
definitive rank lower bound for that tensor. The same implication
holds for the width-two graph mask of any size irrespective of
degree, connectedness or four-cycles.

## Structural strengthening of the binary core argument

Call a nonzero exterior class nontrivial if it has some member dyad
other than its canonical core $D_v^0$. (In F2 this is equivalent to
that class admitting a nonzero optional change.) In a nontrivial
class **one of its two forced-coordinate sets is confined to a
single lane**, since adding an optional row requires all forced
columns on its lane and adding an optional column requires all
forced rows on its lane. Thus the core has at most one nonzero
same-lane physical block (include in this statement all outside-mask
positions of that lane too). Moreover, if this lane block is nonzero
it **must have a nonzero exterior entry in that block**. Otherwise
each forced lane-row in the block must obtain its forced status
from a cross-lane external entry, so the forced-column set contains
a different lane. Each lane-column similarly forces the presence
of a different lane in the forced-row set, making both sets
mixed, contrary to nontriviality. This reasoning requires only the
canonical definition of 'forced' as appearing in an exterior entry.

A consequence valid for general w is the following. For any
relation among exterior images of nontrivial classes, a lane in the
resulting sum of cores with nonzero internal projection must receive
nonzero same-lane blocks from **at least two** classes in the
relation. Each nontrivial class can contribute to at most one lane.
Thus a relation supported on h classes can have nonzero core sum
in at most $\lfloor h/2\rfloor$ lanes. In particular a relation on
three nontrivial classes has lane-pure core sum, also possibly zero.
This argument uses distinct classes; two copies of the same class
cancel in F2.

## Width-two codimension count

For d≤1 C928 already applies. If d=2 there are at most three used
nonzero exterior images. If only two are used, they are independent
and C928 again supplies the stronger lower. Otherwise there are
three, with exactly one relation, their sum. As in C928, let G be
the span of internal gates, write $c=2e-\dim G$ for its sum of
lane-quotient dimensions and k for the number of external gates.
The spanning identity for the target S uses the k lane-pure deltas
(actual gate minus class core), and the one possible core relation
X. Project to each lane separately, where S has surjective image
onto the classical-mononomial quotient.

- If all three classes are nontrivial, X is lane-pure by the
  previous argument. Deltas and this possible one extra vector
  supply at most k+1 total quotient dimensions, so $c\le k+1$.
- If any class is trivial, at least one of the k deltas is zero.
  Allowing X to supply two quotient dimensions still gives
  $c\le (k-1)+2=k+1$.

Thus $R\ge2e-c+k\ge2e-1$. The argument stops here: a lane-pure
core relation can supply one dimension, and the proof does not
exclude a one-product saving in this chart.

## Controls

C929's independent array census checks the structural all-nontrivial
case directly on $C_6,C_8,C_{10}$: respectively 2,740, 54,896,
1,094,460 dependent triples of nontrivial exterior classes;
zero produce a mixed-lane sum of cores. The proof above establishes
this for all masks and sizes, not just the checked cycles.
