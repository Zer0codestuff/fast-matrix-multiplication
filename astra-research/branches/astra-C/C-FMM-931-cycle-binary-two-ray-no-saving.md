# C931 · No saving up to exterior dimension two for binary width-two degree-two masks

For every simple C4-free bipartite graph of maximum degree at most two,
in width two over **F2**, any exact formula saving even one product
from the classical $2e$ needs exterior dimension at least 3 relative
to the classical lane-diagonal span $U_0$ of C928. This sharpens the
two-ray bound C930 for paths/cycles and applies to all their sizes.
It does not settle any new cycle's unrestricted exact rank or exclude
any number of exterior rays beyond dimension two.

The two new arguments are (a) positivity-free routing parity across
the three binary exterior classes forces them to include two pure
cross-lane classes, and (b) the quotient by internal dyads is a
connected-component parity space in degree two, which obstructs the
only remaining core configuration.

## Setup at equality if a saving existed

Use C928/C930 notation. In a hypothetical formula with
$R<2e$ and external dimension at most two, by C928 the used
exterior classes must be exactly the three nonzero rays of F2².
Let k be the number of external gates and let $G=G_A\oplus G_B$
be the span of internal dyads, split by lane. Put
$c=\dim(U_0/G)$ and write the two lane quotients as V,W.
The target space $\bar S\subseteq V\oplus W$ projects onto each
lane quotient. In particular any nonzero linear functional
annihilating $\bar S$ has **nonzero restriction to both lanes**.
The common dependence of the three exterior rays is their sum, so
any gate combination landing in $U_0$ has the same parity of
selected external gates on each of the three classes.

By C930, $c\le k+1$ and $R\ge2e-c+k$; an actual saving forces
$c=k+1$, every dimension estimate involved to be sharp, and
$R=2e-1$. Denote by $X$ the sum of the three canonical cores.
For each external gate take its lane-pure difference $\delta$
from its canonical core, and project it to $V\oplus W$.
Here X also denotes its image in this quotient.

## Three nontrivial classes are impossible

Suppose first that every ray class is nontrivial (has some gate
distinct from its core). C930 says X is lane-pure. Equality in the
codimension estimate implies the k projected $\delta$'s together
with X **form a basis** of $V\oplus W$. Write $q_X$ for the X
coordinate in this basis and $h_r$ for the sum of coordinates of
the $\delta$'s of class r. Every target vector in $\bar S$
annihilates each $h_r+q_X$, since for a surviving gate combination
the three exterior class parities are all the coefficient of X.

By the two surjections, on the lane not containing X each $h_r$
has a nonzero restriction, so every class has a chosen delta on
that lane. On the lane containing X, if two different classes
had no chosen delta, their two annihilating equations would
restrict identically there to $q_X$, and their nonzero sum
would be pure on the other lane. This is impossible. Thus at
least two classes admit deltas in **both** lanes.

A ray permitting both-lane deltas has forced row and column
supports confined to two opposite lanes: optional rows need a
single forced column lane, optional columns a single opposite
forced row lane, as in C928. Its entire canonical core is a pure
cross-lane matrix. If two such rays are in the same cross-block,
their sum ray is also pure in that block and its canonical core
has no same-lane part either. Then X=0, contradiction. If they
are in different cross-blocks, their sum ray has both cross-blocks
nonzero. Its forced row and column supports are both mixed, so
the third class has no optional coordinate and is trivial,
contradicting this case.

## The only remaining core triangle and the degree-two obstruction

At most one class is trivial, from equality in C930. If exactly
one class is trivial, its zero delta forces equality only when
both projected lane components $X_A,X_B$ of X are nonzero and
when the remaining $k-1$ projected deltas together with
$X_A,X_B$ form a basis, with the expected lane split. Let
$q_A,q_B$ be the coordinates of the two X components. For the
two nontrivial classes the annihilating linear equations on
$\bar S$ are
$$
      q_A=q_B,\qquad h_1=q_A,\qquad h_2=q_A ,
$$
since the coefficient of the core relation is common to both
lanes and to both chosen-class parities. Each of these h classes
must have deltas in both lanes: use $h_r+q_A$ to check its
lane-B restriction and $h_r+q_B$ for lane A. Thus the
two nontrivial rays are pure cross cores in opposite orientations
(same orientation would give X=0).

Write these as $a_A\otimes b_B$ and $a_B\otimes b_A$.
The trivial core must be
$(a_A+a_B)\otimes(b_A+b_B)$, since its two cross-blocks
are exactly the two given binary rank-one dyads. Its same-lane
parts $M_A=a_A\otimes b_A,\ M_B=a_B\otimes b_B$ are
allowed in $U_0$ (their exterior coordinates must be zero).
These are the two lane components of X.

In lane A, the first nontrivial class's possible deltas are
$a_A\otimes z$ with new allowed columns z, and the second's
are $z'\otimes b_A$ with new allowed rows. Their projected
choices each must exceed the line of $M_A$ because the
deltas and $X_A=[M_A]$ are independent. If $a_A$ had
two or more row vertices, C4-freeness would allow only one
common column, already the support of $b_A$; no independent
new column vector would be possible. Likewise $b_A$ must
be supported on just one column. Thus $M_A$ is the
coordinate monomial at one physical edge $e_A$.
Likewise $M_B$ is one edge $e_B$ on lane B.

At maximum degree two, each of the row and column neighbors
of $e_A$ is unique when it exists. Thus each nontrivial
class can supply **at most one** projected independent
lane-A delta (its relevant neighbor monomial, possibly plus
$M_A$), given that $X_A$ is already in the basis. Equality
forces exactly one per class, so $\dim V=3$: the images of
the three monomials $e_A$ and its two physical neighbors
are independent. The same holds for $W$ relative to $e_B$.
There are precisely four nonzero delta basis vectors here
and the two core component vectors.

Finally, every binary same-lane rank-one dyad inside $U_0$
in a C4-free degree-two graph is an individual edge unit or
the sum of two edge units sharing a vertex. Quotienting by
their selected internal span identifies some pairs of coordinate
units and sets others to zero: give edge units vertices in an
auxiliary graph, link pairs appearing in chosen sums, and ground
any component with a chosen unit relation. So **every** edge
unit maps to zero or one basis unit of its ungrounded
component. In lane B the three independent images at $e_B$
and its two neighbors are therefore the three distinct unit
vectors of W. Each $\delta$ from a nontrivial class is the
corresponding neighbor unit, possibly plus the $e_B$ unit;
in its basis $(X_B,\delta_{1,B},\delta_{2,B})$ any physical
edge-unit image consequently has at most one nonzero delta
coordinate.

Now take the target dot at physical edge $e_A$. Its lane-A
coordinate is exactly $X_A$, with both lane-A deltas zero
and $q_A=1$. Its lane-B coordinate is the image of a single
edge unit, so contributes at most one nonzero coordinate
among the two lane-B deltas. The equations $h_1=h_2=q_A$
would require **both** lane-B deltas nonzero. Contradiction.
This eliminates the last possible two-dimensional chart saving.
