# C922 · Exact forest-mask rank and long cycle interval

Let G be any finite bipartite forest, viewed as the output mask for
pairing independent width-w row and column vectors over any field.
Then its **exact ordinary tensor rank is $w|E(G)|$**, attained by
classical dot products. The lower applies to formulas of arbitrary
support and does not assume each gate stays on an edge, unlike a
rectangle-cover theorem. It does not assert the same border rank.

## Leaf substitution, with the arbitrary compensations accounted for

Let i be a row leaf and e its unique edge, incident to column j.
Write $T=\sum_{h=1}^r A_h\otimes B_h\otimes C_h$ for a rank-r formula.
Project every $A_h$ to row i's coordinate block. These projected
vectors span the whole w-dimensional row block: the restricted
tensor across A has w independent coefficients
$B_{j,\ell}\otimes C_e$ (vary the lane $\ell$). Select w original
$A_h$ whose projections are independent. Their span H has dimension
w and is transverse to $A_{\mathrm{rest}}$, the subspace comprising
all other physical row blocks. Quotient A by H and identify the
quotient with $A_{\mathrm{rest}}$ via its isomorphism. The selected
w gates vanish, so the resulting tensor has rank at most r−w.

On the true masked tensor, this quotient just replaces the leaf row
variables by some linear combinations of other row variables.
Those arbitrary substitutions contaminate **only the unique
output coordinate e**, because no other desired edge touches i.
Now project the output leg away from e. The residual tensor is
literally the mask with that leaf edge removed, hence
$R(G)\ge w+R(G-e)$. If the leaf is on the other side, switch the
first two legs. Begin with the empty forest and induct. Isolated
physical vertices are irrelevant. The same lower for a uniform
integer formula follows by reducing modulo a field; upper and
lower match every allowed ring in the sense of a uniform identity.

More generally if removing an entire vertex of degree d, this
argument deletes all its d output coordinates and yields
$R(G)\ge w+R(G-\{i\})$. Simply restricting to a spanning forest
recovers $R(G)\ge w(|V|-c)$, where c counts all connected
components including isolated vertices.

## Cycle and border consequences

A simple cycle of 2n edges contains a path of $2n-1$ edges, so at
width two its exact ordinary rank lies in $[4n-2,4n]$, independently
of coefficient characteristic. For $n=2$ ordinary Strassen gives
7. For $n=3$ the pinned project's six-cycle formula gives 11 and
its prior lower via a dense $3\times2\times2$ restriction applies.
This note does not close n≥4, nor does the tree argument give an
approximate-rank lower there.

Indeed the border distinction is already genuine for one path:
the [Bini–Capovani–Lotti–Romani](https://doi.org/10.1016/0020-0190(79)90013-3)
one-missing-entry $2\times2\times2$ tensor has a five-product
degeneration, whereas after cyclic permutation it is exactly the
width-two three-edge path mask, of ordinary rank six by the leaf
proof. A path of $3s$ edges is the union of s edge-disjoint such
paths; their tensors can be composed by identifying shared
physical input variables after taking the direct sum. Consequently
its exact rank is $6s$ but border rank at most $5s$ at least in
characteristic zero. This last gap uses a classical local unit and
is documented to prevent applying the ordinary substitution to
border rank, not as novelty in local approximate multiplication.
