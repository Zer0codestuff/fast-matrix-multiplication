# Independent audit and exact ordered replay of the macrocell-ordinal delta

This checks C's ordinal strengthening of the arbitrary-mask
transfer, not the earlier \(\Delta\)-permutation method.

## Routing

In a dense base matching the macro rows and columns are each
distinct. Thus choosing the \(\ell\)-th **actual edge** in each
macrocell, with any independent left/right tags, still produces
a literal matching. If that cell has fewer than \(\ell\) edges,
put a zero on both factors for that position. Each original
edge has its own unique cell and ordinal. Run the base tape
for all \(K=\max_{ij}|E_{ij}|\) ordinals, supply the original
source data through the two clone maps, and keep only original
outputs. Private products cost at most \(KP\). For any crossing,
the fixed base literal key specifies macro row, macro column,
and lanes; its at most \(D^2\) independent tag variants were
paid already regardless of ordinal. No fictitious physical
edges or degree-colouring are needed. Substituting \(KP\)
for \(D\Delta P\) is therefore valid.

## Uniform concentration with clone degree cap

Use the original degree clone construction, with each side
padded to T=nD clones, maximum degree \(d_0\), and
\(Td_0=E(1+o(1))\). In *any* left block i, the sum of its
degrees is at most \(Dd_0\); this needs no concentration.
After a uniform left partition, for each fixed right vertex
v and left block i its neighbor count \(x_{i,v}\) is
hypergeometric with mean ≤\(d_0/n\). An exponential moment
bound and union over \(Tn\) give
\(\max x_{i,v}\le C(d_0/n+\log N)=:W\) with high probability:
for example use moment at 2 and its upper
\(\exp(d_0/n)\), with a sufficiently large C.

Condition on one such left partition, then independently
partition right clones uniformly. The edge count in cell
i,j is a sum of the weights \(x_{i,v}\) over D sampled right
vertices, each in \([0,W]\). Its mean is ≤\(D d_0/n=\mu\).
For \(s>0\), the mgf of sampling without replacement can be
bounded by the corresponding iid mgf: the average D-fold
product of the nonnegative values \(e^{s x_{i,v}/W}\) over
distinct draws is at most the Dth power of their mean by
the elementary symmetric mean inequality. The convex chord
bound \(e^{s x/W}\le1+(x/W)(e^s-1)\) then gives mgf
\(\le\exp((e^s-1)\mu/W)\). The usual Chernoff calculation
yields failure probability \(\exp(-\Omega(a_N^2\mu/W))\)
for threshold \((1+a_N)\mu\), \(a_N=o(1)\).
Here \(\mu/W\ge\Omega(\min\{D,\mu/\log N\})\), which grows
by a fixed power when \(n=N^\kappa,\ \kappa<1-\epsilon/2\),
for the same small fixed clone exponent slack as before.
Choose \(a_N\) a sufficiently small fixed negative power
of N and union bound over the n² cells. Thus
\(n^2K\le nD d_0(1+o(1))=E(1+o(1))\),
with fixed power slack, even when an individual cell is
very irregular. Lower bound \(n^2K\ge E\) follows by summing
the cell cardinalities. This does not require the *minimum*
cell size to concentrate.

The relative bank multiplier is \(D^2/K\le T^2/E\),
at most \(O(N^{\epsilon+2\lambda})\) from the small clone
overhead \(\lambda>0\). The previous bit-code and padded-tile
costs apply with \(\kappa<1-\epsilon/2\) instead of
\(\kappa<1-\epsilon\). This verifies the algebraic
condition \(4\beta+(1+c_0/2)\epsilon<c_0\) in the signed
random-binary-code branch; exact C proof may separately
cover trace and expurgation.

## Independent finite ordered replay

Run `PYTHONDONTWRITEBYTECODE=1 python3 replay_dense_arbitrary_mask_ordinal.py`.
Three nonregular masks are cloned with no row data changes
and evaluated by ordinal grouping and the width-two
matching tape in M2(Z). All 781 requested outputs pass,
across 132 genuine matchings where both the left and right
physical tags vary among positions. There are 705 zero
placeholders and exactly zero added physical edges.
Distinct matching/padding/bank counts are archived in the
JSON. This checks routing/identity and is not an empirical
estimate of the asymptotic code bound.
