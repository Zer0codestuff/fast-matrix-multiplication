# A sharp bound for two cross-commuting matrix spaces

Let A and B be two linear subspaces of `Mat_d`, with every element of A commuting with every element of B. Neither space has to be internally commutative or even closed under multiplication. Over any field,

    min(dim A, dim B) ≤ floor(d²/4)+1.

The bound is attained by taking both to be scalars plus the space of maps from one half of the coordinates into the complementary half, all other entries zero. The nonconstant summands multiply to zero. This statement concerns the ordinary matrix product; no asymptotic complexity claim is implied.

## Degenerate both spaces to matrix units

Extend to an algebraic closure. Conjugate both spaces by the same diagonal one-parameter subgroup. Choose distinct diagonal integer weights with all **ordered nonzero differences** distinct (powers of two suffice). The Grassmannian limits have the same dimensions, retain elementwise cross-commutation, and are invariant under the torus. Thus each consists of a diagonal subspace and a selection of off-diagonal matrix units. Regard a unit E_ij as a directed edge i→j. Within each space regard components as undirected when counting the diagonal constraints.

A vertex incident to edges of both colours is either a source in both or a sink in both. Otherwise it gives a directed path with one edge of each colour, and the two corresponding units do not commute. Let a,b count vertices incident to A only and B only; x,y count common sources and common sinks; z counts isolated vertices. Write s=x+y and d′=d−z.

Off-diagonal entries in A number at most

    a(a−1) + a s + xy,

counting edges within the A-only block, from common sources to A-only, from A-only to common sinks, and from common sources to common sinks. Set `F(a)=a²+a s+xy`, and write F(b) for the corresponding bound in B. Let α,β be the numbers of connected components inside the active vertices of A,B. A diagonal commuting with B is constant on every B component, so its dimension is at most `a+z+β`; the analogous B bound is `b+z+α`.

If a<b, then `β≤(b+s)/2≤d′/2` because every active component contains at least two vertices. Also

    F(a) ≤ (a+s/2)² ≤ (d′−1)²/4,

because a and b are unequal integers. Hence `dim A≤d′²/4+z+1/4`. Interchange A and B if a>b.

If a=b and the edge sets are nonempty, each colour's **full allowed** graph on its own active vertices is connected: it is connected through its colour-only vertices, or is a nonempty complete bipartite graph on common source/sink vertices. To leave α components, A must omit at least α−1 allowable units; similarly B omits at least β−1. Adding their dimension bounds cancels the component counts, yielding

    min(dim A,dim B) ≤ F(a)+z+1 ≤ d′²/4+z+1.

If both edge sets are empty, each dimension is at most d, satisfying the claimed bound directly. If there is any edge then z≤d−2, so `d′²/4+z≤d²/4`. The two bounds and integrality prove the theorem. No characteristic-zero trace argument is needed.

## Consequence for simultaneous catalyst commutants

For any concise three-way catalyst tensor C, two pair commutants act on each shared variable mode. Their represented spaces are faithful and cross-commute. Indeed if P in the first pair and R in the other move their action on the shared mode to the other two modes as Q and Z, then PR and RP have the same effect on the tensor (Q and Z act on different modes); concision identifies PR=RP as operators on the shared mode.

In the [six-packet ±1 family](CATALYST-RADICAL.md), the radical-defect bound gives dimension ≥n² for **each** pair commutant of every arbitrary border catalyst. Applying the sharp matrix-space lemma on any one of its modes forces `floor(d²/4)+1≥n²`, hence **d≥2n** for n≥2. In particular at n=101 every catalyst, if one exists, has all three concise dimensions at least 202, even though all strict aspect-moment screens pass without a catalyst, and the commutant sum-of-squares gains of the base packets are only two. Commutative regular-algebra catalysts still obey the stronger special bound d≥n² from their own algebra dimensions.

For one MM(4,4,4) and the cyclic orbit of (2,2,3), the previous bound gave dimension ≥9 for every pair commutant. The new lemma forces each catalyst mode to have dimension at least **6**. These are lower bounds on any potential catalyst, not existence claims.

Replay: `python3 -B catalyst_commuting.py | cmp - catalyst_commuting.json` and `shasum -a 256 -c CATALYST-COMMUTING.sha256`. It enumerates every compatible pair of matrix-unit supports through dimension four (12,872 altogether) and independently checks the category inequalities through dimension 30. The matrix-unit proof gives the result in all dimensions and every characteristic.
