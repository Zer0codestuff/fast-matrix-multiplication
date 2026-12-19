# Small-field coverage and sharp volume bounds for one-dimensional leaves

This note extends the [uniform cover/pack classification](../saturated/ALL-SLACK.md)
for ordinary matrix multiplication. Throughout, fixes concern independently
billed whole matrix-product calls with a common contracted index, not unrestricted
scalar rank or any particular computing architecture.

## Exact criterion for arbitrary unequal unit-row leaves

Let the leaves be 1×c_i, with 1≤c_i≤p, and let the target have m rows
and p columns. Over every field, the leaves cover exactly when
**Σ c_i≥mp**, and they pack independently exactly when **Σ c_i≤mp**.
The size conditions are elementary necessities; here is a constructive
proof using only integer encodings and triangular decoding.

Write m physical rows of p abstract slots each. Place a segment of length
c_i for each call consecutively, truncating at mp for cover and keeping all
segments for pack. A call touches at most two physical rows, which are
adjacent; any boundary between physical rows is straddled by at most one
call. Regard a slot as an edge between its call and its physical row and
properly edge-color this bipartite multigraph with p colors. As explained
below, regular completion and perfect matchings supply a coloring. Colors
are actual column labels, so each call sees distinct columns and each row
has at most one owner per column. Take the sum of the one or two rows that
a call touches. Multiply against its selected columns. Pad a clipped last
call to its billed width if necessary, discarding the extra measurements.

Fix a column color. Index the active measurements by the rows matched to
their edges in this color. The resulting submatrix on those rows has a
unit diagonal. An off-diagonal entry joins adjacent rows and is possible
only if that single call straddles their boundary. An opposite directed
entry across the boundary would require a second straddling call (a
single call has only one edge of this color). Therefore the off-diagonal
graph is an orientation of a subgraph of a path. Topological ordering
makes the matrix unit triangular. Cover decodes every output, and pack
has an independent measurement panel even if some unmatched output
coordinates are also present in the equations. No value other than 0,
1 or −1 is needed in the resulting decoder. The argument works in
arbitrary associative rings when the component multiplications do.

At most m−1 calls need to add their two rows, so precomputation is at most
(m−1)s additions at contracted size s; decoding costs at most mp additions.
The total bound is linear in input/output size, not a timing claim.
`unequal_unit.py` independently verifies 6,272 instances including random
unequal widths, 585,690 matched pivots and 292,682 off-diagonal edges.
If all leaf row sizes equal a and a divides m, group by a and inflate the
same argument. This analytic rule also covers infinitely many balanced
small-field cases.

## Volume bounds are exact over every field if one leaf axis is 1

For leaf width 1×c and an m×p target, 1≤c≤p, the minimum number of calls
covering the output is **ceil(mp/c)**. The maximum number with independent
measurements is **floor(mp/c)**. These are the elementary dimension bounds;
the construction below attains them over every field, including F₂, and uses
only additions and subtractions in the decoder. If a divides m or c divides
p, apply the construction on grouped rows or columns and tensor the sketches
with the corresponding identity; the same statement holds for a×c leaves
with mp/(ac) in place of mp/c. Grouping does not assume commuting inputs.

Write p=kc+r. Give each physical row k direct c-column calls, leaving r
missing column positions in that row. The positions will be chosen, not
assumed. If r=0, stop. For a cover, lay out the mr residual slots in row
order, cut into consecutive parity jobs of c slots (last job may be short).
For a pack, cut only the first c·floor(mr/c) slots. Regard each slot as an
edge between its physical row and its job. A row appears in at most two
adjacent jobs because r<c, and at most one physical row is split across any
job boundary. Both maximum degrees are at most c.

Properly color this bipartite multigraph with c colors by completing it
to a c-regular bipartite multigraph and removing perfect matchings. A color
is an actual column label. The matched edges tell each physical row which
columns to omit from its direct calls and tell each job which columns it
measures. In the packing case, pad row omissions to r distinct columns if
needed. Each job takes the sum of participating rows (each occurring once),
multiplies against its selected c columns, and returns their results. Pad a
short job to c columns and ignore its extra output.

After subtracting known direct results, fix one color and keep only the
residual variables matched to a job by an edge of that color. There is one
such variable per active job, and its coefficient in that job is 1. An
off-diagonal occurrence can only come from a row split across the boundary
between adjacent jobs. It cannot appear in both directions across a boundary:
there is only one split row there and no row has a repeated color. Thus the
directed off-diagonal graph is an oriented subgraph of a path. The unit
triangular system is solved using additions/subtractions after topological
ordering. For cover this recovers all omitted coefficients. For pack, this
submatrix already has full row rank, regardless of other omitted entries,
so the parity measurements are independent modulo the direct calls.

`unit_leaf.py` checks this by integer graph construction, matching, and
topological elimination. It verified 6,156 cover/pack cases through width 18,
102,429 residual edges and 29,196 off-diagonal edges; it also builds the
531-call packing and 532-call cover for a 199×211 target with 1×79 leaves.

## The two-cover terminal needs only three field-independent directions

Suppose m<2a and Lc≥2p in the all-slack decision procedure. Partition L
calls into three color groups of sizes differing by at most one; no group
has more than L/2 calls. Choose capacities d_i≤min(group_i*c,p) totaling
2p. Such capacities exist: if two groups reach p then they suffice; if
exactly one reaches p, the other groups together have at least Lc/2≥p
capacity; otherwise the capacities total Lc≥2p. Use p−d_k physical columns
between the other two groups, viewed as edges, and distribute endpoints
within each group over calls of capacity c. Each physical column sees two
of the three row spaces obtained by inflating the lines e0,e1,e0+e1 with
K^(m−a) and adding a common (2a−m)-dimensional space. Any pair spans U
in all characteristics. Thus only an irreducible balanced terminal had
required a generic field-size hypothesis.

## Exact finite cube

For balanced normalized tuples (m,p;a,c) with m≥2a and p≥2c it suffices to
check floor(mp/(ac)) calls for packing and ceil(mp/(ac)) for cover; extra
or fewer calls follow by repetition or taking subsets. Common divisors of
a,m and of c,p can be removed and reinserted by taking tensor products with
identity maps. Axis interchange preserves the question. `replay_f2.py`
regenerates every needed tuple, rebuilds the exact witnessed binary matrices
from their seeds, and independently recomputes rank with the opposite pivot
order. Through side 25, all **9,250** normalized cases have full attainable
rank, with 2,756,586 measured product vectors checked. All extensions of F₂
inherit those witnesses.

For odd characteristic ℓ there is nothing to test when ℓ>max(a,c), by the
individual-degree interpolation bound from the all-slack proof. Otherwise
prime-field witnesses extend to every extension of F_ℓ. Narrow dimensions
with one normalized leaf axis equal to one use the formula above without
any field condition. The odd-field C++ verifier regenerates each matrix,
transposes the incidence operator, and uses reverse pivots independently of
the discovery code. The receipt files give exact counts and supported
widths; this is a finite result, not a proof over all dimensions.

With L≤4, the all-slack decision procedure is exact over every field
without any width limit. Indeed, the balanced full-volume cover cannot
occur below four calls; at four it is ordinary quadrant tiling. The
balanced four-call packing also uses disjoint quadrants, while smaller
nonquadrant cases terminate by reflection, volume, slabs or two-cover.
For larger L the full finite-width evidence is independent of this
argument. The outside dimensions are the ones bounded by the finite cube;
there is no bound on the unchanged contracted dimension, or on the number
of calls (the two threshold tests per balanced shape suffice).

For the explicit unit-leaf construction, encoding and decoding take
O(ms+mp) scalar additions besides the inner calls (s is the contracted
side). Each row participates in at most two parity jobs, so their A row
sums cost at most 2ms additions. Each parity job has at most c measured
columns and the total participating-row incidences are at most 2m. All
knowledge subtraction and triangular decoding therefore cost at most
2mc≤2mp scalar additions. B encoders are coordinate reads. This is an
arithmetic count, not a wall-clock claim or a conditioning guarantee.

### Final certified scope: both outside dimensions ≤25, every field

The complete uniform decision procedure works with **no field exceptions**
when both outside dimensions are at most 25. The odd-field replay passed
3,579 initial witnesses and 11,927 additional witnesses, checking
127,872,761 and 1,934,618,593 exact measurement-matrix entries respectively.
`verify_scope.py` regenerated all 9,250 normalized width-25 cores and
checked that every needed small odd prime-field pair occurs in the
successful reports. All other fields or cores follow from the proven unit
construction, prime-field extension, or the individual-degree bound.
The row and column reflection steps only reduce ambient dimensions, so
this also certifies the nonbalanced cases at these widths. Every field
has a decoder in this scope, but no assertion of a single common integer
decoder for all the finite-field witness rows is made.

From `ultra-two-nonslicing/`:

```
python3 -B biaxial/finitefields/replay_f2.py 25
c++ -O3 -std=c++17 -Wall -Wextra -Werror biaxial/finitefields/verify_odd.cpp -o /tmp/fmm-verify-odd
/tmp/fmm-verify-odd biaxial/finitefields/odd_witness.tsv
/tmp/fmm-verify-odd biaxial/finitefields/odd25_witness.tsv
python3 -B biaxial/finitefields/verify_scope.py 25
python3 -B biaxial/finitefields/unequal_unit.py
```

The larger prime-field replay is exhaustive, not a random correctness
check. The stored seeds tell the exact matrix to build. No internet access
or floating-point rank test is needed.
