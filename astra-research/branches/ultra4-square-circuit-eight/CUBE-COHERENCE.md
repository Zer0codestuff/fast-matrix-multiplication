# What an exact 335-product coarse-cube construction would have to break

Scope: Q, ordinary square multiplication. This is a restriction on a
particular packet architecture for 8×8, not an unrestricted rank bound.
The 335 target was not reached. This proof includes nonproportional
fine factors in a common coarse cell and arbitrary nonzero triangle
weights. No package was published.

## The local coarse packet theorem

Write the eight coarse triangles as the vertices of a cube, indexed
by the three physical 2-valued indices. A cube edge joins the two
triangles that share a particular matrix-factor coordinate. In each
packet, every active triangle has one simple fine tensor, whose three
factors live in their respective physical cells. If two active
triangles share a cell, either their two fine rays there are proportional,
or they are independent; call the latter a split edge. These are the
only possibilities in one cell. Each packet is exactly equivalent to
the corresponding weighted coordinate tensor with one coordinate for
an unsplit cell and two for a split cell. This uses independent
linear maps on the individual coarse cells, injective on the
concise packet.

A packet with k≤6 active triangles has rank k. A seven-triangle
packet has rank six exactly when it has no split on a shared active
edge; any split forces rank seven. A fully active packet has rank
at least seven, and any split-edge set not contained in the star
of one vertex forces rank eight. In particular every packet that
saves one or more products relative to its active triangle count
has **a coherent core of at least seven vertices**: all shared
edges internal to that core have proportional fine rays.
Every packet saves at most one.

Here are the lower-bound arguments and the exact templates.

1. In a projected nonsplit tensor, the slice matrices are block
   diagonal over the two values of the third physical index.
   In a chosen mode, any coordinate used twice puts nonzero
   entries in the *two* diagonal blocks of its slice. A
   rank-one slice cannot have a nonzero coefficient at that
   coordinate. If the chosen marginal has dimension k−1,
   k−1 products would need a rank-one basis of that slice
   space and are impossible. Full marginal k is immediate.
   For k≤5 some marginal is ≥k−1: otherwise the active set
   would have too many induced cube edges, since each
   repeated coordinate corresponds to one such edge.
   A k4 set has at most four induced edges; a k5 set has at
   most five (its three-vertex complement has at most two,
   and the edge count is three plus its complement's).
   For k3 each direction cannot have a repeated edge, and
   k1/2 follow directly. These arguments allow arbitrary
   weights and survive contracting split rays to nonzero
   coefficients in a common coordinate.

2. A useful channel count works for two block-diagonal
   slice families. If the two diagonal images have
   dimensions d0,d1, at least d0+d1 diagonal term
   incidences are needed. Write one product's offdiagonal
   contribution as W_s=(x_s⊗v_s,y_s⊗u_s), where its factors
   split as (x_s,y_s),(u_s,v_s). The span W has dimension
   at most r−a, with r products and decoder marginal a,
   because the decoder image lies in the kernel of the
   offdiagonal synthesis. When dim W≤1 and r<d0+d1, a
   product must contribute to both diagonals, making the
   common W line have both offdiagonals nonzero. All products
   with nonzero W_s are then mixed, with all four rays fixed,
   so together contribute at most one dyad ray per diagonal.
   At least two such products are needed to cancel, and
   d0−1 plus d1−1 pure products are necessary. This contradicts
   r<d0+d1.

3. With six triangles, if two omitted vertices are cube
   neighbors, delete one physical A variable. The two
   remaining 2×2 diagonal blocks both give triangular
   action after reindexing. All weights of a proper cube
   subset can be normalized to one using edge scales:
   choose a spanning tree rooted at an omitted vertex and
   solve vertex products toward the root. The triangular
   action contains a pencil (I4,J2⊕J2) of rank six. If
   the two omitted vertices are not adjacent, A marginal
   is four and the two diagonal slice image dimensions
   sum to six. At rank ≤5 the one-dimensional-W argument
   applies.

   For clarity, pencil rank six does not require an external
   rank theorem. At a generic active reference I+τJ the
   normalized J is unchanged, since J²=0. Select four
   independent encoder columns of any hypothetical
   ≤5-product scheme. Conjugate the corresponding four
   diagonal coefficient ratios back by those columns.
   This gives a diagonalizable matrix D with rank(J−D)≤1.
   For D=J+uvᵀ its characteristic polynomial is
   t²(t²−(vᵀu)t−vᵀJu). If vᵀJu≠0 the zero eigenvalue has
   multiplicity two but ker D=ker J∩ker vᵀ has dimension
   one. Otherwise diagonalizability forces rank D≤1. Then
   J, a sum of at most two rank-one operators and rank two,
   forces im D⊂im J=ker J⊂ker D, a contradiction to
   nonzero diagonalizability. The triangular tensor has the
   matching six-term monomial upper bound.

4. If a seven-triangle packet splits an A-edge, select one
   of its two independent factors. It is isolated in A.
   Substitution eliminates its coordinate and one candidate
   product, changing the other six-term tensor only by an
   arbitrary A vector times the eliminated vertex's
   original B,C dyad. Contract each retained physical cell
   to a nonzero scalar on each retained ray, including
   the eliminated vertex's B,C rays. The six other
   triangles still use all four A coordinates: the omitted
   vertex is not on the split edge. The added A vector
   occupies a B,C position unused by those six triangles,
   in its own diagonal block. It cannot lower either
   diagonal slice image dimension, whose sum is ≥6.
   The one-dimensional-W bound excludes a five-product
   substituted tensor. No split therefore permits six.
   Conversely an unsplit missing triangle is obtained by
   deleting one compatible physical monomial leaf of a
   gauged seven-product Strassen identity, so six is
   attained. The surviving seven weighted terms can be
   normalized by spanning-tree edge scaling as above.

5. With all eight triangles, each diagonal image has
   dimension four since it sees one occurrence of every
   A coordinate. If any mode has two splits its marginal
   is ≥6 and at rank ≤7 dim W≤1. Thus rank eight.
   Otherwise a nonstar split set contains two disjoint
   edges of different directions; all such pairs are
   equivalent under cube symmetries. Forget any other split
   by contracting its two factor rays onto the same
   coordinate. Weights can be normalized in a split cube:
   split edges create private vertex factor coordinates;
   each component of the unsplit-edge graph has a private
   coordinate. Choose it at the root and solve the tree
   equations. The canonical disjoint pair is mask 20 in
   `split_cube_cert.py`. Its A2 and B0 coordinates are
   singleton and both incident to C0. Sequential
   substitutions delete both, and then project away C0.
   This leaves the same two-block triangular pencil as
   above, rank six. Hence the original rank is eight.
   There are 45 star masks (empty, 12 single splits, 24
   same-vertex pairs, 8 triples). Each has an explicit
   seven-term scheme at unit weights: isolate the common
   vertex as one physical monomial in Strassen and replace
   its split factor coordinates independently. The Mac
   replay verifies every coefficient of all 45 schemes.

6. An unsplit full packet with arbitrary weights still
   requires ≥7. Its two 2×2 diagonal slice maps from
   A* are isomorphisms. At rank ≤6, dim W≤2; dim≤1
   is excluded above. At dim W=2 we have r=6 and
   ker W is exactly the four-dimensional decoder image,
   so there is no pure diagonal basis vector in ker W.
   If a projection of W onto an offdiagonal block has rank
   one, its nonzero-side factors are fixed; its kernel
   line fixes the two factors in the other offdiagonal.
   Then each diagonal dyad span is contained in a row+column
   space of dimension ≤3, not four. A zero projection
   forbids mixed products. If both projections are
   injective, every term is mixed. A projective pencil in
   Mat2 has at most two rank-one rays unless all its rays
   share a common factor. In the first case there are at
   most two possible rays in each diagonal. If both
   offdiagonal pencils share a factor, their two common
   factors give dimension ≤2 in at least one diagonal.
   This also contradicts dimension four.

## The exact palette and cube obstruction

For each of three pinned 48/Q fine formulas (DPS and both signed
half stocks), each mode has 32 physically rank-one factor matrices
and 16 rank-two. The rank-one image octad and row octad each have
eight rays of multiplicity four. `standardize_palettes.py` exactly
identifies all 18 octads with the eight projective rays
(1,±1,±1,±1). Any seven rays of this sign cube determine the full
eight: values of quadrics on the rays involve only degree ≤2
characters in the three signs, so cannot be supported on a single
vertex. Thus quadrics through seven vanish on eight, and the common
zero locus of the three coordinate square differences is exactly
the eight rays. A physical map matching ≥41 terms must match ≥25
rank-one terms, hence at least seven image and seven row rays; it
therefore maps both octads fully.

The exact finite projective-frame calculation in
`physical_palettes_41.py` checks all such physical maps. A basis of
four source rays is fixed, all target basis images are tried, and
the connected supports of the remaining ray coordinates determine
the relative scale of all basis columns. No real approximation is
used. There are 1,152 maps matching ≥41 terms and they all match
48. This assertion concerns the three named exact stock formulas.
A separate raw (unmoved) atlas of 78 exact formulas has 629
colored matches ≥47, all full, and no global label collisions in
that raw graph. It does not classify all physical gauges of the
other 75 stocks.

Transport the full matches to one 48-element fiber. They generate
a group of order 64, with orbits of size 16 and 32. Every
nonidentity element moves at least 32 labels. The entire group
motion census is in `palette-face-holonomy.log`.

Now suppose each of the eight fine triangles uses a physically
gauged one of these three 48-term stocks, and every shared cell's
actual palette transport belongs to this certified **full** atlas.
If the independent packet costs total ≤335, at least 49 packets
must save a product relative to the 384 local fine products.
Each such packet supplies a coherent partial section of size
≥7, by the local theorem. Different sections never use the same
label at a shared vertex. Call a face curved if its four-edge
permutation is nonidentity. A curved face fixes ≤16 labels,
hence at least N−16 of the N≥49 good sections omit a vertex
on that face. Opposite curved faces are impossible (they
are disjoint and each good section omits at most one vertex).
Choose a vertex incident to all curved faces, which is possible
when no opposing choices occur. Deleting it leaves a connected
seven-vertex graph of cycle rank three, with the three remaining
square faces generating its fundamental cycles; all are flat.
Transport now consistently identifies the 48 labels on this
core. Each good section meets it in at least six vertices and
remains connected after deleting at most one further vertex.
Any two good sections overlap here, so require distinct native
transport labels. There can therefore be at most 48, a
contradiction.

This rules out a broad direct reconstruction with full palette
ports, not arbitrary 8×8 algorithms. A decisive path forward is
a cube with genuinely partial ports or a different fine family
whose transport group can have substantially smaller motion.
