# The sharp thin-margin rank law at the tripartite golden boundary

Let (r_F(N,k)) be the minimum tensor rank of ordinary square matrix
multiplication on three independently chosen (k)-dimensional linear
subspaces of its input, input and dual output spaces over a field (F).
Set (τ=(√5-1)/2) and (f(v)=(1+v/4)^2). If (k>τ N^2), put
(D=max(1,k-τ N^2)). For all (N) in this regime,
~~~text
 log_N r_F(N,k) ≥ f(log_N D)−o(1).
~~~
The reverse inequality holds when (D≥N), or when (N) is a
Fibonacci number (without any restriction on (D)). All error terms
are uniform on those parameter ranges for any fixed field. Thus
for (k-τ N^2=N^{γ+o(1)}) and (1≤γ≤2), or
(0≤γ≤2) along Fibonacci sizes, the sharp exponent is
(1+γ/2+γ^2/16). In particular one extra retained dimension
on each of three sides changes rank zero to rank (N^{1+o(1)}) on
the Fibonacci subsequence.

The main combinatorial input, proved below, is a uniform
**large-book gap**: for some absolute (c>0), any tripartite graph
with equal parts of size (N) and all three pair densities greater
than (τ) has an edge belonging to at least (cN) triangles.
Consequently it has at least a constant times (D) such edges.
Unlike a triangle-count bound, this pins a full-size axis in the
rank lower bound. A book is the set of triangles containing a given
edge. No effective value of (c) is claimed.

This is a sharp retained-subspace statement, not a square-rank
record, a new value of the unrestricted exponent, or an optimal
finite-rank classification at arbitrary sizes.

## 1. Weighted critical-graph stability

Write (X,Y,Z) for the three parts; weights are nonnegative and
sum to one in each part, and edits are measured by the product of
endpoint weights. The critical template splits (Y=Y_1 ⊔  Y_0)
and (Z=Z_1 ⊔  Z_0) into masses (τ,1-τ); (X) is unsplit.
It contains (XY_1,XZ_1) and all (YZ) except (Y_1Z_1).
We allow permutation of the three parts. Its five positive
complete edge blocks form a blow-up of a 5-cycle.

**Stability.** Every sequence of finite weighted triangle-free
graphs whose three densities tend to (τ) is at weighted edit
distance (o(1)) from such a template with group masses
(τ+o(1),1-τ+o(1)). Distances include both additions and
deletions. In the exact equality case every such graph, after
discarding zero-weight vertices, is exactly a critical template.

First use the Pareto weight reduction in the proof of
[Bondy, Shen, Thomassé and Thomassen, Theorem 3](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf).
In one part its two incident densities are an average of the
vertices' two degree coordinates. Move north-east in their convex
hull to its Pareto boundary, then take at most two vertices
representing the boundary point. This does not decrease any
density or create a triangle. Apply once in each part, producing a
core of at most two positive vertices per part. All intermediate
densities still tend to (τ): any limiting triple with all
entries at least (τ) and any entry larger satisfies all three
strict cyclic inequalities, impossible by their theorem. There
are finitely many possible core graphs and their weights range over
a compact set, so the limit of any fixed-core subsequence has exact
densities ((τ,τ,τ)). It remains to classify this limit
and to undo reweighting.

For a weighted graph of exact densities ((τ,τ,τ))
triangle-free, any Pareto increase is impossible by the same
cyclic criterion. In a core of at most two positive vertices per
part, one can therefore merge weight onto a single vertex if the
two degree vectors are comparable (the dominating vertex); if
they are unequal with one strict coordinate the case is already
impossible. Repeat until either one part is a singleton, or all
parts have two incomparable degree vectors. If (X) is a
singleton, its two neighborhoods have mass (τ).
Their cross is missing, of mass (τ^2); saturation of (YZ)
forces the exact template.

In the incomparable case, if every vertex has a neighbor in
both other parts, no vertex can meet both vertices of one other
part: its neighbor in the third part would then have no neighbor
in that part, by triangle-freeness. Thus each of the three
pair graphs is a perfect matching. Order each part by increasing
weight. Strict incomparability implies distinct weights in each
part, and exactly one of the two matchings incident to each part
reverses weight order. This counts the reversed matchings twice
but gives three incidences, impossible. If some vertex (y_0)
has no neighbor in (Z), let (b) be the mass of the other
vertex (y_1), and let (a,c) be the masses of its neighborhoods
in (X,Z). Then
~~~text
 bc=τ;    τ≤ 1-ac;   
 τ≤ 1-b+ba≤1-b+τ b^2 .
~~~
The last surplus is (τ(b-τ)(b-1)), so
(b∈[τ,1]) must be an endpoint. For (b=1) there is a
singleton. For (b=τ) we have (c=1,a=τ^2), both edge
bounds saturate, and the (Z)-vertices are indistinguishable;
equivalently (Z) is the unsplit class of the template, with
(y_1) and the complement of its (X)-neighborhood its two
chosen groups. This contradicts strict incomparability if both
(Z)-vertices had positive weight. These arguments classify the
reduced core.

Here is the reverse step, both exactly and with (o(1)) error.
Suppose the graph on the two parts *other than* the one whose
weights are restored already agrees with the corresponding
template to weighted edit (o(1)). For each restored vertex
separately, its neighborhood masses in the other groups cannot
both exceed (o(1)) on the two ends of a complete template
cross: their product is bounded by the global missing-edge
weight in that cross, since the graph is triangle-free.
Specifically drop groups of neighborhood mass at most the square
root of the total error (plus any term tending to zero when
needed). At most four groups are dropped. The remaining support
is contained in one of:
- restoring (X): (Y_1 ∪  Z_1), all of (Y) alone,
  or all of (Z) alone;
- restoring (Y): (X ∪  Z_0) or (Z_0 ∪  Z_1);
  for (Z) interchange (Y,Z).

Score the two incident degrees using the coefficients
((τ,τ,1)) on ((XY,XZ,YZ)). For (X), the first support
has score (2τ^2+o(1)), the two alternatives score at most
(τ+o(1)<2τ^2). For (Y) and (Z) the two supports are tied
at (1+o(1)). The average degree score tends to its maximum
because the two densities tend to (τ); any lost allowed
mass costs at least (τ) per unit. Thus the weighted total
edit tends to zero after assigning each restored vertex to its
corresponding template group. For a split part its chosen group
mass tends to (τ) by its density to (X). With zero error
the same proof is exact: no suboptimal support or missing
positive mass survives. This reverses every exact simplification
and then all three original Pareto reductions. No compactness of
arbitrarily large graphs is assumed; only the bounded cores are
passed to a limit. Taking subsequences justifies the conclusion
for the full sequence.

## 2. Books of linear size above the boundary

Suppose the large-book claim fails, with a sequence for which
each book has (o(N)) triangles. Here (N→∞), since
a supercritical graph has a triangle by Bondy's theorem.
There are (o(N^3)) triangles. The
[Ruzsa--Szemerédi triangle removal lemma, e.g. Fox](https://arxiv.org/abs/1006.1300)
removes (o(N^2)) edges to make the graph triangle-free.
The cleaned graph has pair densities at least (τ-o(1));
each must tend to (τ) by the cyclic criterion and
compactness of the density triple. Section 1 gives a template
within (o(N^2)) edits of the original graph.

Keep an old core of (N-o(N)) vertices in each whole part,
all with (o(N)) total incident discrepancies to that template.
For example if the initial edit fraction is (ε_N),
discard vertices with more than
((√{ε_N}+1/N)N) discrepant incidences.
Use the original graph, not the triangle-free cleaned graph,
for all subsequent neighborhood tests.

Choose a fixed (δ>0) less than
((1-τ)/10). Add back to the core as **good** any discarded
vertex whose neighborhood on the old core differs from some
valid template type by at most (δ N) in total; assign it
to that type. The original core vertices are good with their
original types. A forbidden edge between two good vertices
would have at least ((1-τ-2δ-o(1))N) common neighbors
in the old core: the missing pairs (XY_0,XZ_0,Y_1Z_1) have
common template groups (Z_1,Y_1,X), respectively. Thus no
forbidden good--good edge exists for sufficiently large (N).

Let (b=o(N)) be the number of remaining bad vertices.
For a bad vertex (v), if (v) meets any old-core vertex
in a group (P), its number of neighbors in any old-core group
(Q) with a complete (PQ) template cross is (o(N)).
Indeed that edge has (o(N)) common neighbors and its old-core
endpoint has (o(N)) misses in (Q), uniformly over vertices.
Ignoring the (o(N)) neighbors in small groups, its possible
supports are exactly contained in the lists in Section 1.
A split-part vertex is assigned the associated template type.
An unsplit-part vertex keeps its only type. If its support is
one-sided, that support has a fixed score gap
(2τ^2-τ>0). In all other cases it differs from its
chosen type on the old core by more than (δ N),
so its score deficit to the old core is at least
((τδ-o(1))N). The dropped groups allow only
(o(N)) excess incidences. Consequently every bad vertex has
a score deficit at least (κ N) for some fixed
(κ>0) and large (N).

Let (y,z) be the final fractions of (Y_1,Z_1); they are
(τ+o(1)), since only (o(N)) original assignments changed.
Use score weights ((z,y,1)) now. Changing the weights by
(o(1)) costs only (o(N)) per bad vertex, so its deficit to
the old core is still at least (κ N/2). Its edges to
vertices outside the old core can collectively contribute only
(o(N)) gains per bad vertex. If (m) good--good template
edges are missing, the weighted global deficit from the final
template is therefore at least (c_0(m+bN)) for some fixed
(c_0>0). The template edit count (L) is at most (m+2Nb);
thus the deficit is at least (c_1 L). Both (L=o(N^2)) and
(y,z=τ+o(1)) follow from the original template and the
(o(N)) reassignments.

Set (d_1=y-ρ_{XY}, d_2=z-ρ_{XZ}, d_3=1-yz-ρ_{YZ}).
Then (z d_1+y d_2+d_3≥ c_1 L/N^2) and
~~~text
 ρ_{XY}ρ_{XZ}+ρ_{YZ}-1
   =-(z d_1+y d_2+d_3)+d_1d_2
   ≤ -c_1 L/N^2+(L/N^2)^2≤0 .
~~~
This contradicts strict supercriticality. The sequence argument
proves one absolute (c>0). Deleting all edges with codegree at
least (cN) cannot leave a strictly supercritical graph (codegrees
cannot increase). If every density originally has edge-count
surplus (k-τ N^2), the number deleted is therefore at least
that surplus, and also at least one. Some one pair contains
(Ω(D)) such edges.

## 3. Shape of mask rank when many books are large

Use the [simultaneous radix torus](#appendix-physical-torus-and-one-mask-shape-bound):
arbitrary oblique retained spaces specialize preserving all three
dimensions to coordinate masks. The triangle-support tensor (T)
of the pivot graph has asymptotic rank at most the old exact rank,
by Laurent coefficient extraction with polynomial overhead on
tensor powers. Work over the original field, or extend to its
algebraic closure for a lower bound; the rectangular rate below
is the same on every field.

Restrict, say, (YZ) to a set (E) of heavy edges.
For each (x) let (E_x⊆ E) be its incident triangle
links. Since (Σ_x |E_x|≥ cN|E|), there are
(q=Ω(N)) vertices all having (|E_x|≥ c|E|/2).
Retain only these vertices, and write (S_x) for their partial
outer-product slices; they live in disjoint blocks of the
first two modes and share the third. Sample words of length (h)
in these (q) slices. The most populous type contains at least
(Q_h=q^h/(h+1)^q) words (use the actual integer type count).
After taking the (h)-th tensor power and retaining this set,
the summands have disjoint private blocks in both modes. They
are mutually isomorphic by permutation of tensor-power
coordinates, allowed to act on the shared mode separately in
each isomorphism. By
[Li, Theorem 2.1](https://arxiv.org/html/2611.04175v1#S2.Thmtheorem1),
this semidirect sum asymptotically restricts to the single
ordinary (Q_h)-long multiplication with right coordinate
mask (∏_{t=1}^h  E_{x_t}) for any one word of the type.
This mask contains at least
(K_h=max(1,c|E|/2)^h) entries, with both index domains of size
at most (N^h). No lar≥ common neighborhood intersection
and no per-contracted-index physical decoder are presumed.

Apply the exact one-bank shape bound
([paired-label argument below](#appendix-physical-torus-and-one-mask-shape-bound))
to this coordinate mask. That proof applies directly to
asymptotic rank of a coordinate tensor: its covering lemma is
on tensor powers, and a returned pair wire has constant cost
in a further power/reuse limit. The bound is monotone in the
number of retained entries; balanced log side lengths
((log K_h)/2) are allowed within the padded domains.
Letting (h→∞) at fixed (N) proves
~~~text
 log R̃(T) ≥ Ω_F((log q,(1/2) log max(1,c|E|/2),
                         (1/2) log max(1,c|E|/2))).
~~~
Here (Ω_F) is the known ordinary rectangular rate. Its exact
formula, [Vassilevska Williams, Theorem 1](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf),
gives (Ω_F(1,t,t)=(1+t/2)^2) for (0≤ t≤1),
including the continuous boundary (t=0).
Since (|E|=Ω(D)) and (q=Ω(N)), normalized logs
differ from the desired arguments by (O(1/log N)).
Monotonicity and continuity, or the elementary Lipschitz padding
bound, prove the stated lower. Plain triangle volume only
gives (.75(1+γ)) when the triangle count is of order
(N^{1+γ}); the gain here is ((γ-2)^2/16).

## 4. Matching exact coordinate upper

Let (u=floor(τ N)) for general (N), and make
the critical template with (|Y_1|=|Z_1|=u). Each pair has
at least (τ N^2-O(N)) edges. Along (N=F_j), choose
(u=F_{j-1}) instead. Cassini's identity gives
(N^2-Nu-u^2=(-1)^{j-1}); also
(u-τ N=(-τ)^j) and (Nτ^j<1).
Hence the template minimum pair count is exactly
(floor(τ N^2)). Delete any excess in each pair
first, preserving triangle absence. Then each of the three
pairs needs at most (D+O(N)) new edges generally, or
(D+1) in the Fibonacci case. For (D=o(N^2)) every
corresponding missing template block is macroscopic on both
axes. Add the needed edges in an integral square crop of side
(s=ceil(√{D+O(N)})), or
(s=ceil(√{D+1})) in the Fibonacci case.
Each of the three differences in the ordered telescoping
trilinear product is a restriction of ordinary
(⟨ N,s,s⟩) up to cyclic rotation. The old product
was zero. This is exact, with no border computation,
and works for any field. When (D) is a constant fraction
of (N^2), the complete ordinary product gives the required
endpoint exponent instead. Uniform subpower padding follows
from fixed-grid approximation of the continuous rectangular
rate using the defining infima for finitely many rectangles.
This proves equality in the two stated regimes. In particular,
the discrete regime (1≤ D<N) outside Fibonacci sizes is
not asserted sharp in this note.

## Prior work and replay scope

The Pareto core reduction, threshold, and C5 witness are
from Bondy et al. The general triangle-minimum problem of
[Baber, Johnson and Talbot](https://arxiv.org/abs/0910.1237)
does not by itself pin a full-length common-neighbor axis.
Classical ordinary book theorems concern total edge density,
not prescribed three pair densities. This proof uses the
stated graph removal lemma, Li's first untwisting theorem,
and the known exact rectangular law, not a new unrestricted
matrix multiplication exponent. An ordinary search found no
primary source stating the tripartite book gap in this exact
form; a claim of bibliographic priority is not made.

From the release root, run the manifest and replay commands in the main README. The finite replay checks all
weighted local pattern scores in (Z[τ]), the
combinatorial core cases, small exact book censuses, type
isomorphisms, and split ordered-coefficient witnesses. It is
not a replacement for the asymptotic proof or its cited inputs.

## Appendix: physical torus and one-mask shape bound

For a trace monomial A_ik B_kj C_ji, assign powers u_i−v_k,
v_k−w_j and w_j−u_i respectively, with u_i=N²i, v_k=Nk, w_j=j.
The weights sum to zero on each supported monomial and are distinct
within each matrix space. In each retained subspace take an echelon
basis in increasing weight order. Rescale every basis vector by the
inverse power of its pivot. The three resulting matrices have only
nonnegative powers and specialize to the pivot coordinates; their
trilinear tensor has precisely the prescribed mask cardinalities.
For a rank-r decomposition of the original restriction, the common
isotopy and three pivot scalings induce a rank-r Laurent presentation
of the pivot tensor's polynomial deformation. Taking powers and
extracting the distinguished coefficient costs only a polynomial factor
in the power, since factor degree ranges grow linearly. The sum has
no negative powers. This is coefficient convolution over the original
field, not evaluation at an assumed number of distinct field elements.
Thus the pivot mask's asymptotic rank is at most r. In particular a zero
original tensor gives a zero pivot graph, and the converse existence
follows by using the literal subspaces.

For the mask shape transfer, consider multiplication with a first
physical dimension M and the opposite pair restricted to a mask of
k positions on an n×n grid. Bucket its nonzero row degrees into
powers-of-two ranges, preserving at least k/(1+floor(log₂ n))
entries in one bucket. On its s active rows and t active columns,
write k′ for the number of positions. Each row degree is at least
k′/(2s). This grid is covered by q column permutations of the bucket,
with q≤t (all cyclic shifts suffice) and
q≤C(st/k′)(1+log(st)) by a random-permutation union bound. Also
qk′≥st by counting positions. Assign each desired entry to a single
covering copy. Keep the left input common, zero any unused right
entries, and undo each column permutation on that copy's output
before summing. This is one exact restriction using a q-valued
shared label on the **right and output** modes, not q independent
multiplications. The output map does not depend on the contracted row.

From the dense product retain only q·floor(t/q) columns and index
them by a short column plus the q-valued label. This produces the
product with first side M and remaining sides s and floor(t/q),
while returning the same pair label. Reuse the returned label through
L independent copies; its cost q is paid once rather than q^L.
After taking L-th roots the pair label does not affect asymptotic
rank. The recovered opposite area is between k′/[C′(1+log(st))]
and k′. The argument specializes the
[previous returned-label theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/3688ae7765ab86c4c63f073d1da58272dd6abc50/results/sharp-multiplication-repair),
not a new cancellation principle.

Apply this to tensor powers of a fixed mask. The losses in area
are polynomial in the power, so limiting opposite logarithmic
dimensions sum to log k. The ordinary exponent is symmetric and
convex in these two logs (tensor rectangles at relative scales
and pad). Thus their optimal lower bound is the balanced value
Ω(log M,(log k)/2,(log k)/2); both balanced sizes fit the common
physical cap n at the logarithmic scale. The asymptotic rank of a
fixed ordinary rectangle obeys this Ω law by tensor powers and
padding. These facts are all that the main proof requires from the
mask reduction.
