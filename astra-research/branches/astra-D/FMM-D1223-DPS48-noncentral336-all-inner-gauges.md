# D1223 — orbital rigidity with all 48 independent Laurent leaf gauges

**Theorem.** Replace the clause fixing the 32 exterior refinements in
D1221 by *any independently chosen exact seven-product formula for
each of the 48 inner 2×2 products*, with arbitrary Laurent
reparametrization in each. Leave the outer D887 subtotals and the
three physical Laurent GL₈ gauges as in D1221. If all 336 ordered
scalar product tensors extend regularly to the special fiber, none
vanishes; an infinite outer Fitting component makes a whole inner
subtotal polar.

This is a closure theorem for the D887/D1054 block-splice chart,
not a neighborhood lower bound for generic 336-product formulas.

## 1. Recover local inner lattices through seven-product uniqueness

By [de Groote’s uniqueness theorem](https://doi.org/10.1016/0304-3975(78)90045-2),
each exact seven-product formula is a sandwich of a fixed Strassen
formula, up to ordering and reciprocal factor rescalings.
Only this shape on the generic point is needed. The uniqueness can
also be applied after finite extension of the Laurent field: the
gauge equations are finite polynomial equations, so any solution
over the algebraic closure is defined over some finite extension.
Finite extension and ramification do not remove a product pole or
create a zero product limit. The earlier theorem's inner
rank-one anchor graph and spanning frames therefore apply.

At a fixed physical vertex, let J_h be the arbitrary inner
sandwich gauge at exterior slot h. For each of its six fine rank-one
products, write l_k,r_k for the standard inner factors. The local
vectors and covectors are L_h J_h l_k and r_k J_h^−1 R_h. Across the
six k, self-contractions are units and the strongly connected
inner graph forces a common content integer c_h as in D1221 §1.
Thus with
    K_h = t^(-c_h) J_h 𝒪²,
and with Λ the full physical lattice, we have
    L_h K_h ⊆ Λ,       R_h Λ ⊆ K_h.
Consequently C_ij=R_i L_j sends K_j into K_i. The K_h need not
at this point be in the same relative position. In particular
one must **not** add the bounds for separate two-slot cycles in
their unrelated K_h bases before doing the following step.

## 2. Simultaneous boundedness of all cycle operators

The directed graph of generic invertible C_ij contains the
ordinary-chart unit graph (D1206), which is strongly connected.
Choose a root h₀. Let C be one of the finitely many two-slot cycle
operators in D1192/D1196, originally based at an arbitrary h.
Choose generic invertible path maps P:h₀→h, Q:h→h₀. By the
local lattice arrows, Q C^n P preserves K_h₀ for every n≥0.
All operators are values of commuting rational functions at this
same vertex, so Q C^n P = (QP) C^n. Since QP is invertible,
C^n K_h₀ lies in the same bounded enlargement of K_h₀ for all n.

For the finite set of such C, take the sum of all products of
nonnegative powers of those operators applied to K_h₀. Their
individual uniform bounds compose, giving one bounded enlargement
containing the whole sum. This sum is a full 𝒪-lattice K_*: it
contains K_h₀, is contained in a bounded enlargement, and is
finitely generated over the DVR. By construction every cycle
operator preserves K_*. Hence the operator regularity identities,
finite/infinite Fitting split, and removable true-divisor analysis
of D1221 §§1–2 hold relative to K_*. This argument requires
generic invertibility on the chosen connecting paths, not their
integrality in an a priori common basis.

## 3. Upgrade from a common cycle lattice to identical slot lattices

The three unit-edge graphs in the regular, removable and
infinite normalizers have exactly the *same* 512 directed edges
at each outer vertex (D1223 exact set and path replay). The
middle graph is already regular. Therefore on every Fitting
summand a single strongly connected graph consists of common
unit arcs. The normalization changes the exterior local basis
but does not multiply the channels by slot-dependent powers
(D1220); C_ij is exactly the same operator before and after
that physical basis change.

Applying D1221 §2 to K_* now proves that along every arc of
this common graph the determinant of C_ij is a DVR unit.
As C_ij sends K_j into K_i, their determinant lattice indices
give a one-sided inequality on covolumes. Strong connectivity
forces all covolumes equal, and hence every such inclusion is
an isomorphism C_ij K_j = K_i.

Transport further: any selected two-slot cycle preserving its
own base lattice K_h now preserves every other slot lattice,
by commuting it through an invertible, lattice-isomorphic path.
Thus the exact linear recovery and operator Fitting argument
apply independently to each K_h, not just K_*. The Hensel splits
are the same K-linear subspaces, since they are defined by
the characteristic polynomial of the same operator and the
same coprime residue factors; the projectors act integrally
on each K_h. The common graph edges therefore individually
preserve each K_h as *automorphisms* by the same normalized
unit conditions. Since C_ij K_j = K_i and also C_ij K_j = K_j,
all K_h coincide with one lattice K.

## 4. Recover the physical lattice and conclude

Use the D1221 basis normalization relative to K, independently
at the three physical vertices. L_0,…,L_3 span the reference
physical lattice K⁴ with inner coordinates in K, while all
R_h together span the dual frame (their integrally glued,
split channel tests are those of D1202/D1204/D1206). From
L_h K ⊆ Λ and R_h Λ ⊆ K for every exterior h, we get the two
inclusions Λ=K⁴ in that reference. D1221 §§3–4 apply verbatim:
an infinite component would make an entire inner subtotal polar
regardless of its seven-product expansion; at finite vertices
all normalized channels split and an atom loss would give an
inner algorithm of length below seven. Both are impossible.

Thus taking all 48 inner gauges independently, even allowing
unbounded Laurent gauges on all 32 anchors, does not create a
direct atom-zero specialization of the outer D887 chart.
The remaining viable way to improve the length through this
family is a refactor that changes multiple outer block subtotals
or exits the outer chart; this theorem does not rule those out.

**Replay:** `verify-D1223-DPS48-common-unit-anchor-graph.json`
SHA256 `e4b28818c60f282c2fb37907c0ff6a9ec7e66c073127ec06727fdaa8500389b1`.
D1221 is pinned at
`4333823fdc20ff66c99eb1405ad1b575ed08ca0f0724bb213f158ac908253f27`;
it supplies the operator chart and polar subtotal arguments.
