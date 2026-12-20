# Exact coverage law for staggered masked outer compositions

Consider a fixed exact outer matrix-multiplication stencil,
with an internal physical colour/coordinate space of
dimension n_l in each axis l. Original block label i in
axis l has maps E_i: Q^{w_i}→Q^{n_l} and
F_i: Q^{n_l}→Q^{w_i} with F_i E_i=I. These need not be
coordinate embeddings, orthogonal maps or shared subspaces
between labels. Fix them once per label, on both adjacent
matrix inputs. The outer identity continues to compose:
the algebraically cancelled off-diagonal stencil monomials
still have matching block substitutions, since those
substitutions do not depend on the product index.

For a target outer term, suppose one physical input factor
must vanish on a rectangle of left row covectors U and
right column vectors V. For every stencil incidence
(i,j) in that factor's support, the contribution is
E_i X_ij F_j times a nonzero coefficient. Since the X_ij
are independent inputs, vanishing on U and V requires,
exactly, one of U E_i=0 or F_j V=0. Indeed if neither side
vanishes, some u in U and v in V admit a choice of one
matrix unit X such that u E_i X F_j v is nonzero.
Thus the possibilities are precisely vertex covers of
the bipartite support graph, one cover per required mask
rectangle. With multiple zero rectangles the cover choices
for the different rectangles are simultaneous.

Aggregate, per original block label, the prescribed
left row subspaces into a span U_i and the prescribed
right column subspaces into a span V_i. The maximal width
of this label is exactly

    n_l − dim(U_i) − dim(V_i) + rank(U_i on V_i).

For necessity, Im(E_i) lies inside Ann(U_i). It meets V_i
trivially since F_iE_i=I. Hence its dimension cannot exceed
dim Ann(U_i) − dim(V_i∩Ann(U_i)), which is exactly the
displayed number. For sufficiency, choose Im(E_i) as a
complement to V_i∩Ann(U_i) in Ann(U_i). Define F_i as the
left inverse on that complement, zero on V_i, and extend
on a complement to their direct sum. This works over Q
and labels can be treated independently. Every smaller
nonnegative width is attainable by subselecting a basis.

When the physical zero rows and columns are literal
coordinates in a shared gauge, the formula is simply
deleting the union of their index sets. A globally fixed
coordinate injection therefore attains the best possible
width among *arbitrary oblique linear embeddings* for each
mask-cover choice in that shared gauge. In particular,
if both of the opposite-half bands charge the same original
short-axis label, their row and column spaces are orthogonal
and that label loses both widths, not just their maximum.
Using an oblique E/F pair cannot evade that penalty.
If several leaves use different incompatible physical
gauges then the general span/pairing formula still holds,
but coordinate optimality in any one leaf basis no longer
automatically follows.

Exact finite search recipe: enumerate the inclusion-minimal
bipartite vertex covers of each target mask rectangle;
combine their label constraints; maximize widths by the
formula; price every other leaf at the same actual
embeddings and use the exact same-mask macro partition as
an additional control. This closes the arbitrary oblique
freedom for a fixed set of target leaf masks under one
shared coordinate gauge, not for unenumerated targets
or arbitrary tensor algorithms.
