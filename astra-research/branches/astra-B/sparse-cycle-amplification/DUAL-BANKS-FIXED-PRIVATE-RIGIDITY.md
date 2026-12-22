# Falsifiers: fixed-factor merge and residual recompression

This concerns only the Hermitian/general matched-slope recipe.
It is not a rank lower bound for the underlying affine incidence tensor.

## No linear deletion with the original input-factor pairs

Inspect A⊗B and restrict to the two noncentral output-coordinate pairs
of one L–Q–C–P path, ignoring its nonedge and central edge. In row and
column input component bases (e1,e2), the three private dyads project as
follows, ordered by edge pair LQ,CP:

     P0: ((−e1+e2)⊗e2,      e1⊗(e1−e2))
     P1: (e1⊗(e1+e2),       −e1⊗(e1−e2))
     P2: ((e1−e2)⊗e2,       (e1+e2)⊗e2).

These are independent over any field: from the first block a relation
forces the P1 coefficient zero and the two other coefficients equal;
the second block's sum then gives a nonzero 2×2 identity. Other paths'
dyads do not enter these blocks: the two outer edge pairs form a
global disjoint partition, and any extra pair touched by a private
product is its central edge or its terminal nonedge. No shared dyad
touches the projected blocks. Therefore any relation between all the
input-factor dyads must annihilate all private coefficients. The
remaining two dyads per center and per terminal bank are independent:
centers and nonedges fall in different coordinate-pair blocks, and the
two within each block are independent, with different pair blocks for
distinct correction keys. The input-factor dyads of the whole shown
algorithm are thus linearly independent. This rules out exact linear
absorption with all A,B factor pairs unchanged; simultaneous changes
of both legs or general bilinear regrouping are not excluded.

## Recomputing the residual tensor while leaving private gates in place

Consider the abstract bipartite graph between q² central banks and the
T used terminal banks, with one edge for every private path, and let
k be its number of connected components (including isolated centers).
For each center the residual carries distinct products p3,p4; for each
terminal, h0,h1. All 2(q²+T) corresponding A⊗B dyads are independent,
as above. The linear map routing their scalars to output coordinates
has nullity exactly k. At an isolated center its one condition is
p3+p4=0. At an incident path, a kernel element also must satisfy
p3−h0=0 and p4+h1=0. Thus the four variables are all set by one common
scalar (with the given signs) on each connected component. Conversely
those componentwise assignments give every kernel element. In
particular residual flattening rank is 2(q²+T)−k, where k≤q².
This is a lower bound for any way of computing just the residual
tensor, even if terminal and center gates are allowed to mix. The
terminal Ω(q^(5/2)) scale cannot be removed by residual recompilation
alone when f is additive. It does not constrain methods that change
the private products and move some corrections into them.
