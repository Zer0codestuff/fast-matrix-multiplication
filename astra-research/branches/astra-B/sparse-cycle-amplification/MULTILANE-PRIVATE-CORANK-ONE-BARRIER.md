# A private-tape obstruction: no k+w−1 across k≥2 diagonals for w≥3

This is a local model for the high-width extension, independent of
the cutoff exponent or ring labels. For k distinct rows and k
distinct columns, require their k width-w matched dot products.
Grant arbitrary free correction terms on all offdiagonal input
row–column pairs, and count only private ordered ordinary bilinear
products. Then at least (k+w) private products are necessary if
k≥2 and w≥3, over any field. Width w=2 differs: exactly k+1 is
attainable (the multi-diagonal tape). This is not a bound for
global combinations across more than one specified output batch.

Let (W:F^r→F^k) send each private gate to its output vector,
and (K=ker W). Surjectivity follows from the required diagonal
monomials because free corrections do not touch these blocks.
Fix input/output matched position i. Its r projected gate
dyads (D_{ij}) are w-by-w matrices of rank at most one and
their image under routing is (e_i⊗I_w). For every ℓ, using the
(w,w) matrix-entry equations gives a lift (alpha_i∈F^r)
of e_i with (alpha_i) independent modulo K. Writing each entry
coefficient vector as an appropriate multiple of (alpha_i)
plus a member of K shows that the span (M_i) of the r matrices
(D_{ij}) has dimension at most (1+dim K). It has dimension
at least w, since I_w in it has full rank but a rank-one basis
of size dim M_i could only sum to rank ≤dim M_i. Thus
(r≥k+w-1).

Suppose equality. Then every (M_i) is exactly w-dimensional.
A rank-one basis of a w-dimensional matrix space containing an
invertible matrix has independent left vectors and independent
right vectors: write that invertible matrix as a sum of the w
dyads; a dependence on either side would lower its rank. Thus
after separate changes of basis (M_i) is the space of diagonal
matrices, and its only nonzero rank-one lines are the w generating
lines. Scale each basis dyad so that their sum is I_w. The
coefficient vectors (P_{i,1},…,P_{i,w}∈F^r) of the dyads across
gate coordinates have nonempty disjoint supports, because each
(D_{ij}) is zero or one scalar dyad. Routing sends each
(P_{i,ell}) to e_i. It follows that
({P_{i,ell}-P_{i,w}:1≤ell<w}) is a basis for K.

For j in the support of (P_{i,ell}) with ℓ<w, the coordinate
functional (e_j^T|_K), in this basis, lies on the ℓ-th coordinate
line; for (ell=w) it lies on the all-ones line. These w lines are
pairwise distinct when w≥3 over every field. If j is unsupported
then (e_j^T|_K=0). Therefore the partition of supported gate
coordinates into the w blocks is read off from the projective
classes of the fixed nonzero coordinate functionals on K, and
is *the same*, up to renumbering, for every matched position i.
Moreover the ratios of these functionals on any one block
determine the ratios of the entries of its (P_{i,ell}), so
each block's vector is determined up to a nonzero scalar
independently of i. Thus the span of the w (P_{i,ell}) is
the same for all i. Its image under W cannot be the different
lines Fe_i for k≥2, contradiction. At w=2 the two lines
coincide (K dimension one), permitting the known exact tape.

Separate observation about the C892 RS partition scheme: if each
of w−1 shared partitions gives r_ℓ symbol classes and distinct
positions agree at most once, then (r_ell r_j≥k) for distinct
axes, by injectivity of the pair of labels. When there are at
least two shared axes this forces the sum of shared class counts
to be at least ((w−1)sqrt{k}) (sum log inequalities, then
AM–GM). The square affine-word construction reaches this bound.
Thus simply replacing that code by partitions with the same
no-double-agreement rule cannot improve the leading private
overhead; genuinely different local algebra would be required.
