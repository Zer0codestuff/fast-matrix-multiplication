# Near-output rank forces both-sided lane-span nonlocality in almost every gate

**Intrinsic constraint on the shape of exact paired gates, not a
general lower greater than E without a restriction.** On any simple
bipartite mask with E specified edges and width w, in any exact
ordered bilinear decomposition of rank R, let d_A(g) be the dimension
of the span of a gate's physical left-vertex lane vectors, restricted
to vertices on specified edges whose right endpoint participates in
that gate. Define d_B(g) symmetrically. Then
\[
           \sum_g d_A(g)\ge Ew,\qquad
           \sum_g d_B(g)\ge Ew .
\]
This holds over every coefficient field. It follows that
\[
   \sum_g(w-d_A(g))\le w(R-E),\qquad
   \sum_g(w-d_B(g))\le w(R-E).
\]
In particular a leading-one formula \(R=E+o(E)\) has
lane direction spans \((1-o(1))w\) on **both** sides of almost
all its paired gates. For any fixed \(\tau>0\), at most
\(2(R-E)/\tau\) gates can have either span at most
\((1-\tau)w\). Since each physical vertex supplies just one
lane vector per gate and input side, this forces almost every
gate to mix a nearly full number of physical vertices on both
sides, not just some high-support exceptional gates. These
are coefficient-span statements, stronger than merely counting
formal nonzero support.

If every gate is localized to at most k<w physical vertices
on at least one side, with the localized side allowed to
vary arbitrarily across gates, then
\[
                        R\ \ge\ \frac{2w}{w+k} E .
\]
For unrestricted alternation of left-anchored and right-anchored
star gates this gives \(2wE/(w+1)\), and for width two it gives
\(4E/3\), independently of the mask's degree, cycles, or
expansion. This is different from the literal bank/matching
lower bounds, from the dense-call comparator, and from requiring
all gates to be localized on the same side. If all left (or
all right) gates are single-vertex, this proof gives the exact
classical lower \(wE\). If left-anchored gates may use only
one physical left vertex and right-anchored gates only one
physical right vertex, upper bound on the other span can also
be replaced by the corresponding vertex degree if it is <w.

## Two edge-labeled matrix restrictions

Let \(\mathcal E\) denote the ordered list of specified physical
edges \(f=(i_f,j_f)\). For the coefficient tensor T, make a
matrix indexed by rows \((e,\ell)\) and columns \((f,r)\), with
\[
                  M_A(T)_{(e,\ell),(f,r)}
                        = T_{a_{i_f,\ell},b_{j_f,r},e}.
\]
It is the \(Ew\times Ew\) identity, since only the matching
requested edge f=e and matching lane r=ell are nonzero.
There is no concatenation of repeated edge outputs because
the mask is simple.

A pure paired gate with output vector c, left vertex vectors
\(u_i=(u_{i,\ell})_\ell\) and right vertex vectors
\(v_j=(v_{j,r})_r\) contributes columns
\(v_{j_f,r}(c\otimes u_{i_f})\). Their span has dimension at
most d_A(g), precisely as defined above. Swapping the lane
indices at the two input arguments gives the other restriction
\(M_B(T)_{(e,\ell),(f,r)}=T_{a_{i_f,r},b_{j_f,\ell},e}\),
again the identity; its pure gate columns are
\(u_{i_f,r}(c\otimes v_{j_f})\). Rank subadditivity proves
both inequalities. If a gate is on ≤k vertices on one side,
its two contributions sum to at most w+k. Summing and
dividing gives the claimed mixed-star lower.

The bounds extend verbatim to border degenerations within
the same restriction (even if localization switches between
terms), since for each nonzero degeneration parameter the
two reshapes have rank bounded by the term-wise caps, and
rank-minor vanishing is closed. For an exact bound on the
*particular* number of low-span gates, use the displayed
deficiency argument; no uniform approximation-to-rank test
for numerical tensors is implied.

As a check of scope, the width-two signed matching shape
with nonlocal private factors is not an all-star formula,
even when some of its bank factors are literal. A heavily
mixed factor on only one input cannot pay for a localized
factor on the other under leading-one paired rank: both
edge-labeled reshapes must be full rank simultaneously.

## Literal edge-slot assignment corollary

The same coefficient identity supplies more than a summed
dimension inequality. For the left mode, each edge can assign its
w lane slots to w **different** actual gates, such that in
any gate the assigned edges have independent left lane vectors
and nonzero participating right vertices. Thus a gate's assigned
edges on this side necessarily have distinct physical left
endpoints, and each gate receives at most d_A(g) assignments.
There is an analogous assignment for the right mode. The two
assignments are not asserted to coincide.

To prove this directly, factor each gate block of M_A into
a column basis of c⊗span(u_i) and its coordinate matrix on
columns (f,r). Concatenate the respective factors, obtaining
the identity as a single matrix product. A nonzero
Cauchy–Binet minor selects Ew internal slots for which the
resulting square coordinate matrix is invertible. Expand its
determinant by the row blocks corresponding to each gate.
Some choice of a disjoint column set for each gate gives
nonzero gate minors. Within one such block, columns belonging
to a fixed edge f are all proportional, and for its column
to be nonzero the corresponding right endpoint must
participate. The nonzero determinant then implies independence
of the assigned u_{i_f}; different lane slots of one edge
cannot be in the same gate. Apply the same proof to M_B.
