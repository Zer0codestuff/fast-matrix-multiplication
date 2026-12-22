# Width-dependent refinement of the characteristic-two private-tape lower bound

In the general private matching-tape model of
MULTILANE-PRIVATE-CHAR2-QUADRATIC-BOUND.md, with w≥3 and
d=r−k private excess, over any field of characteristic two,
```text
  binom(d,2) ≥ k + max(0, binom(w,2)−w)
```
No special form of the private gates is required. The extra term
comes from second compounds, independently of any correction-bank
billing. This is still scoped to the batch: not an unrestricted
tensor-rank lower bound and not a border-rank bound.

## 1. Quadratic relations on the kernel features

Use (D_{ij}=alpha_{ij}I+M_i(k_j)) from the earlier proof.
Over a perfect characteristic-two extension the dimension of all
quadratic evaluations on k_j equals the dimension of those on the
entrywise square roots of k_j (apply Frobenius to coefficient
and evaluation vectors). By the α_i lifting lemma, the latter
dimension is ≥d+k. Therefore the homogeneous quadratics on
(F^d) vanishing on every k_j have dimension ≤(binom d2-k).

Let (T_A:wedge^2 F^w→wedge^2 F^w) be
(T_A(u∧v)=Au∧v+u∧Av), and define the fixed linear operator
subspace (U={T_A+
u I:A,
u}). For every rank-one R and
any scalar a,
```text
  wedge^2(R+aI)=a T_R+a^2 I in U.
```
Also any scalar shift of any matrix changes its second compound by
an element of U, by the same exterior expansion, even for
higher rank. Thus every coordinate of the map
(v↦[wedge^2 M_i(v)] mod  U) is a homogeneous quadratic in the
vanishing space above.

## 2. Lower bound on dimension of compound image

Choose one position i. Its projected dyads R_j=D_ij admit a linear
combination equal to I_w, by selecting its own output. There exist
w among them with both left and right vectors independent:
write this invertible combination as (A,mathrm{diag}(c)B^T)
and use the determinant Cauchy–Binet expansion. Fix such dyads.
For each two of them, evaluate the compound map at the sum of
their kernel features. Mod U, this is the compound of the sum
of those dyads, hence the wedge of their left vectors times
the wedge of their right vectors. The (binom w2) resulting
rank-one operators span a diagonal operator space D between the
two wedge bases. Thus the image span of the compound map has
dimension at least (binom w2-dim(D∩U)).

**Uniform intersection bound** (even-size improvement independently
suggested by C). Under similarity put the domain basis of these wedge
dyads at the standard e_i∧e_j; their target wedge vectors are
g_i∧g_j for some other basis (g_i). Any zero selected pair coefficient
means that (T_A+νI) is zero on that source wedge. For odd w, use
indices of an odd cycle across all vertices: each vertex has two
neighbors, forcing all A offdiagonal entries to vanish, since for
(A_{k,i}) choose a cycle edge (i,j) with j≠k and inspect output
coordinate e_k∧e_j. The diagonal equations (a_i+a_j+ν=0) around
the odd cycle force all a_i equal and ν=0 in characteristic two,
so the operator is zero.

For even w≥4 use an odd cycle on all vertices except v and one extra
edge (v,h), with h chosen so g_v is not proportional to e_h (possible
among the w−1 candidates). Zero on these w selected coefficients
forces every old column of A diagonal, and A e_v in span(e_v,e_h).
The old odd cycle plus the leaf edge force all diagonal entries equal
and ν=0. Thus the remaining operator is a multiple of (T_{E_{h,v}}).
If nonzero, its value on each e_v∧e_j with j distinct from v,h is a
nonzero multiple of e_h∧e_j; because the operator belongs to D,
that value must also be a nonzero multiple of g_v∧g_j. There
are at least two such j. The corresponding two source-output
planes intersect in Fe_h, so g_v would be proportional to e_h,
contrary to the choice. Thus the w selected coefficients determine
every member of (D∩U) injectively. The necessary bound
(dim(D∩U)≤w) holds in both parities.

The dimension of the span of the compound image is the rank of
its coordinate quadratics, by applying any separating linear
functional and polynomial identity over an infinite extension.
It is therefore simultaneously at most (binom d2-k) and at
least binom(w,2)−w, as claimed. At
w=3 this gives no extra term, consistent with the sharp triangular
private construction. One could use fewer edges than a cycle
for specialized choices of the two wedge bases; none are assumed
here.
