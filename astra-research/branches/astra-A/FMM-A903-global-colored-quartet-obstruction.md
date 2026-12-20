# A903: no V-colored 59-product formula for the tied quartet

This supersedes every finite rank cutoff on E from A898–A902. It is
about the four-cell subsystem [0,1,2,4] and assumes only that each
summand has its middle (V) factor in one of the four individual
cell subspaces. No restriction remains on U/W factors, the
intermediate maps, or the rank or support of the correction E.

## Uniform input-restriction lower bound for P=⟨3,2,3⟩

In its two six-dimensional modes view P as multiplying arbitrary
M (3×3) by (x,y) (3×2). Restrict (x,y) to any linear subspace S of
codimension k in the six-dimensional input space. Then

  L(k) = [15,12,11,9,6,3,0]_k

is a lower bound (the weaker 15−3k suffices below). By transpose the
other six-dimensional mode obeys the same bound. The following
proof may pass to the algebraic closure, since rank cannot increase
under scalar extension.

* k=0: rank 15 by Yang. k=1: after separate basis changes in the 3
  and 2 axes, the relation is y_1=0 (rank-one functional) or
  x_1+y_2=0 (rank-two functional). In any presentation eliminate
  three products by projecting the three-dimensional y-output
  variable space into the x-output space along three selected
  factors independent modulo x-output. This is possible because
  the y-output projection has full flattening rank three. The
  remaining output is Mx+B My for some 3×3 B. Further restrict by
  setting independent coordinates of y to zero; y becomes zero
  or −x_1 e_2 respectively. In either case M↦(x↦Mx+BMy) is
  injective: the x_2,x_3 coefficients force columns 2,3 of M to
  vanish, then x_1 forces column 1. Its M flatten has rank nine.
  Hence the original rank was ≥3+9=12. Identical proof with an
  arbitrary M of size 3×2 gives 3+6=9 in a hyperplane of 2×2.
* k=2: write S by independent equations P x+Q y=0, P,Q of size
  2×3. If any v has det(Pv,Qv)≠0, choose a surjection L:K³→K²
  with kernel ⟨v⟩. The coordinate map (x,y)↦(Lx,Ly) is injective
  on S, so is an isomorphism by dimension four. Restrict M to
  N L with arbitrary N of size 3×2; this gives ⟨3,2,2⟩, rank 11
  by Shitov, DOI 10.13140/RG.2.2.29432.61441 (also Yang's ref. 6).
  Otherwise P,Q are pointwise dependent. If one has rank two,
  pointwise dependence makes the other its fixed scalar multiple:
  take preimages of two independent images and then their sum;
  also add a kernel vector to each preimage to see that both
  kernels coincide unless the other map is zero. If both have
  rank at most one with unequal nonzero image lines, generic v
  has both images nonzero, a contradiction. If they share one
  image line, the equation pair is not independent. Hence after
  changing x,y one column is unrestricted and the other is
  constrained to a fixed line. In that case the same y-output
  elimination, followed by setting y=0, gives 3+9=12 directly.
* k=3: if the joint span of the x and y columns is dimension 3,
  the M flatten is injective (9). Otherwise the joint span is
  dimension 2 (dimension 1 cannot contain a three-dimensional S);
  use the 2×2 hyperplane case from k=1 just proved (9).
* k=4: the M flatten gives ≥6 if the joint column span is at
  least two. If it is one, S is the full two-dimensional space
  of both columns in that line, and the output flatten has rank
  six. k=5 gives at least 3 by a nonzero matrix slice of rank ≥1
  tensored with identity on the 3 output rows. k=6 is trivial.

## Apply to the colored transfer

Use A899's exact parametrization: in the common abstract V space,
the color tensors are P_i ± E for one correction E. Write u,w for
its U/W support dimensions, u_i,w_i for intersections with each
individual cell. For fixed i start with a minimum presentation
of P_i±E. The U quotient by U_i has flattening rank u−u_i, since
P_i has vanished there; take that many factor quotient pivots.
Project U onto U_i preserving it, while killing those products.
Independently project W onto W_i/(W_i∩supp_W(E)) so as to vanish on
supp_W(E), extending linearly. This is possible and kills E
entirely, giving a codimension w_i restriction of P_i. Thus

  R(P_i±E) ≥ u−u_i + L(w_i) ≥ 15+u−u_i−3w_i.

Transposing proves ≥15+w−w_i−3u_i. Add both inequalities and sum
all four i. Directness of the U_i and of the W_i gives Σu_i≤u,
Σw_i≤w, so twice the total excess over 60 is at least

  4(u−Σu_i) + 4(w−Σw_i) ≥ 0.

A892 constructs 60 products satisfying the coloring, hence the
colored optimum is exactly 60. A genuine 59-term formula for this
quartet must include at least one V factor off the four spaces.

## Equality stability

Using the full L, let Δ(k)=L(k)−(15−3k)=(0,0,2,3,3,3,3).
For a colored formula of length 60, necessarily u=Σu_i,
w=Σw_i, and all u_i,w_i≤1. Both cell inequalities must be
simultaneously tight; summing their differences gives u=w and then
u_i=w_i cellwise. A nonzero E thus has one U and one W support
line in corresponding cells. Let d be the number of such cells.
Each active color must have rank 15+d−4. The sharper A899 bound
d_U−min(r−d_W,u·w_i)≥−1 forces d≥3. Thus there are only the zero
transfer and the matched-line grids of size d=3 or d=4 at colored
optimality. This is a necessary condition, not existence of a
nonzero optimal transfer.

The A902 recurrence (executed to r=16) is an independent bounded
dimension check, not needed for this proof. A901 low-order Koszul
attempt was not used. Scope: no closure for uncolored V, helper
changes, any other 7×7×9 decomposition, or border rank.
