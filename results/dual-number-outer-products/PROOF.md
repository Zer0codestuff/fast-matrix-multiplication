# Exact first-jet ranks for every two-row outer product

For every field and positive integer b, let J_b be the bilinear map
of two dual-valued left scalars times b independent dual-valued
right scalars, with all 2b dual-number outputs. In scalar tensors,

    J_b = <2,1,b> ⊗ W,   where W is multiplication in K[z]/(z²).

Then

    R(J_b) = ceil(11b/2).

The same lower count holds over every nonzero commutative ring: reduce an exact formula modulo a maximal ideal and apply the field result. The construction is integral, so it attains this count there as well.

This is the unrestricted split bilinear rank, not a lower bound
only under a graded or input-separable algorithm. The construction
is integral and uses no coefficient divisions. The statement concerns
coefficient outer products, not ordinary square matrix multiplication.

The upper bound uses 2b low products. The high outputs form ordinary
2×2 by 2×b multiplication. Apply seven products to each pair of
columns and four to a possible last column. This gives
2b+ceil(7b/2)=ceil(11b/2); it does not need any ordinary rectangular
rank lower bound.

## 1. Forbidden image and a section with values in the retained space

Use A,B for the first/second factor spaces of the base outer product,
with dim A=2, dim B=b. Its output-slice space is S=A⊗B.
For each scalar-jet slot let R=M11, P=M10 and Q=M01 denote the
high–high and two cross blocks of the first–second dyad. Let L
be the span of these dyads for any exact r-product formula.
It contains the 4b-dimensional target slice space, which is in
the kernel of M↦(R,P−Q). Write G for the image and let X be its
first-component projection (dimension d). Let E be its kernel
in the second component (dimension e). Thus d+e ≤ q=r−4b.

Let V⊂B be the span of the second high factors of slots with
both high factors nonzero, and put v=dim V, k=b−v. The M01
projections lie in A⊗V+E: if both high factors are nonzero
Q has second factor in V, and if only the second high factor
is nonzero then R=P=0 and −Q∈E. Since the target M01 slices
include all A⊗B, the quotient map E→A⊗(B/V) is onto.
Fix a direct complement B=V⊕B_ext, a linear section σ of
this surjection, and write E_int=E∩(A⊗V), of dimension e−2k.

Choose a linear graph lift R↦(R,D(R)) of X into G. Subtract
from D the section σ applied to its quotient modulo A⊗V.
We can therefore assume all D(R) lie in A⊗V. For each slot
P−Q=D(R)+E_i with E_i∈E. Slots with first high factor zero
do not contribute to P and will be ignored in all such sums.

We may extend scalars to an algebraic closure for the lower
bound. Choose a first-coordinate functional nonzero at every
actual nonzero first high factor. Normalize these factors to
a(t)=(1,t), absorbing their scales into the other factors.
For each such slot, let b0 be its second low factor and w its
component in B_ext. If its second high factor is nonzero it
belongs to V by definition; otherwise it is zero. Consequently

    E_i = E_i^int + σ(a(t)⊗w),  with E_i^int∈E_int.

If s is the first coordinate of the first low factor, taking
row zero in P−Q and multiplying by a(t) gives exactly

    P = sR + a(t)⊗row0 D(R) + a(t)⊗row0 E_i.

## 2. Symmetry bounds the graph recovery by d−v

Take a target cross slice, whose output coefficients c_i give
Σ_i c_i R_i=0. For normalized first high factors a_i=(1,t_i),
put Z=Σ_i c_i a_i⊗R_i in A⊗X. Because R_i=a_i⊗b_i^high,
Z is invariant under swapping the two A indices. This is
equality of coordinates, not a characteristic-dependent
symmetrization. Its first A-row is zero by the relation,
so its first A-column is zero too. In two A dimensions
only its second row remains, and that row belongs to
ker(row0:X→V). This kernel has dimension d−v: row0 is
onto V since the normalized high–high dyads span X and
their first row gives their right high factors.

Applying I⊗(row0∘D) to Z gives precisely the graph recovery
Σ_i c_i a_i⊗row0 D(R_i). Its entire contribution therefore
has dimension at most d−v, inside A⊗V. Neither a matrix
pencil classification nor any further structure of the
first high rays is needed.

## 3. A quadratic moment, not a second outside bank

Now restrict the target cross slice to A⊗V. We still have
Σ_i c_i R_i=0, and also

    Σ_i c_i a(t_i)⊗w_i=0,

because this is exactly its M10 projection outside V.
In particular Σ_i c_i w_i=Σ_i c_i t_i w_i=0.

Write the V part of row0 σ(a(t)⊗w) as f(w)+t g(w), with
f,g fixed linear maps B_ext→V. In the total V contribution

    Σ_i c_i (1,t_i)⊗(f(w_i)+t_i g(w_i)),

the constant and first moments vanish. The whole section
contributes only (0,1)⊗g(Σ_i c_i t_i² w_i), a subspace of
dimension at most k. This conclusion does not assume any
independence or separation of the correction terms.

The intrinsic errors contribute to A⊗row0(E_int), dimension
at most 2(e−2k). The sR terms live in X (dimension d).
The desired inner cross has dimension 2v. Combining the
four bounds gives

    2v ≤ d + (d−v) + k + 2(e−2k)
       = 2(d+e) − v − 3k.

Thus 2q≥3(v+k)=3b, or r≥4b+ceil(3b/2)=ceil(11b/2).
The algebraic-closure argument for this lower bound also
applies over finite fields; the explicit upper construction
already works over the original field.

## Relevance and prior scope

The motivating input is exact matrix-coefficient arithmetic, not
a cryptographic application. For even b the product count is
5.5b; independent three-product dual multiplications use 6b.
For b=1,2,3,4,5 the optimal counts are 6,11,17,22,28.
The border rank is 4b: the output flattening gives its lower
bound and the length-two approximation of W, used with the
2b-rank base outer product, gives the upper bound.

Ordinary thin matrix multiplication is classical. The lower bound here is for the
specific lifted outer product with shared operands, where
arbitrary split linear forms can mix all coefficient grades
and physical columns. A targeted prior search did not locate
this formula for that exact tensor; no historical-priority
claim is made on the strength of that search alone.


## Ordinary thin multiplication is stable under an arbitrary crossed disturbance

For any positive a,b, let H denote ordinary <a,2,b> acting as
A1 B0^T+A0 B1^T, and let Q range over arbitrary bilinear maps
supported on A0,B0 with a×b outputs. Then an exact identity is

    R(J_{a,b}) = ab + min_Q R(H+Q).

For the lower inequality, take an exact jet decomposition. Its ab
low-output slices are independent. Select ab product labels with
an invertible coefficient minor on those low outputs. Add suitable
linear combinations of the low slices to every high slice so all
selected labels vanish there. The residual high tensor is H+Q
and is spanned by at most the other r−ab products. Conversely
compute H+Q and the ab individual low products; the low products
determine Q by a linear decoder, so subtract it for free.

Consequently the all-width theorem also proves that an arbitrary
such disturbance cannot shorten ordinary <2,2,b>: its known exact
rank is ceil(7b/2), and the perturbed minimum has exactly that
value. This is a restriction on exact rank
under a specified affine perturbation, not a new ordinary
rank count.

For larger a the same symmetric lift gives a lower bound.
Let r_j be the rank of projecting X onto its first j left
rows. Choose the first row normalized as above, so r_1=v.
In the symmetric lift, after the first row is zero, row i
has its preceding i−1 coordinates prescribed by symmetry.
Thus its freedom is at most d−r_(i−1). The outside section
can leave only quadratic moments in the a−1 nonconstant
left coordinates, at most binomial(a,2)k dimensions.
The internal error bank has dimension e−ak and costs
at most a(e−ak). Counting the a v desired inner cross
dimensions yields

    q >= v + (sum_(j=1..a−1) r_j)/a + (a+1)k/2.

In particular, for a≥2,

    R(J_{a,b}) >= 2ab + ceil((2−1/a)b),

and the transposed bound is also valid. This bound alone is
not an exact higher-row formula.

The exact ordinary rank ceil(7b/2) is independently known, for
example from [Shitov's all-field theorem](https://doi.org/10.13140/RG.2.2.29432.61441).
The disturbance result is stronger as a rank-preservation
statement: the lower bound here does not assume that ordinary
thin rank theorem, and choosing Q=0 recovers its lower bound.
The upper formula uses Strassen and classical products only.
