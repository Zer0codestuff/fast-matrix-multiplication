# Full common linear conjugation has exact exponential base q⁴

Fix a native finite field F_q with q≥3. Let a **single** GL_n(F_q)
act by the same conjugation on all three factors of the ordinary
multiplication trace tensor T(A,B,C)=tr(ABC). Let R_com(n,q) be the
least number of terms in an exact formula whose reduced active
projective support is preserved. The weights on a line are not
required to be permuted. For n≥4,

    q^(4n−12) / [4(q−1)^3]  ≤  R_com(n,q)  ≤
    [n choose 2]_q q^(2n−4) |PGL_2(F_q)| (s²+s),
    s=(q^4−1)/(q−1).

Thus **log_q R_com(n,q)=4n+O(1)** with absolute error bounds
independent of n and q in this range. A common group differs from
three independent full linear groups, for which the leading
exponent is [6n+O(1)](independent-linear.md). It also differs from
literal weighted symmetry: [already a transvection family
forbids literal algorithms](transvections.md). The upper bound
here uses coefficients in F_q itself and **nonzero weights on every
active projective line**. In the native binary field the reduced
support condition implies literal invariance, which is impossible
for this common action when n≥4 by the embedded F4 transvection
argument.

## Lower bound: two source and two target directions are unavoidable

Identify the coefficient tensor spaces with matrices. Rearrange
the three matrices into their three row slots and three column
slots. Let R be the subspace symmetric under all permutations of
the **row slots alone**, C the analogous column-symmetric subspace,
and S the sum of the three subspaces with a scalar identity in
one matrix factor. We claim

    T ∉ R+C+S.                                                        (1)

Here symmetry means coefficient invariance, not applying a
symmetrizer divided by a factorial. In particular (1) makes
sense in modular characteristic.

Use any unordered set of three distinct labels. For a row
permutation π=(x,y,z), write τπ=(y,z,x) and ρπ=(y,x,z).
On this 6-by-6 chart a tensor in R+C has coefficient r(π)+c(σ)
at row π and column σ (each depends on the fixed unordered set).
A tensor in S vanishes at derangements, where no row and column
position agrees. On σ=τπ the target coefficient is one, and on
σ=τ²π it is zero (choose the trace orientation accordingly).
Thus a hypothetical decomposition implies

    r(π)+c(τπ)=1,      r(π)+c(τ²π)=0.

This forces c(τπ)=c(π)−1 around every cyclic triple. Summation
gives 3=0, already a contradiction outside characteristic three.

In characteristic three, at σ=ρπ only the third slot agrees.
A scalar-factor contribution there depends just on the two
ordered swapped labels (x,y), independently of the fixed
third label z. The target is zero. Consequently
r(π)+c(ρπ)=w(x,y) for some globally defined w on distinct
ordered pairs. The cyclic difference just computed and
ρτ=τ^(-1)ρ imply

    w(y,z)−w(x,y)=2=−1     for each ordered distinct triple.

For fixed y and two distinct choices of x, choose a fourth
label z different from them and y. Hence w(x,y)=u_y is
independent of x. The equation now forces u_z−u_y=−1 for
every distinct pair, which is impossible by reversing the
pair. This proves (1) in all cases. Only the characteristic
three proof requires n≥4.

Now consider any term in an invariant exact formula. If each
coefficient matrix is scalar plus rank at most one, subtract
these three scalars. The change to the pure tensor belongs to S.
If a residual vanishes, or if their common image span has
dimension one, or their common row span has dimension one,
the term is in R+C+S. By (1) some term either has a coefficient
matrix not scalar plus rank ≤1, or its three rank-one residuals
have **both** joint image and row spans of dimension at least
two.

In either case its common matrix centralizer has dimension
at most n²−4n+12. If one matrix is not scalar plus rank ≤1,
its maximal eigenspace over the algebraic closure has dimension
at most n−2. Indeed an (n−1)-dimensional eigenspace has a unique
eigenvalue of that multiplicity, fixed by Frobenius, which would
make the matrix scalar plus rank one over F_q. The centralizer
dimension is the sum of squares of the Jordan-column lengths
over all eigenvalues: between two Jordan blocks of the same
eigenvalue there are the smaller block size commuting maps,
and there are none between different eigenvalues. The column
lengths sum to n and are at most n−2, giving at most (n−2)²+4.

Otherwise write the nonzero residuals u_i v_i, with joint
image and row dimensions a,b≥2, both ≤3. A commuting map X
satisfies Xu_i=η_i u_i and v_iX=η_i v_i. The kernel of these
three linear scalars consists of maps killing the image span
and landing in the annihilator of the row span. The dimension
is at most (n−a)(n−b)+3≤n²−4n+12. A projective stabilizer
can rescale each coefficient matrix by an element of F_q^×.
For each scalar tuple its solutions are a coset of the
invertible centralizer. Hence the term orbit has size at
least q^(4n−12)/[4(q−1)^3], using |GL_n(F_q)|≥q^(n²)/4.
Every line of this orbit must be active.

## Upper bound: two-plane splittings and a single scalar swap

Let W_r and W_c be the kernels of the exterior maps from the
three row slots and the three column slots, respectively.
After the row/column rearrangement, T is the three-cycle
permutation operator. Add one transposition permutation
operator P_(12). On either row or column exterior projection
these two operators give the same exterior identity with
opposite signs. Thus

    T + P_(12) ∈ W_r ⊗ W_c.

This uses only that the intersection of the two kernels
in the tensor product is their tensor product (choose
complements). It holds in every characteristic. The added
swap has a scalar I in its third matrix slot:
Σ E_ij⊗E_ji⊗I. The other two matrices in each summand are
supported on a common two-dimensional coordinate splitting,
including i=j by choosing an additional coordinate.

Each exterior kernel is spanned by pure tensor cubes of
two-planes, meaning all products of three vectors from a
common plane, not just cubes of a single vector. To see it
on coordinates, a repeated coordinate triple is already
in such a plane. For a distinct triple, relations under
adjacent swaps span the kernel on its permutation block.
Each adjacent relation places e_i⊗e_j+e_j⊗e_i in two slots,
which is the polarization of (e_i+e_j)⊗(e_i+e_j) minus
the two repeated terms. Each of the resulting products lies
in a plane with its unchanged third factor. This is valid
in characteristic two as well.

Fix a row plane P. We may choose **only** covector planes
pairing nondegenerately with P: their annihilators Q
then satisfy V=P⊕Q, so the resulting coefficient
matrices act on P and kill Q. To prove this inner spanning
statement, let W be any covector two-plane. If its
restriction to P already has rank two, there is nothing
to do. If it has rank one, take a basis v_1,v_2 with v_2
annihilating P. Choose w_2 whose restriction complements
v_1. The graphs span(v_1,w_2+t v_2) pair nondegenerately
for all t. Any mixed W-basis triple has at most two
occurrences of v_2. Its tensor is the highest coefficient
of a polynomial of degree at most two along this graph,
recovered at three F_q points. The all-v_1 triple is direct.
For an all-v_2 triple, take independent restrictions w_1,w_2
and use the graph span(w_1+s v_2,w_2+t v_2). Its mixed
product with pattern (1,1,2) has highest coefficient
s²t giving v_2^⊗3, recovered by interpolation in each
variable. At rank zero use this same cube trick for each
pure basis triple. A mixed triple in v_1,v_2 comes from
span(w_1+s v_1,w_2+t v_2) with each variable degree at
most two. Three points in each variable suffice throughout,
including over F3. Thus W_r⊗W_c is spanned by pure tensors
whose three coefficient matrices have a common splitting
V=P⊕Q. Subtract the one scalar swap to obtain the target.

## Full nonzero supports over the native field

Every 2×2 matrix is a weighted sum of **all** invertible
projective 2×2 lines, without a zero weight. Partition them
into orbits of left multiplication by I+tE_12. Each orbit
has q lines, with raw representatives M+tE_12M summing to
zero. Choose an invertible basis of Mat₂; one exists since
invertible matrices span (the linear span is an algebra
containing the elementary off-diagonal matrices and
their products). Express the desired matrix in that basis.
A shear orbit contains at most two basis lines, since its
representatives span at most a two-dimensional space.
For q≥4, in each orbit choose a constant **nonzero** baseline
weight avoiding the at most two values that would cause
one of the basis corrections to cancel. The baseline
contributes zero. For F3 use instead I, diag(1,−1),
E_12+E_21, E_12−E_21. These four lines are in distinct
left-shear orbits: the diagonal two have the same second
row line but distinct first-coordinate ratios along it,
and the off-diagonal two likewise, with a different
second row line. Equivalently, making the raw second
rows equal by scaling, their first rows cannot differ by
a multiple of the second row. Thus only one forbidden
nonzero value per fiber, and the same argument works.

For each splitting use a common full support with an
invertible-on-P first matrix and **all** projective nonzero
matrices on P for the second and third factors. To realize
any local tensor with those lines, expand in bases for the
second and third factors and allow coefficients zero in
unused pairs. Each pair asks for a single first matrix,
represented with the nonzero-weight local claim, including
when that first matrix is zero. An invertible-on-P first
factor has image P and kernel Q and uniquely identifies
its splitting, so the support blocks for distinct
splittings do not overlap. For the scalar swap use the
same method with the first nonscalar matrix invertible
on P and the other any local matrix. Its support is
disjoint from the three-local-matrix family because n≥4
and the identity has rank n.

There are [n choose 2]_q q^(2n−4) splittings, since a
complement of each fixed two-plane is a linear graph from a
chosen complement. The three-matrix support has |PGL₂|s²
lines per splitting and the scalar-swap support has
|PGL₂|s. Every line is genuinely nonzero and the common
group permutes them projectively. This is the upper count.

## Exact compressed replay

`common_all_fields_test.py` checks the trace-plus-swap
kernel reduction, constructs all nondegenerate-plane
graph interpolants for the relevant ranks over F3, F4,
F5 and F7, checks the native nonzero-weight filler on every
2×2 matrix over these fields, and reproduces the
characteristic-three distinct-triple contradiction by
finite linear elimination. The verification is compressed:
it does not list billions of active lines. The proofs
give the large support entry-by-entry if desired.

[common-linear-cartan.md](common-linear-cartan.md) records
the independent Cartan/polarization proof in characteristic
at least five, with separate replay.
