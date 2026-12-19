# A transvection separates projective symmetry from weighted symmetry

Let K contain a finite subfield F_q of characteristic p. On one shared
index of ordinary matrix multiplication let

    T = {g_t=I+tN : t∈F_q},     N=E_12,

act on the first input coefficient vectors and dually on the second;
the output is unchanged. Let the shared dimension be at least two.

**No exact bilinear algorithm of any length has its actual weighted
rank-one tensors permuted by T when q≥3.** This remains true for
limits of literally invariant decompositions. Nevertheless for shared
dimension two and characteristic two, the exact minimum with
**projective term-set invariance only** is

    q m c   for MM(m,2,c),                                              (1)

including q=2. The positive algorithms have distinct, active
projective lines and do not use zero-weight placeholders. In odd
characteristic the dot product MM(1,2,1) instead has exact projective
minimum **2q**. Whenever q≥3 no globally minimum-length ordinary
matrix multiplication decomposition can have this projective symmetry:
its simple tensors would be linearly independent and therefore
weighted invariance would follow.

## Weighted nonexistence on a single shared index

A nonzero t stabilizing a projective pure term fixes each factor line.
The scalar on that line must have pth power one, hence is 1. Its
first coefficient vectors are therefore killed by N and its second
vectors by the dual N. All t then fix that term. Every other orbit has
q lines. A weighted-invariant multiset is a sum of actual orbit sums,
allowing repeats. In a moving orbit the input factors transform as
U+tNU and V−tVN in column and row conventions (independently applied
at each outside index). Thus the orbit sum is a polynomial tensor
sum of degree at most two in t. For q≥4 the sum vanishes. For q=3
only degree two can survive, and both its first and second factors
are in the fixed subspaces because N²=0. Fixed orbit terms are also
in these subspaces. Matrix multiplication is concise in both
inputs, and the fixed subspaces are proper. This contradiction proves
the result. The linear condition of lying in the fixed subspace also
holds on the closure, independently of any scalar poles in a family.

For a minimum-rank algorithm its simple tensors are independent:
a dependence would let us change the weights and delete a term.
If the target tensor is invariant and its independent projective
term lines are permuted, uniqueness of the coefficients forces the
actual weighted tensors to be permuted. This explains the claim
about ordinary rank optimizers. Over F2 projective invariance of
the **reduced active support**, after combining all duplicates,
already implies literal invariance, since there is just one nonzero
scalar. Padding a support by canceling repeated terms is not
active support.

## Sharp projective count in characteristic two

Specialize the first matrix to have only its second inner column
nonzero, and the second matrix to have only its second inner row
nonzero. The result is a plain m by c outer product. The first
projected factor is constant around each orbit (its second
coefficient is unchanged by g_t). The output factor is unchanged too.
Thus a moved orbit contributes at most one simple term after
specialization and a fixed orbit contributes zero. At least mc
moving orbits of size q are required, proving (1)'s lower bound.

To attain it, apply the following 2-dimensional pairing formula on
each output coordinate separately. For a rank-one 2×2 coefficient
matrix M, its conjugation orbit stands for one orbit of ordinary
scalar products between the two matched linear forms.

* If q≥8, choose M_0=E_21. Then M_t=E_21+tI+t²E_12 in
  characteristic two. Start with weights t^(q−2), which have the
  zeroth, first and second moments (0,1,0) in F_q. Add a+bt:
  these three moments stay unchanged. For each t the pairs (a,b)
  that cause a zero weight form one affine line of q points.
  The q lines have pairwise intersections (two equations with
  distinct slopes) and cannot cover F_q². Choose a pair in their
  complement. Thus every weight is nonzero and the orbit sums to I.
* If q=4, take M_0=E_11+E_21, a rank-one matrix. Its conjugate is
  M_0+t(I+E_12)+t²E_12. Take weights a+t+t² for a∈F4\F2: they
  never vanish, and their moments are (0,1,1), giving the identity.
* If q=2, with that same M_0, the two weights 1,1 yield I.

These expressions give active supports of q distinct lines per
output entry. For q≥4 they explicitly separate a finite projective
minimum from nonexistence of any weighted-invariant algorithm.

For an odd q and just one output scalar, every fixed rank-one
matrix is a multiple of E_12. In any moving orbit M_t, the
lower-left entry and the trace are independent of t. If the
lower-left is nonzero, combining just this orbit with fixed terms
can give I only if its weights sum to zero, which would force
trace zero instead of two. If the lower-left vanishes, rank one
forces at least one original diagonal to vanish and then it
vanishes on the whole orbit. So two moving orbits are needed.
Take the orbits of E_11 and E_22. Choose the same nonzero weights
on both, equal to one except that one weight is two. Their sum
is one, and their off-diagonal entries cancel between the two
orbits for each t. This gives exactly 2q products. No odd-q
formula for general m,c is claimed here.

## The same obstruction for common conjugation

Now act by the *same* g_t on all three vertex spaces of square
matrix multiplication, as simultaneous conjugation in the trace
form. If q≥4 there is again no literally invariant decomposition
of any length. This time the full orbit tensor can have degree
as high as six, so use a single fixed evaluation. Use the trace
pairing to represent each factor by a coefficient matrix, and
evaluate at the matrices

    A=[N,E_21]=E_11−E_22,     B=I,     C=E_11.

The target trace is one, in every characteristic. If a term line
is fixed by the family, its coefficient matrices commute with N.
The first evaluation vanishes, since tr([N,E_21]M)=0 whenever
[N,M]=0. All other orbits have q lines as in the one-axis proof.
Under simultaneous conjugation any coefficient matrix changes to

    M+t[N,M]−t² N M N.

The quadratic part pairs to zero with A or C, because N M N
is a multiple of N, and both A and C pair to zero with N.
The middle evaluation is constant since B=I. Thus each moving
orbit evaluation is a polynomial of degree at most two in t,
whose sum vanishes. Every weighted-invariant tensor is in the
kernel of this fixed linear evaluation functional. The target
is not, even in the border closure. The argument also covers
longer trace cycles by setting all additional inputs to I.
For a rectangular multiplication, synchronized 2-dimensional
subblocks on all three vertices suffice: restrict to those
subblocks, which commute with the action.

For base fields F2 and F3, embed the order-q² transvection family
into the full linear group on four coordinates by regarding
two F_(q²) dimensions as four F_q dimensions. After scalar
extension to F_(q²) the physical representation splits as two
invariant two-coordinate blocks, one carrying g_t and the other
g_(t^q). Restrict all inputs to the first block; the tensor
becomes ordinary 2×2 multiplication and the weighted term
permutation descends (zero images can be dropped). Since q²≥4,
this is impossible. The same extension argument applies to
full symmetry at the shared index alone. Thus full linear
conjugation over F2 or F3 forbids literal algorithms for n≥4;
over F2 the reduced projective support condition is also
impossible. No impossibility is implied by just the order-two
transvection on two native F2 coordinates.

## Reproduce

`transvection_test.py` checks the moment identity, all exact
dot-product coefficients, all projective action permutations,
and the weighted obstruction in small finite fields of orders
2,3,4,5,7,8,9. It also checks the explicit scalar-extension
splitting of the embedded four-coordinate transvections in
characteristics two and three. The proofs, not the finite
enumerations, establish the general conclusions.
