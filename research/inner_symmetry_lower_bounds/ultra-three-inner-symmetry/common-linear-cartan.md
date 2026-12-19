# Full common linear conjugation has exact exponential base q⁴

Fix a native finite field F_q of characteristic at least five.
Let a **single** GL_n(F_q) act by the same conjugation on all
three factors of the ordinary multiplication trace tensor
T(A,B,C)=tr(ABC). Let R_com(n,q) be the least number of terms in
an exact formula whose reduced active projective support is
preserved. The weights on a line are not required to be permuted.
For n≥3,

    q^(4n−12) / [4(q−1)^3]  ≤  R_com(n,q)  ≤
    [n choose 2]_q q^(2n−4) |PGL_2(F_q)| (s²+3s) + 1,
    s=(q^4−1)/(q−1).

In particular, **log_q R_com(n,q)=4n+O(1)** with absolute error
bounds independent of n and q in this range. A common group
therefore differs from three independent full linear groups,
for which the leading exponent is
[6n+O(1)](independent-linear.md). It also differs from literal
weighted symmetry: [already one transvection family forbids
every such literal algorithm](transvections.md). The upper bound
here uses coefficients in F_q itself and **nonzero weights on
every active projective line**. It does not result from closing
a support and assigning zero weights to the new lines.

## Lower bound: three independent matrices modulo scalars

Use the trace pairing to identify each coefficient space with
Mat_n. Project all three coefficient factors modulo the scalar
line and pass to their exterior cube. The resulting tensor is
nonzero: evaluate its full alternation on the traceless test
matrices E_12,E_23,E_31; the three cyclic orders give one, and
the three reverse orders give zero. This evaluation is three,
nonzero in the coefficient field. Thus some simple term has
three coefficient matrices independent modulo scalars.

We bound the dimension of their common matrix centralizer by
n²−4n+12. If one of the matrices is not scalar plus rank one,
its largest eigenspace over the algebraic closure has dimension
at most n−2. Indeed an (n−1)-dimensional eigenspace has a unique
eigenvalue of that multiplicity (n≥3), so by Frobenius that
eigenvalue lies in F_q. The centralizer dimension is the sum
of squares of the Jordan-column lengths counted across
eigenvalues: the commuting maps between two Jordan blocks of
the same eigenvalue have dimension the smaller block size,
and between different eigenvalues dimension zero. Those column
lengths sum to n and are at most n−2, giving at most
(n−2)²+4 for n≥4, also a valid bound at n=3.

Otherwise subtract the three scalars and write the independent
rank-one residuals as u_i v_i. Let a be the dimension of their
joint image span and b the dimension of their joint row span.
Then a,b≤3 and ab≥3, so a+b≥4. An endomorphism X commuting with
all residuals satisfies Xu_i=η_i u_i and v_iX=η_i v_i. The
kernel of this linear list of three scalars consists of maps
killing the image span and landing in the annihilator of the
row span. The centralizer dimension is therefore at most
(n−a)(n−b)+3≤n²−4n+12.

A projective stabilizer can rescale each coefficient matrix by
an element of F_q^×. For any one of the (q−1)³ scalar choices,
the solutions, if any, form a coset of the common invertible
centralizer. Thus an active orbit has at least the claimed
size, since |GL_n(F_q)|≥q^(n²)/4. This uses no literal weight
assumption, and does not rely on reconstructing any other
terms in the formula.

## Local span: only two-dimensional splittings and scalar swaps

A **local splitting** is V=P⊕Q with dim P=2. A matrix supported on
it acts arbitrarily on P and kills Q, with image in P. We show T
lies in the linear span of:

1. pure three-factor tensors whose matrices are supported on
   the same local splitting;
2. tensors with a scalar identity in one factor and two matrices
   supported on a common local splitting;
3. the all-identity tensor.

Here and below orbit maps under simultaneous conjugation are
understood via the trace dual pairing; replacing conjugation
by its inverse leaves the same action and splitting families.

### Symmetric part

Rearrange coefficient rows and columns, identifying the space
with End(V^⊗3). Then T is the three-cycle permutation operator,
its reversal is the other three-cycle, and

    T + T_rev = Σ_(σ∈S3) P_σ − I^⊗3 − Σ_(transpositions τ) P_τ.

The row/column symmetric operator ΣP_σ lies in the span of
(u v)^⊗3 for rank-one matrices u v: its separate row and column
spaces are symmetric powers, each spanned by pure cubes via
the usual three-variable polarization (3! invertible).
Equivalently each multiset of three basis labels contributes
the symmetric row vector times the same symmetric column
vector, with multiplicity the product of repeated-label
factorials. Any rank-one matrix u v is supported on some
local splitting: choose a two-plane P containing u on which
v is nonzero and a complement Q contained in ker v. Each
transposition operator is a sum of E_ij⊗E_ji with I in the
remaining factor, again supported as required.

### Alternating part

Use the exterior cube of Mat_n, with the usual alternating
embedding back into the tensor cube. The wedge-coordinate
image of T is three times the sum of

    F_ij = (E_ii−E_jj) ∧ E_ij ∧ E_ji                  (i<j),
    C_ijk = E_ij ∧ E_jk ∧ E_ki + E_ik ∧ E_kj ∧ E_ji  (i<j<k).

The F_ij are already local. Write H_ij=E_ii−E_jj and
X_ij,k=H_ik∧E_ij∧E_ji. Direct expansion gives, for distinct
i,j,k and D_ij,k=ad(E_ik) ad(E_ki) applied to F_ij,

    D_ij,k = F_ij + X_ij,k − X_jk,i − C_ijk.

Cyclic summation cancels the X terms. Because three is
invertible, it expresses C_ijk in the span of the F terms
and their double derivatives. Each such derivative is in the
span of actual conjugates of local wedge tensors over F_q:
conjugation by I+tN with N²=0 is M+t[N,M]−t²NMN. For the
first shear N=E_ki, the wedge throughout has degree at most
two: no quadratic parts occur and only two entries change.
Its first derivative is the sum of E_ki∧E_ij∧E_ji and
H_ij∧E_kj∧E_ji. For the second shear E_ik, the first of these
has degrees at most (2,0,1), the other at most (1,1,1).
Thus the second polynomial has degree at most three. Four
field evaluation points recover the derivatives by linear
interpolation. They are linear combinations of genuine
shear images of local wedges. Under the alternating embedding
each such wedge gives only pure tensors on the same splitting.
Since 2 and 3! are invertible, the symmetric and alternating
parts together prove the local span assertion.

## Full nonzero supports over the native field

The span alone would allow zero-padded supports. To make
every active line genuinely nonzero, first note this local
linear claim: **every** 2×2 matrix is a weighted sum of all
invertible projective 2×2 lines, with no zero weights.

Indeed partition those lines into orbits of left multiplication
by I+tE_12. Each orbit has q lines: fixing an invertible matrix
up to a scalar would force I+tE_12 to be scalar. Choose a raw
invertible representative M and use the actual representatives
M+tE_12M along the orbit, whose sum is zero in F_q. Choose a
basis of Mat₂ consisting of invertible matrices, e.g.
I, diag(1,−1), E_12+E_21, E_12−E_21. Express the desired matrix
using these four, rescaling the coefficients to the raw
representatives. An orbit contains at most two of the basis
lines, since its representatives span at most a two-dimensional
space. Within each orbit start with a constant nonzero weight,
which sums to zero there, and add the needed basis corrections.
At most two nonzero choices for the baseline are forbidden.
Since q≥5 there is always a choice leaving every weight nonzero.

For each splitting use a common full support with an
invertible-on-P first matrix and **all** projective nonzero
matrices on P for the second and third factors. To realize
any local tensor with those lines, expand in bases for the
second and third factors and allow coefficients zero in
unused pairs. Each pair asks for a single first matrix,
represented with the nonzero-weight local claim, including
when that first matrix is zero. This is a valid active
expansion of the whole local tensor. An invertible-on-P
first factor has image P and kernel Q and uniquely identifies
its splitting, so the support blocks for distinct splittings
do not overlap. For terms with one scalar factor, do the
same with the first nonscalar matrix invertible on P. These
three support families are disjoint from one another and
from the three-local-matrix family, because n≥3. Omit the
all-identity line only if its scalar coefficient is zero.

There are [n choose 2]_q q^(2n−4) splittings, since a
complement of each fixed two-plane is a linear graph from a
chosen complement. The three-matrix support has |PGL₂| s²
lines per splitting and the scalar supports have 3|PGL₂|s.
All are genuinely nonzero and the common group permutes
them projectively. The line count is the stated upper bound.

## Exact compressed replay

Run `common_linear_test.py | cmp - common-linear-audit.json`.
It verifies the complete trace identity on small square
sizes, not by enumerating billions of native orbit terms
but by regenerating the local-span decomposition and checking
all coefficients. It separately tests full nonzero local
weights on **every** 2×2 matrix over F5 and F7, verifies the
shear derivative and Cartan identities exactly, and checks
the centralizer bound on explicit independent triples.
The local generation rule supplies the complete large active
support without requiring an explicit giant term listing.
The proof of exponential cost does not depend on a benchmark
runtime or on an unrestricted rank result.
