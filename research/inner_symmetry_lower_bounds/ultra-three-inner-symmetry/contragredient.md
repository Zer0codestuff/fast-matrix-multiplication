# Inverse-transpose synchronization has a characteristic-dependent exponent

Use ordinary square matrix multiplication over a native finite field
F_q, q≥3. Identify two of the n-dimensional vertex spaces as V and
V*; apply g to the first and g^(-T) to the second. Apply a separate
h∈GL_n(F_q) to the third. This differs from tying the first
two frames by the *same* g, treated in [hybrid-linear.md](hybrid-linear.md).
Let R_contra(n,q) be the least rank with invariant **reduced active
projective support** under this action. Then

    log_q R_contra(n,q) = 6n + O(1)    in odd characteristic,
    log_q R_contra(n,q) = 5n + O(1)    in characteristic two (q≥4).

The constants can be bounded independently of n and q. Thus an
inverse-transpose tie has a field-characteristic transition in the
leading exponential cost of the same specified group action.
The ordinary phase-preserving tie has exponent 4n+O(1) instead.
No unconstrained rank bound follows. Over F2 the reduced support
condition is impossible here for n≥4, as explained below.

## Representation and lower bound

Regroup the standard multiplication tensor as

    J_V ⊗ I_Z,
    J_V = Σ_(i,j) (ε_i⊗ε_j) ⊗ (e_i⊗e_j).

Here the first coefficient factor A has two covector slots on V.
The second and third coefficient factors B,C have vector slots on V
and respectively a covector and vector slot on the separate Z.
A change of the orientation convention just swaps slots. This is
the usual trace tensor after identifying the opposite vertex with
V*: for instance with dimension-one Z the evaluation is a
bilinear pairing of a two-slot A and the two other vectors.

Apply the exterior projection on each of A's two slots and on
the two V-vector slots of B,C. The image of J_V is twice the
identity pairing on exterior squares. It is nonzero in odd
characteristic. Thus some term has a nonsymmetric A coefficient
and nonzero wedge across the V slots in B,C. In particular its
combined covector support S for A (the sum of row and column
spaces in V*) has dimension s≥2, and the sum U of the V images
of B,C has dimension u≥2. In characteristic two apply the
exterior projection to A's slots **only**; its image is still
nonzero, so some term has s≥2, and u≥1 since the two other factors
are nonzero. The missing second dimension in characteristic
two is the source of the difference.

We bound the orbit of this one term. If one mixed factor B,C
has matrix rank r≥3, its two independent vertex actions already
give the full orbit of rank-r projective n-by-n matrices, size
at least q^(r(2n−r))/(4(q−1))≥q^(6n−9)/(4(q−1)).
Otherwise both ranks are at most two. The separate Z action
varies the image/kernel pair with those dimensions, and its
flag count from [independent-linear.md](independent-linear.md)
is at least q^(2n−12).

If A has matrix rank at least four, its congruence orbit alone
has at least q^(4n−16)/(4(q−1)) lines. Indeed identify its
bilinear form with a matrix M, and fix a projective scaling
λ in g^T M g=λ M. Choose four source basis vectors whose
M-rows are independent. Their four images under g have at
most q^(4n) possibilities. In any solution the rows given
by these images and M are still independent (right multiply
by g to see the four original rows scaled by λ). Each
of the other n−4 columns has at most q^(n−4) possibilities
from its four prescribed pairings. Thus the stabilizer
has size at most (q−1)q^(n²−4n+16). Divide the usual lower
bound |GL_n|≥q^(n²)/4. This orbit count multiplies with the
Z flag count because the projection to the A line depends
only on g and the projection to the Z flag only on h.

If A has rank at most three, s≤6, and the mixed ranks give
u≤4. At V map the term orbit to the subspace U and the
annihilator of S, a pair with image dimension u and kernel
codimension s. Their independent-count flag exponent is at
least (u+s)n−u²−s²−us≥(u+s)n−76. The V and Z projected
flags depend on independent group factors, so multiply
their counts. In odd characteristic u+s≥4 and in
characteristic two u+s≥3. This gives respectively the
claimed lower bounds q^(6n−O(1)) and q^(5n−O(1)).
The argument counts a single necessary orbit, so does not
assume scalar weights are invariant.

## Upper bound: only characteristic two needs a new construction

In odd characteristic simply use the three independent
one-index full-support pairing formulas from
[full-linear.md](full-linear.md). Their product support is
also invariant under this smaller group and costs q^(6n+O(1)).

In characteristic two the double exterior projection of
J_V vanishes. Therefore

    J_V ∈ SymInv²(V*)⊗V^⊗2 + (V*)^⊗2⊗SymInv²(V),

where SymInv is the kernel of the exterior map, spanned
by pure squares even in characteristic two. For instance
for i<j, the two ordered identity terms split as
(ε_i⊗ε_j+ε_j⊗ε_i)⊗e_i⊗e_j plus
(ε_j⊗ε_i)⊗(e_i⊗e_j+e_j⊗e_i), and every symmetric
factor polarizes into pure squares. Write N=(q^n−1)/(q−1).
Use two disjoint native supports for the two summands:

* The A coefficient is a square α⊗α of a covector
  line; the two V coefficient lines u,v are **distinct**.
  This family contains N²(N−1) terms.
* The two V lines coincide, giving u⊗u. The A coefficient
  is any projective ordered dyad of covector lines.
  This family contains N³ terms.

Both are stable under the tied group. They realize arbitrary
tensors in their respective symmetric spans **with all
weights nonzero**, as follows. In a finite vector space of
dimension at least two over q≥4, any vector is a weighted
sum of all projective line representatives other than one
specified line, with nonzero weights throughout. Choose
an affine chart ℓ(v)=1 where ℓ annihilates the excluded
line. Give the other lines outside the chart weight one,
and subtract their contribution. In the chart, every
parallel affine line has representative sum zero.
Choose an independent basis of chart representatives for the
desired remaining vector. At most two selected basis
points lie on any affine line. On each line choose a
nonzero constant baseline avoiding these two forbidden
updates, then add the basis coefficients. This gives
nonzero weights everywhere. With no excluded line, use
any affine chart and the same argument.

For the first family, expand the symmetric A component
in all squares, allowing a zero target for unused squares.
For each square, expand the desired V tensor by projective
lines in its first slot. For each such u the remaining
vector is expressible using all lines except u by the
lemma. For the second family expand by V squares and then
by the first covector line, using the no-exclusion
version for the remaining covector. There are no overlaps
between the two full active supports. This realizes J_V
with exactly 2N³−N² terms on the constructed support,
whether or not still smaller exact supports exist.
Tensor it with the native Z pairing formula of cost
q^(2n+O(1)), regrouping the simple factors. This proves
the sharp leading rate 5n+O(1).

In the native F2 field reduced projective support
invariance is literal. For n≥4, embed the F4 transvection
family on four shared coordinates and restrict after
scalar extension to one of its invariant two-dimensional
summands, as in [transvections.md](transvections.md).
Restrict the separate Z coordinate to one dimension. In
the evaluation tensor choose A input e_2⊗e_2 and the
other two inputs e_2^*, e_2^*. Fixed term lines
have their vector factors in ker E_12, so they vanish.
In each moving orbit the two vector evaluations are
constant and the bilinear-form evaluation is at most
quadratic in t. The F4 sum is zero, while the target
evaluates to one. Hence no reduced active support exists.

## Replay

`contragredient_test.py` reproduces the wedge projection checks
over odd and even fields and constructs the entire 225-term
native F4 evaluation formula for dimension two. Every
coefficient and every generator acts as stated. It also checks
the native full-support vector filler in two vector dimensions
over F4 and F8. The analytic orbit bounds prove the leading
rates; no large n optimality is inferred from finite fixtures.
