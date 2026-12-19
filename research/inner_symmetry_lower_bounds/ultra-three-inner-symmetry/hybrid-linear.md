# Exact rank for two tied linear frames and a third independent frame

Over its native finite field F_q, q≥3, consider ordinary
MM(n,n,k), with n≥9 and k≥1. Use the same GL_n(F_q) action
on the two n-dimensional vertex spaces and a separate
GL_k(F_q) on the third. The action on an incident input is
dual to its action on the adjoining input. Require the
**reduced active projective term support** to be permuted;
all listed orbit lines must have nonzero net weights.

For d≥2 let

    L_0(d) = (q^d−1)(q^(d−1)−1)/(q−1)^2,
    L_1(d) = (q^d−1)q^(d−1)/(q−1),

the incident/nonincident vector–covector line-pair orbit lengths
from [full-linear.md](full-linear.md). If p is the field
characteristic, the exact optimum is

    E(n) · P(k),                                                       (1)
    E(n) = L_1(n)                    if p does not divide n+1,
           L_0(n)+L_1(n)             if p divides n+1;
    P(k) = L_0(k)                    if p divides k,
           L_1(k)                    otherwise (k≥2);
    P(1) = 1.

In particular the tied part has a new resonance at **n+1**, not
n. At square sizes the exponent of q is 4n+O(1): tying even
two of three frames changes the independent full-group rate
6n+O(1) to the same leading rate as [full common
conjugation](common-linear.md). The theorem is about a specified
symmetry constraint, not unrestricted ranks or exponents.

## The tied-frame evaluation tensor

First suppress the third vertex dimension to one. The target
evaluates y A x, where A is an endomorphism, x a vector and y a
covector. Group the two vector coefficient factors together
and identify them as a rank-one matrix P=u v. With the trace
pairing on the A factor the target is the swap tensor

    J = Σ_(i,j) E_ij ⊗ E_ji ∈ End(V)⊗End(V).

Each term is X⊗P, with P rank one. Write R for the row-and-column
symmetric subspace when the two matrix factors' row slots and
column slots are grouped. It is the product of the two symmetric
square spaces (invariant tensors, not a division by two).
The tensor S_2=I⊗I+J belongs to R, and

    tr_first(S_2) = (n+1)I,   tr_second(J)=I,
    R ∩ (I⊗End(V)) = {0}.

For the intersection, if I⊗X is symmetric in its row slots
then δ_ij X_ab=δ_aj X_ib for each i,j,a,b. Set j=i≠a to get
X_ab=0. The statements also hold in characteristic two.

### Lower bound, including formal support

Tracing the second matrix factor kills all incident pairs
and leaves the nonzero I, so any decomposition uses a
nonincident orbit of size at least L_1(n). This lower bound
holds even with a formal invariant support in which some
weights happen to vanish.

When p divides n+1, suppose a formal support had fewer than
L_1+L_0 lines. It would have a single nonincident orbit of
exactly L_1 lines: its size is a multiple of L_1, and any
further orbit would have at least L_0 lines. Normalize P
by tr(P)=1 on that orbit. The stabilizer of the pair acts by
GL_1×GL_(n−1) in its decomposition into image and kernel.
For the term orbit to have length L_1, this group must fix
the A-factor line projectively. Its elementary unipotents
have p-power order and thus fix that factor literally. They
force the off-diagonal blocks of X to vanish and its
(n−1)-square block to be scalar, so X=aP+bI. Every term in
the orbit has this form with the same a,b when represented
by trace-one P. Put S=Σ w_P P⊗P∈R for the resulting weights.
Then J=aS+bI⊗tr_first(S). The zero intersection above
requires aS=S_2. Since tr_first(S_2)=0 and a≠0, we get
tr_first(S)=0, impossible because J=S_2−I⊗I. This proves
E≥L_1+L_0 in the exceptional characteristic.

### Full native active weights on square-vector charts

For any fixed image line u, normalize its nonincident
covectors by v(u)=1. Their affine (n−1)-space spans the
whole symmetric square via v⊗v: writing v in affine
coordinates gives all polynomial monomials of degree at
most two, and evaluation on F_q is injective for these
polynomials. Similarly, for incident covectors choose a
dense affine chart of their projective hyperplane (dimension
n−2). Its representatives span the symmetric square of
u^⊥. Coefficients on the incident lines outside that chart
may first be set to one and their contributions subtracted
from the desired fiber tensor.

In either affine chart of dimension d≥7, **every** desired
symmetric square vector is obtainable with nonzero weights
everywhere. Partition the chart into parallel affine
two-planes. On one plane the sum of v⊗v is zero: every
monomial in the two free variables has total degree at most
two and its sum over the plane vanishes for q≥3. Choose an
evaluation basis of points with no two in the same plane.
To build it greedily, a nonzero annihilating functional
corresponds to a polynomial of degree at most two, nonzero
at at least (q−2)q^(d−1) points by the finite-grid bound.
Previously used planes cover fewer than q² binom(d+2,2)
points, strictly less than that lower count for d≥7,q≥3.
A point outside both excluded sets increases the rank.
Now write the desired vector on that basis (zero
coefficients are allowed here). Start each affine plane
with a constant nonzero weight, summing to zero, and add
its sole possible basis correction. One forbidden nonzero
baseline can always be avoided. This constructs strictly
nonzero weights on every native chart point, even when the
whole prescribed fiber tensor is zero.

### The correct incident span in all q≥3

In R, the span of incident P⊗P is exactly the kernel of
the trace contraction. Here is a low-degree finite-field
proof, including the small field F3. A linear functional
on R represents a polynomial f(u,v) homogeneous of degree
two in each of u and v. On any fixed u, if f vanishes on all
native v∈u^⊥, then it vanishes on that hyperplane as a
polynomial (degree in each variable ≤2<q after a basis
change). Thus for each fixed nonzero u, its quadratic in
v is divisible by u·v.

The v_i² coefficient of f, as a polynomial of u, vanishes
when u_i=0. Grid interpolation therefore makes it
u_i L_i(u) with L_i linear. Subtract
(u·v)Σ_i v_i L_i(u), leaving a quadratic G with zero square
coefficients in v, still pointwise divisible by u·v. Its
v_i v_j coefficient vanishes whenever u_i,u_j≠0, since
the pointwise linear quotient has zero coefficients on
all active u_i. For q≥4 this already makes that polynomial
identically zero by interpolation on the product grid.
For q=3 reduce the coefficient polynomial modulo
u_i²−1,u_j²−1: only c_ij(u_i²−u_j²) can remain, since
it is homogeneous degree two and vanishes on the grid.
Use c_ji=−c_ij. For distinct i,k,j, take u supported on
i,k with independently chosen ±1 entries. The unique
pointwise quotient's jth coefficient would have to be
both c_ij u_i and c_kj u_k. Independent signs force both
constants to zero. This uses n≥3. Hence f is divisible
by u·v globally. Multiplication by this form is exactly
dual to tracing a matrix factor in R. Taking annihilators
proves the asserted incident span.

### Attainment

If p does not divide n+1, represent S_2 by all nonincident
P⊗P with nonzero weights by the fiber construction, with
tr(P)=1. Their weighted matrix sum is (n+1)I by partial
trace. Replace each first factor P by P−I/(n+1). The result
is J, with one full orbit of length L_1. No first factor
vanishes since n≥2 and P has rank one.

If p divides n+1, S_2 lies in the incident span just proved.
Fill its incident fibers with nonzero weights. Subtract
I⊗I by using I in the first factor and the full nonincident
orbit resolving the second identity pairing, as in
[full-linear.md](full-linear.md). The two supports are
disjoint and have lengths L_0 and L_1. This proves E(n).

For reference, the large-d chart bound is not needed over
q≥5 if only the evaluation construction is desired at
smaller sizes: partition a positive-dimensional affine
chart into parallel lines. Their uniform square-vector
sum is zero since degree two is below q−1. An independent
evaluation basis has at most three points in a line, so
among q−1≥4 possible constants one baseline survives.
This applies to both the nonincident chart and the dense
incident chart for n≥3, and to the nonincident chart already
for n=2. The replay uses this in characteristic five.

## Why the product is exact for the half-coupled action

Regroup T as the tied evaluation tensor times the identity
pairing of dimension k; the two mixed coefficient matrices
connect the tied space and the independent space. Tensor
the two active formulas for (1)'s upper bound. The lines
stay distinct since the two mixed factors split as vector
products across the two vertex spaces. For k=1 this is E(n).

Suppose k≥2. In an optimal formula the two mixed matrices
must each have rank one. To see it, the upper bound is less
than 2L_1(n)L_1(k). If a mixed matrix has rank r≥3, its
term orbit projects onto the full projective rank-r matrix
orbit, of size

    [n choose r]_q [k choose r]_q |GL_r|/(q−1)
       ≥ q^(r(n+k−r))/(4(q−1)).

Already at r=3 this exceeds the upper bound since n+k≥12.
If the maximal mixed rank is two and the other rank is
one or two, at the two independent physical spaces the
orbits project onto the incoming image/outgoing kernel
flags (as in [independent-linear.md](independent-linear.md)).
For ranks (2,1) their product is at least q^(3(n+k)−14)
when k≥3, enough because n+k≥12 and q≥3. When k=2 the
flag in dimension two has q+1 choices (one proper line
and a whole/zero space), giving at least q^(3n−6), also
enough. For ranks (2,2) the coarse product is at least
q^(4(n+k)−24), enough even at n+k=11. These comparisons
use L_1(n)L_1(k)<q^(2(n+k)−2)/(q−1)^2.

With both mixed matrices rank one, the full orbit is an
actual product of a tied-frame evaluation orbit and a
vector–covector line-pair orbit at the separate vertex.
If p does not divide k, trace the separate pairing; the
target becomes a nonzero scalar times the evaluation
tensor, and only nonincident pair orbits survive. Each
contributing orbit therefore costs L_1(k) times its
evaluation length. If p divides k, use any pairing
functional nonzero on the target identity instead; all
orbits cost at least L_0(k) times their evaluation length.
The surviving evaluation lines are covered by the formal
product-orbit projections; their weights may cancel, but
the formal-support lower bound above still applies. Thus
the total count is at least E(n)P(k), proving (1).

Over native F2 with n≥9 there is no reduced invariant
support even for the tied evaluation action. Such support
invariance would be literal. Embed F4 transvections into
four physical coordinates and restrict to one invariant
two-dimensional block after scalar extension, as in
[transvections.md](transvections.md). Evaluate yAx at
A=E_11, x=e_1, y=e_1^*. The target is one. Fixed terms
vanish because their first vector covector annihilates
e_1. Along a moving transvection orbit, that vector
evaluation is constant and the other two evaluations
are at most linear in t (the quadratic conjugation
term is a multiple of N, pairing zero with E_11).
The F4 orbit sum is zero. This contradiction also applies
to the half-coupled product after restricting the separate
vertex to one coordinate.

## Replay

Run `hybrid_linear_test.py | cmp - hybrid-linear-audit.json`.
It verifies the trace resonance and the incident-square
dimension in small fields, an explicit native F5
nonresonant evaluation formula and a native F5 resonant
formula, and every tested coefficient of a full-support
affine-plane interpolation over F3. The classification
and large support lower bounds follow from the proofs,
not from scanning the finite examples.
