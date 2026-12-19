# Exact exponential rank under the full linear group on one index

Over its native finite field F_q, let GL_n(F_q) act on the shared
n-dimensional index of ordinary MM(m,n,c), dually on the two inputs,
with the output fixed. Require the **reduced active projective support**
of the formula to be preserved. In particular every line in every
used orbit must appear with **nonzero** net weight; adding zero
weights or canceled duplicates does not count.

For q≥3 and n≥2 the exact minimum is

    mc · (q^n−1) q^(n−1)/(q−1)               if char(F_q) does not divide n,
    mc · (q^n−1)(q^(n−1)−1)/(q−1)^2          if char(F_q) divides n.       (1)

For q=2 the answer is 3mc at n=2; no finite formula exists for n≥3
in this model. For n=1 the group is scalar and the answer is mc over
every field. This is an exponential cost of a **specific symmetry**, not
a bound for unrestricted matrix multiplication. Formula (1) permits
weights to change around an orbit. Literal weighted permutation of
the terms does not even admit a formula for the q≥3, n≥2 action
([transvection obstruction](transvections.md)).

## Orbit size and two independent lower bounds

Let α be a vector line and β a covector line on the shared index.
The line pair is **incident** when β(α)=0. The full linear group is
transitive on each of the incident and nonincident pair sets, by
choosing dual bases adapted to the line and the covector kernel.
The orbit lengths are, respectively,

    L_0=(q^n−1)(q^(n−1)−1)/(q−1)^2,
    L_1=(q^n−1)q^(n−1)/(q−1).

Indeed there are (q^n−1)/(q−1) vector lines, and a fixed one is
annihilated by (q^(n−1)−1)/(q−1) covector lines and not annihilated
by q^(n−1). In particular L_0<L_1.

In a term U⊗V⊗W, select a nonzero row of its first coefficient
matrix and a nonzero column of its second. The stabilizer of the
full projective term is contained in the stabilizer of this pair
of coefficient lines, since both outside positions are fixed.
Consequently the orbit of the term maps onto the corresponding
pair orbit and has length at least L_0. All the terms in that
orbit have the same projective output line W. The flattening of
the target across its output has rank mc, so at least mc orbits
are required. This gives mc L_0 independently of characteristic.

Contract the inner indices in the bilinear coefficient tensor:
on a term this replaces its two factor matrices by their
ordinary paired product UV, leaving W unchanged. On the target
it produces n times the m by c outer-product tensor. If n is
nonzero in the coefficient field this again has output
flattening rank mc. Every orbit contributing to this contraction
has a term with UV≠0 and hence has a nonincident row/column pair.
It has length at least L_1. This gives mc L_1 when char does not
divide n. Both lower bounds use arbitrary scalar weights and
do not assume that the full output function is one coordinate
at a time.

## Attainment by full nonzero line-pair supports

It suffices to attain the specified count for a single pairing
I_n; use the same formula on each output coordinate independently.
Each distinct output gives a different orbit.

**Nonincident support.** Normalize each rank-one dyad uv in its
orbit by v(u)=1, and fix one representative u of each image line.
For fixed u its q^(n−1) covectors are an affine (n−1)-space. Their
sum is zero for q≥3: the constant part is repeated q^(n−1) times
and the sum of each free additive coordinate is zero. Start with
a uniform nonzero weight a chosen not to equal −1. Then increase
the weight of each coordinate projector E_ii by one. Their sum
is I_n, and every orbit line still has nonzero weight.

**Incident support when the characteristic divides n.** Normalize
each image line by a fixed u. Its covectors run over the projective
points of the (n−1)-dimensional space u^⊥. It is enough to express
I_n as a sum of dyads u w_u with w_u∈u^⊥, and then realize each w_u
as a sum over all covector lines with nonzero weights.

The first step is always possible: incident dyads span the
trace-zero matrices. They include all E_ij with i≠j, and
(e_i+e_j)(e_i^*−e_j^*) + E_ij − E_ji = E_ii−E_jj. Since n=0 in
the field, I_n=Σ_(i<n)(E_ii−E_nn). Group this expression by its
image lines (some desired w_u may be zero).

For the second step we use the elementary projective-vector lemma:
in dimension d≥2, every vector is a weighted sum of all projective
point representatives with nonzero weights if q≥4, or if q=3
and d≥3. Normalize by making the first nonzero coordinate one.
The sum of all representatives is e_d: every earlier group of
points is an affine space whose vector sum is zero. For q≥4,
choose t∉{0,1,−1}. Starting with all weights one, add −1/t at
e_1+t e_d and +1/t at e_1. This cancels e_d and leaves all
weights nonzero. For q=3 and d≥3, add one at the three points
e_1, e_1+e_(d−1), e_1−e_(d−1)−e_d. Their sum is −e_d and all
updated weights are two. Thus in either case there is a full
support sum for zero. For a desired nonzero vector, scale those
zero-sum weights by one common nonzero scalar chosen so that
adding the desired multiple of its own representative does
not cancel its coefficient. This proves the lemma and attains
L_0 in all these dimensions.

**The two exceptional small fibers.** For n=2 the characteristic
is two. The q+1 incident dyads may be represented by
P_t=(1,t)^T(t,1) for t∈F_q and P_∞=E_21. The required weight
moments on finite t are (0,1,1) for powers 0,1,2, and the
infinity weight is one. At q=2 use all ones. At q=4 choose
w_t=a+t+t² for a∈F4\F2. At q≥8 start with
t^(q−2)+t^(q−3), which has the required moments. Add a+bt:
the moments do not change, and the q affine lines in the (a,b)
parameter plane forbidden by a zero coefficient cannot cover
this plane. They each have q points and intersect in pairs.
This gives nonzero weights everywhere.

For q=3,n=3, a two-dimensional covector fiber can realize every
**nonzero** vector with nonzero weights. In its affine chart
(1,t), t∈F3, plus (0,1), take the first three weights all equal
to realize any (0,±1). To get first coordinate ±1, take two
signs the same and a third opposite. Varying the exceptional
t makes the second coordinate arbitrary. The certificate in
`full_linear_test.py` chooses a nonzero w_u∈u^⊥ for each of the
13 image lines, with Σ_u u w_u=I_3. The four weights in each
fiber are recovered by checking its 16 sign patterns. Thus
all 52 lines are active in the exact F3 formula.

## The binary nonexistence cases

Over F2 every nonzero scalar is one, so permuting distinct active
projective lines is precisely literal permutation. At odd n≥3,
every trace-active orbit has length divisible by L_1, which is even.
Since its trace contraction is constant on the literal orbit, all
orbits trace to zero. The target traces to the nonzero outer
product (n odd). At even n≥4, the group contains the transvection
family obtained from a two-dimensional space over F4 by
restriction of scalars on four physical coordinates. After
extending scalars and restricting to one invariant two-dimensional
summand, literal invariance is impossible by
[the transvection theorem](transvections.md). The n=2 formula
above is literally invariant over F2.

## A sharp field-extension effect for shared dimension two

Keep the same action of GL_2(F_q) (not the whole group over the
coefficient extension), with coefficients in any field K containing
F_q. For q odd the exact projective count is

    mc · q(q+1)       if F_(q²) is not contained in K,
    mc · q(q−1)       if F_(q²) is contained in K.

For q even and q≥4 the count stays mc(q+1). For q=2 the count
is 3mc without F4 and 2mc with F4.

To see the pair lower bounds, identify the projective group with
PGL_2(F_q) acting on the projective line of K. If a nonrational
point t is fixed by a nonidentity fractional linear transformation
over F_q, it satisfies a nonzero polynomial of degree at most two.
Thus it is a quadratic point; the stabilizer of a quadratic point
is the nonsplit torus of order q+1 (the invertible F_q-linear maps
on F_(q²) given by multiplication, modulo F_q scalars). Any other
nonrational point has trivial stabilizer. A nonincident pair with
only rational lines has orbit q(q+1); a pair with a nonrational
line has orbit at least q(q−1). Use the trace contraction for
odd q. When q is even, use the unrestricted output flattening:
rational incident support has q+1 lines, and q(q−1)≥q+1 for
q≥4. For q=2 the minimum orbit has size two when F4 is present,
and three otherwise.

To attain the smaller size in a splitting field, take the idempotent
P onto one eigenline of multiplication by a generator of F_(q²)
over the other. The stabilizer is the quadratic torus, so the orbit
has q(q−1) lines. The orbit is closed under P↦I−P, since the base
field Frobenius swaps the two lines. Sum the two terms in each of
these opposite pairs to get I. Assign all pairs nonzero weights
whose sum is one: for q odd give each pair weight one and increase
one weight by one (q(q−1)/2 is zero in the field). For q=2 there
is just one pair. This is a reduced active support, not a formula
padded to its formal orbit closure. For instance the minimum for
one dot product drops from 12 to 6 on extending F3 to F9.

## Verification

Run `python3 -B full_linear_test.py | cmp - full-linear-audit.json`.
The code constructs both orbit types over several finite fields,
including the exceptional F3 example, checks the complete coefficient
matrix and exact support permutations under linear-group generators,
and regenerates the nonsplit-torus field-extension examples. The
nonzero weights and finite certificate are supplied as exact field
arithmetic. The proofs establish (1) at all dimensions, not only
at the tested sizes.
