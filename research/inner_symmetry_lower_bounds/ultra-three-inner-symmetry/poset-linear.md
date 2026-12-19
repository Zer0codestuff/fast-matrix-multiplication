# Exact symmetry cost of arbitrary shared-index incidence patterns

Partition the shared coordinate space of ordinary MM(m,n,c) into blocks
V_i of dimensions d_i, indexed by a finite poset. Let the symmetry group
be all invertible block matrices with an arbitrary block from V_j to V_i
when i≤j, and zero otherwise. The diagonal blocks are independently
invertible, and the action on the two inputs is dual. This includes
full linear groups, block diagonal groups, full flags, and arbitrary
sparse height-two incidence patterns.

All ranks below refer to **reduced active projective support** in the
native field, with arbitrary nonzero term weights. Put

    a_i=Σ_(j<i) d_j,     b_i=Σ_(j>i) d_j,
    H_i=a_i+b_i+2d_i,    H=max_i H_i.

For every q≥3 the exact constrained rank R satisfies

    mc · q^(H−3) ≤ R ≤ mc · Σ_i q^(a_i+b_i) C_q(d_i)
                  ≤ (3/2) mc · (#blocks) · q^(H−2),                  (1)

where C_q(d) is the exact scalar pairing count of the
[full linear group](full-linear.md): C_q(1)=1, and for d≥2 it is
L_0(d) if the characteristic divides d, L_1(d) otherwise. Thus

    log_q(R/(mc)) = H + O(1+log_q(number of blocks)).

This gives the leading exponential rate for any family whose H
dominates the logarithm of its block count, with explicit uniform
two-sided bounds in all other cases. One block gives H=2n; a chain gives
H=n+max_i d_i; an antichain gives H=2 max_i d_i. For a height-two
poset of singleton blocks with maximum comparability degree Δ,
H=Δ+2. Its symmetry group can have q^{Θ(nΔ)} elements while the
formula overhead is polynomial in n when Δ=O(log n).

The lower bound also holds for the border closure of formulas with
the specified stable support and term budget. The upper bound is exact.
It uses only nonzero native weights, not a support padded with
zero-weight lines. This is a fixed-symmetry result, not an unrestricted
rank bound.

## Lower bound from the local three-level subgroup

Choose a physical shared coordinate in block i. Restrict both inputs
to that coordinate, obtaining the ordinary m by c outer-product tensor.
Each full symmetry orbit has one output line and contributes at most
one to the output flattening rank. Hence at least mc orbits contribute.
For any such orbit choose a term and one row/column pair of its input
coefficient matrices that are nonzero on the selected coordinate.
The term orbit projects onto the corresponding projective
vector–covector pair orbit. In particular both of the pair's
central block vectors u_i,v_i are nonzero.

The group contains all maps on the predecessor sum W_-, the center
V_i, and successor sum W_+ of the form

    [ I  X  Z ]
    [ 0  g  Y ],
    [ 0  0  I ]

acting trivially on the remaining blocks. The X,Y,Z blocks are
unrestricted because the poset is transitive. Write a,d,b for these
three dimensions, and split the vector and covector into -, center, +
parts. To count we may use the unipotent matrices with g=I,
then vary g separately.

* **u_+=v_-=0.** The central pair has the ordinary GL_d orbit. The
  maps X,Y move u_- and v_+ independently throughout a- and
  b-dimensional affine spaces. For d≥2 there are at least
  q^(a+b)L_0(d) lines; for d=1 the central pair orbit has size one.
* **u_+≠0, v_-=0.** Now u_+ fixes the vector representative's
  scaling. With g fixed, Y changes (u_i,v_+) by
  (Y u_+, −v_i Y). Their only relation is the scalar compatibility
  from pairing v_i with Y u_+, so this map has image dimension
  d+b−1. Its sufficiency is elementary: prescribe Y on the line
  u_+ and then the v_i values on its complementary basis vectors.
  The Z block moves u_- freely. The nonzero v_i fixes the covector
  scaling. Vary g to change the line of v_i in
  (q^d−1)/(q−1) ways. The resulting orbit size is at least
  q^(a+b)L_1(d). The case v_-≠0,u_+=0 is dual.
* **Both u_+ and v_- nonzero.** They fix both scalings. Vary X,Y
  to move the two central components independently (2d free
  directions). With X,Y fixed, Z moves the outer components by
  (Zu_+,−v_-Z), with exactly one compatibility relation, hence
  a+b−1 free directions. The orbit has at least
  q^(a+b+2d−1) lines.

Components in incomparable blocks do not reduce these counts:
the chosen subgroup fixes those components. The used fixed
nonzero components determine the projective scalings in the relevant
fiber counts. All four cases give at least q^(a+b+2d−3), using
L_0(d)≥q^(2d−3) for d≥2. This proves the left side of (1). For a
border family the projected output flattening rank is a closed
determinantal test, with the same orbit-length lower bound for
each formal contributing orbit.

## Upper bound: exact lifting without zero weights

For one output coordinate, start with the exact full GL_d pairing
formula on each center block i. Replace each central vector/covector
line pair by its full orbit with arbitrary predecessor and successor
entries. The u support is in the principal down-set of i, and v in
its principal up-set; both center entries remain nonzero under the
whole group. Hence these enlarged families are exactly stable orbits.
Distinct center blocks give distinct supports, and each orbit has
q^(a_i+b_i) times its central size.

In each section over one fixed central dyad, represent the extra
entries in raw affine coordinates. Their uniform dyad sum is zero
if a_i+b_i>0. To check this, each varying coordinate is separately
linear, the field has zero sum of its elements when q≥3, and the
constant term repeats a multiple of q. Terms involving one
predecessor and one successor coordinate factor into two zero
coordinate sums. Give the section a constant nonzero weight and
add the original central weight at the single point where all
extra coordinates are zero. Choose the constant to avoid canceling
that weight (q≥3 has two nonzero choices). When there are no extra
entries use the central weight as is. Thus every line remains
active, and the sum is the desired original dyad. Repeat for
each output coordinate with a separate output line. This proves
the middle bound in (1). The final bound follows from
C_q(d)≤L_1(d)<(3/2)q^(2d−2) for d≥2, with the d=1 case immediate.

## Native binary classification: exactly when a finite support exists

Over F2 every nonzero scalar is one, so reduced projective
support invariance implies literal permutation of the weighted
terms. A finite decomposition exists **if and only if**:

* every block has dimension one or two;
* every block of dimension two is isolated (incomparable to all
  other blocks); and
* the comparability graph on the singleton blocks is a matching
  plus isolated vertices.

The full GL_d result excludes d≥3. A comparable block of size
two, or two predecessors/successors of a singleton, contains a
rectangle of elementary shears with common image or common
kernel and two independent other coordinates. A mixed predecessor
and successor also implies such a rectangle by transitivity.
It suffices to rule out the common-image three-coordinate group

    {I+t E_12+s E_13 : t,s∈F2}.

Restrict to its three active shared coordinates; the dual case
follows by swapping the two inputs. In a moving orbit, if any
second-factor covector has nonzero first coordinate, it changes
under every nonzero (t,s), so the orbit has four lines. Modulo
the first coefficient direction e_1, the first factor is
constant and the sum of the second factors is zero by linearity.
If all second covectors have zero first coordinate, the second
factor is fixed; a size-two or size-four orbit again sums to
zero after that quotient. A fixed term has every first
coefficient vector in span(e_1) and also projects to zero.
Thus any literal weighted-invariant tensor maps to zero after
the quotient of its first input. The target does not. This
proves impossibility, including for literal border limits.

Conversely, an allowed group is the direct product of copies
of GL_2(F2) on isolated size-two blocks, binary two-by-two
transvection groups on comparable singleton pairs, and trivial
actions on the remaining vertices. The exact native formulas
for each pairing exist:
[three terms for GL_2(F2)](full-linear.md), and
[two terms for the binary transvection](transvections.md).
Sum them over components. This proves existence but not a
general sharp count in the allowed multi-output case.

## Exact scalar example: the complete flag (Borel subgroup)

For the scalar dot product (m=c=1), with all n blocks singleton
in a chain, an exact finite minimum improves the upper bound.
Let p=char(F_q), q≥3. At n≥3 the answer is

    (n−floor(n/p)) q^(n−1).                                            (2)

The proof of (2) uses scalar output and does not assert the
same exact formula after multiplying by mc.

For a vector/covector line pair, let a be the last nonzero
vector position and b the first nonzero covector position.
The upper triangular group is transitive on each such pair
type with fixed incidence. Send the vector line to e_a.
Its stabilizer has zeros above the diagonal in column a,
but can vary every other permitted entry freely. Thus it
normalizes the covector suffix with just the distinction
whether coordinate a vanishes. For a=b the orbit has
q^(n−1) lines. For a>b, putting ℓ=a−b+1, the orbit has
q^(n+ℓ−3) lines if incident and (q−1)q^(n+ℓ−3) otherwise:
choose the q^(a−1) vector lines of that type, then normalize
the first covector entry and decide the covector entry at a.
For a<b there is no diagonal contribution.

A used incident orbit contributes a zero-sum diagonal vector
on its interval of ℓ vertices, so it can be expressed using
at most ℓ−1 adjacent edge differences. A nonincident orbit
can use at most ℓ−1 such differences and a single unit
vertex vector. Their orbit sizes pay this many units of
q^(n−1): q^(ℓ−2)≥ℓ−1 and (q−1)q^(ℓ−2)≥ℓ when
ℓ≥2, with the singleton a=b of unit cost. After merging
equal edges or vertex vectors the cost only decreases.
The selected adjacent edges partition the path into
components of consecutive vertices. A component of size
b contributes b−1 edges; it also needs a unit if b is
not divisible by p, because edge differences sum to zero.
At most floor(n/p) components have size divisible by p.
This proves the lower bound in (2).

To attain it, partition into consecutive p-vertex runs
and a leftover of fewer than p singleton coordinates.
On a p-run the all-ones vector is the sum of its adjacent
differences with successive weights 1,2,...,p−1. Realize
each difference using the single incident orbit with
a=b+1. Normalizing the overlap coordinate to t, the
two-by-two central dyad is

    E_(a,b) + t(E_(b,b)−E_(a,a)) − t² E_(b,a).

Choose core weights by three-point interpolation with
moments (0,1,0), scaled for the desired edge. There is at
least one additional free affine coordinate when n≥3.
In each fixed t fiber, start with a nonzero constant
weight on the other coordinates (its tensor sum is zero),
and make the core weight correction at their zero point.
This yields a full active orbit with the exact matrix
difference, not just its diagonal. For singletons use
the nonincident unit orbit from the general upper bound.
The total is exactly (2).

At n=2 and odd characteristic the optimum is 2q, as in
(2). At q even ≥8 it is q: choose core weights
t^(q−2)+a+bt with moments (0,1,0), avoiding zeros in the
two-parameter choice. The native F4 exception is **five**:
weights a+t+t², a∉F2, give moments (0,1,1) and one
additional fixed off-diagonal term corrects the result.
A lone active incident orbit cannot attain the identity:
its required moment equations force weights a+t², which
vanish once in F4. The other length-four orbits cover
only one diagonal coordinate; any other nonfixed orbit has
length at least twelve. This proves the exception is exact.
At q=2 and n=2 the Borel is just the previously covered
two-term transvection case.

## Replay

Run `poset_linear_test.py | cmp - poset-linear-audit.json`.
It verifies the complete lifted pairing formulas for several
posets and their native group generators, enumerates all
pair orbits in two small three-level local subgroups, and
checks the optimal scalar Borel active formulas including
the F4 exception. The exponential bounds and scalar lower
theorem follow from the arguments above, not from finite
orbit sampling.
