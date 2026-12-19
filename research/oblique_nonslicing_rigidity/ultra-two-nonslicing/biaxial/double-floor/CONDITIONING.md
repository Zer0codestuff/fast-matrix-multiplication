# The sharp call-count versus conditioning tradeoff

For the wrapper model in [the exact pairing theorem](README.md), group
coefficients as

    S = Σ_i K_i⊗Y_i,   h=mp,   rank(K_i)=r_i,   rank(Y_i)≤b_i<n.
    R=Σ_i r_i.

Every call must be proper on the contracted axis. If R≤h, the reshuffled
identity is not even a border limit over any field. If R>h, put d=R−h.
For each nonnegative integer q with qd<h:

* Over R, any sufficiently small operator-norm residual ε forces
  Σ_i ||K_i||_2 ||Y_i||_F ≥ C_q ε^(−q). This is a uniform inequality
  for arbitrary real wrappers, not only for parametrized paths.
* Over **every** field, a Laurent family with residual O(t^k) must have
  a term K_i⊗Y_i with pole order at least qk.

Thus at the fewest border calls the necessary exponent can grow
linearly in the target row count. The norm is on the reshuffled
coefficient operator, not on roundoff of an implemented circuit.
All multiplications are ordinary matrix products.

## Proof: compress a diagonal operator and count Krylov directions

First normalize each nonzero Y_i (Frobenius norm 1 over R; minimum
entry valuation 0 over a Laurent field) and compensate in K_i. Discard
zero terms. Choose linear contractions f,g in the contracted factor
such that f(I_n)=0, g(I_n)=1. Require both f(Y_i),g(Y_i) to be uniformly
bounded away from zero over R, or to be units over the Laurent field.
The choice exists; see the quantitative details below. Write
S_f=Σ_i f(Y_i)K_i, S_g=Σ_i g(Y_i)K_i. For small residual S_g is invertible.
Replace each K_i by K_i'=S_g^(-1) g(Y_i) K_i. Then

    Σ_i K_i' = I_h,      Σ_i d_i K_i' = M = S_g^(-1) S_f,
    d_i = f(Y_i)/g(Y_i).

The change only multiplies the real norm by a bounded constant and
preserves the Laurent valuation. In the corresponding setting M
has norm O(ε) or valuation at least k, and |d_i| is bounded below
or d_i is a unit.

Factor each K_i'=P_i Q_i with width r_i; concatenate and stack into
P,Q. Then PQ=I_h, so R≥h. With D=diag(d_i I_{r_i}), M=PDQ.
The complementary projection I_R−QP has rank d, so write it ZW of
width d. Put U=PDZ, and let W_i denote the columns of W in block i.
Then the block equation is

    d_i K_i' − M K_i' = U W_i Q_i.                            (1)

Indeed (d_i I_h−M)P_i is block i of PD(I_R−QP). If d=0,
P and Q are square inverses, and M is similar to D. This is
incompatible with M=O(t^k) or real ||M|| below min_i |d_i|.
For d>0, the column span of U,MU,...,M^(q−1)U has dimension≤qd<h.
Choose a row ℓ annihilating it, of Euclidean norm one over R or
of minimum valuation zero over the Laurent field. By iterating (1),

    ℓ K_i' = d_i^(−q) ℓ M^q K_i'.

Now use Σ_i ℓ K_i'=ℓ. In the reals this forces the sum of norms
of the K_i' to be at least (min|d_i|/||M||)^q (if M=0 and q>0,
there is no approximation). In the Laurent field it forces at
least one K_i' to have valuation≤−qk. The primitive normalization
of Y_i makes that precisely the pole order of K_i⊗Y_i.
Nothing assumes the K_i factor across the two outer axes.

### Uniform contractions and explicit constants

Over R let β=max_i b_i<n, let L bound the number of calls, and let
Δ=sqrt(1−β/n)/(8L sqrt(n²−1)). The traceless projection of each
norm-one Y_i has Frobenius norm at least sqrt(1−β/n), since
|tr Y_i|≤sqrt(β)||Y_i||_F. A standard Gaussian in dimension n²−1
has length at most 2sqrt(n²−1) with probability≥3/4 by Markov.
It simultaneously avoids absolute inner products smaller than
sqrt(1−β/n)/(4L) with all the projected Y_i with probability≥3/4
by the one-dimensional Gaussian density bound and union bound.
Its normalization supplies a Frobenius-norm-one f with
min_i |f(Y_i)|≥Δ. Contraction of an operator by f in its inner
matrix factor has norm at most sqrt(n), by decomposing f into
its singular vectors and bounding the trace norm.

Take g_0(Y)=tr(Y)/n and g=g_0+τf with τ∈[-1,1]. Excluding
|g(Y_i)|<Δ/(2L) removes total interval length at most 1, so a
permitted τ exists. Also |g(Y_i)|≤2 and ||S_g−I||≤(1+sqrt(n))ε.
If ε≤1/[2(1+sqrt(n))], then ||S_g^(-1)||≤2, ||M||≤2sqrt(n)ε,
|d_i|≥Δ/2, and ||K_i'||≤4||K_i|| in the normalization.
Consequently one can take

    C_q = (1/4) [Δ/(4sqrt(n))]^q.

Over a native Laurent field K((t)) use, for the proof only, an
infinite residue extension if K is finite. The constant term of
each primitive Y_i is nonzero and still has rank<n by the
determinantal equations, so is not a scalar identity. A constant
f annihilating I_n and a constant g with g(I_n)=1 each avoid
finitely many proper (affine) hyperplanes. Their evaluations
are units, and S_g and its inverse are integral. Extending the
residue field does not change any original entry valuation.

### More than one call must be large

For each integer q≥1 with qd<h, the terms of size at least
(C_q/L) ε^(−q) must have total outer rank at least h−qd.
The Laurent version says the terms of pole order at least qk
must have total outer rank at least h−qd. This does not claim
that every term has a pole of that order.

To see this, remove the high-weight terms by compressing H away
from the sum of their images, of dimension at most r_high.
Over R compress orthogonally; over a Laurent field choose an
integral change of basis with integral inverse that makes the
saturation of their image the first coordinate subspace. Such a
basis exists by Smith normal form over K[[t]]. Project to the
remaining coordinates and restrict to the corresponding section:
the identity stays the identity, the residual norm/valuation
does not worsen, and all high-weight terms are gone. The new
dimensions h', R' satisfy h'≥h−r_high and R'−h'≤R−h=d. If
r_high<h−qd the same lower bound applies with exponent q to the
remaining terms, contradicting their individual limits. This
uses the actual ranks, so bounding them by the primitive outside
areas yields corresponding counts.

## Sharp full tradeoff on an infinite family

Take D=m/a (an integer), p=c, n≥D+1, and uniform calls of format
(a,n−1,p). Use any L with D<L≤2D, and let s=ceil(D/(L−D)).
Then the optimal real conditioning exponent is exactly s−1.
More precisely, the infimum of Σ_i||K_i||_2||Y_i||_F over real
L-call approximations of operator residual≤ε is
Θ(ε^(−(s−1))) as ε→0. The unavoidable maximal pole/error-order
ratio (as an infimum) for Laurent approximations is also s−1 over
**every** field. This ratio is attained already at first-order residual
if the field has at least s+1 elements. Attainment of the ratio in
smaller native fields is not required for the infimum claim.

For the lower bound h=mp and each outer rank≤ap, so R−h≤(L−D)ap
and (s−1)(R−h)<h. For the upper bound split the D outside row tiles
into L−D groups with sizes differing by at most one. A group of
size u≤s gets u+1 calls, satisfying (u+1)(n−1)≥un. Allocate their
contracted slots cyclically as in [the proof](README.md); each
coordinate occurs in u of those calls. In this group take nodes
x_i=α_i t with distinct fixed α_i in the native field, instead of
the more conservative x_i=t^i. Lagrange weights on u nodes have
poles of order u−1, and the outside maps have nonnegative powers.
The residual is O(t) and the component mass is O(|t|^(−(s−1)))
over R. All input and output maps are sandwiches. At L=2D
ordinary coordinate tiling is exact (constant coefficient mass).

For any smaller native field, instead take distinct monomial nodes
x_i=t^(k+i−1) in each group. All nodes vanish to order at least k,
so the moment residual is O(t^k). Each node difference vanishes
to order at most k+s, so no pole exceeds (s−1)(k+s). Let k
grow to get the same infimum s−1 with a bounded additive overhead.
This argument also gives a native formula without adjoining constants.

In particular, at D+1 calls there is a border algorithm, but
real error ε requires mass Ω(ε^(−(D−1))) and *every* Laurent
construction of accuracy O(t^k) needs at least one pole of
order (D−1)k. Exact wrappers need 2D calls. This statement
does not follow from a lower bound on the number of multiplications
in an unrestricted scalar algorithm.

## Exact finite-field correction at the minimum budget

At exactly D+1 calls, the [native pole theorem](../native-pole/README.md)
determines the additive overhead at every residual order: it is
Σ_(j≥1) floor(D/q^j) over F_q and zero over infinite fields.
It also upgrades the minimum-budget real bound from a statement
about the largest terms to a statement about every call.

## Independent local replay

`python3 -B biaxial/double-floor/conditioning.py` checks (1) and the
iterated recurrence with exact matrices at multiple ranks. It also
checks all moments/coefficient orders and the sharp pole count for
the grouped constructor over Q, F_11, F_13, and F_17, including every
intermediate budget for D=2,...,9. Separate common-denominator
checks confirm the additive overhead over F_2, F_3, F_5. The proof, not sampling, gives
the lower bound. No external dependencies or publication.
