# Arbitrary finite characteristic spectra with universal optimal border cost

This note concerns a fixed rectangular matrix-product resource. It does
not claim a new unrestricted tensor-rank, border-rank, or arithmetic
exponent record. All products are ordinary matrix products.

## Main theorem

For **any finite set S of primes** there is a uniform primitive call shape
and one target ordinary matrix product with these properties:

1. In every field, the minimum number of **border** calls is the same
   dimension bound L. This works over the native field's Laurent series,
   even for the smallest finite fields, and with separate input AND output
   sandwich maps.
2. The exact primitive-call cost equals L **if and only if** the field's
   characteristic is not in S. The failure in a selected characteristic
   holds even if arbitrary linear output decoders are allowed. The exact
   constructions may differ between good fields.
3. In a selected characteristic, the exact cost with contracted
   coordinate projections has a sharp additive premium over L, which can
   be made arbitrarily large. This is a fixed-coordinate claim, not a
   quantitative premium for unrestricted contracted maps.
4. Even with this one-shot characteristic dependence, the asymptotic exact
   call rate of the tensor powers is L over every field.

The empty spectrum is obtained by ordinary coordinate decomposition.
The proofs below are constructive. For example, a single forbidden prime
29 already follows from the Paley bases of orders 348 and 812 (the exact
projector denominators are 87 and 203, with gcd 29). A single target with
outer side 2,436, inner side 2^811 and arbitrary other outside side has
border and exact volume thresholds separated precisely in characteristic
29. This large example is given by formulas, not by explicitly expanding
its exponentially many calls.

## Universal Laurent decomposition at the volume bound

Write the target format as (m,n,p); let a divide m and c divide p.
With an unchanged outside leaf shape (a,c), allow arbitrary contracted
leaf widths b_i≤n. A border composition exists over **every** field iff

    Σ_i a b_i c ≥ m n p.

Necessity is the dimension of the reshuffle from the
[outside/contracted projection lemma](../contextual/README.md): each call
has reshuffled rank ≤a b_i c, and determinantal rank inequalities are
closed under limits. No condition on the field or on the output decoder
is needed for that lower bound.

For sufficiency let M=m/a, C=p/c, and D=MC. Concatenate D copies of the n
physical contracted indices in cyclic order. Hand them out consecutively
to the calls, with capacities b_i, clipping the last used call and padding
its unused slots with zeros. Each call sees each contracted index at most
once; each contracted index sees exactly D distinct calls. Let S_j be its
support of calls, and let x_i=t^i for i=1,2,… in K((t)). These nodes are
distinct in **every native field**, even if its constant field is small.

Index outside group pairs by h=i+Mj (0≤i<M, 0≤j<C). For call i define the
rank-one (at group scale) outside operator

    K_i=(1,x_i,…,x_i^(D−1)) · (x_i^(D−1),…,x_i,1)ᵀ.

Both factors split as a product of an M-vector and a C-vector because
x^h=x^i·(x^M)^j, and the reverse exponents factor in the same way. Inflate
by I_a and I_c. This is therefore a true separate sandwich even at the
output. For each call i active in context j (i∈S_j), use contracted diagonal
weight

    λ_ij = [∏_{h∈S_j, h≠i}(x_i−x_h)]⁻¹.

Each Y_i is just a weighted coordinate selection of rank at most b_i;
the weights can be placed in either input sandwich. For a fixed contracted
coordinate, the outside group matrix entry (u,v) is

    ∑_{i∈S_j} λ_ij x_i^(u+D−1−v).

Lagrange interpolation gives moments zero for exponents less than D−1
and one at exponent D−1. For a higher exponent s, the same moment is the
coefficient of X^(D−1) in X^s modulo ∏_{i∈S_j}(X−x_i). It belongs to
`t^(s-D+1) K[t]`, by the recurrence of that monic polynomial: its j-th
coefficient is divisible by t^j. Thus the group matrix is exactly lower
triangular with diagonal one and strict lower entries vanishing at zero.
Its limit is identity, with no negative powers in the sum. The Laurent
poles are all confined to individual wrapped calls.

This also proves minimum ceil(mnp/(abc)) border calls with uniform width
b≤n under a|m and c|p. In exact synthesis over the same fields, those
conditions alone do not suffice. The gap below is therefore not caused by
insufficient border dimension or by a small base field lacking enough
constant interpolation nodes.

## Isolating any odd prime, with two rational formulas

Fix an odd prime ℓ. Use Dirichlet's theorem twice, to choose primes q₁,q₂
satisfying

    q_i≡3 (mod 8),     q_i≡ℓ−1 (mod ℓ²).

Let d_i=(q_i+1)/4. After choosing q₁, also require q₂≡1 modulo every other
prime factor of d₁. The congruences are compatible with a reduced residue
class; gcd(d₁,d₂)=ℓ. This standard arithmetic existence step is the only
unbounded prime-selection fact used here. The underlying Hadamard matrices
are the Paley matrices described and checked in the [prime atlas](../primecontexts/README.md).
Their orders m_i=q_i+1 satisfy v₂(m_i)=2.

For each design use the full sign-group orbit of its orthogonal context.
Each ray's occurrence count is m_i/s_i, with s_i a power of two, so is
divisible by ℓ. Split a ray's occurrences into groups of ℓ. There is one
rank-one outside projection per group and an ℓ-coordinate contracted
projection on its associated occurrences. This gives a volume-exact
(m_i,n_i,p) realization from (1,ℓ,p) calls, n_i a power of two.
The even sign-code lattice described in the prime atlas removes the factor
4 from the projector denominators: all pair inner products are multiples
of 4, every ray is in `L₀={x∈Z^m: u·x≡0 mod4 for all used rays u}`, and
x↦u(u·x)/4 preserves L₀. Hence this formula works over Z[1/d_i].

Move the two formulas to the same shape: take m=lcm(m₁,m₂) by repeating
independent coordinate row blocks of each design, and n a common multiple
power of two by concatenating its contracted blocks. Both formulas use
the same primitive (1,ℓ,p) and the same count mn/ℓ after this inflation.
In every field of characteristic different from ℓ at least one of d₁,d₂
is invertible, so one of these formulas works. In characteristic ℓ,
partial trace of the saturated product projections would give
ℓ·ΣK_i=n I on the outside space, impossible because n is a power of two.
The denominator witnesses may differ with the field; there is no assertion
of a single formula over Z[1/ℓ] for every prime.

For prime two, use the [D₄ exact selector](../contextual/README.md), with
denominator two and inner size nine. For prime ℓ in any finite chosen set,
append ordinary exact inner slabs of length ℓ. This changes n by a multiple
of ℓ and preserves its nonzero residue at the bad prime. Chinese remaindering
lets us make each n coprime to every chosen prime. Tensor the wrappers
(with the last outside dimension kept fixed or inflated at the end).
Primitive width becomes B=∏_{ℓ∈S}ℓ, total n is coprime to B, and L=mn/B.
Each good field has a successful exact tensor product formula, and trace
forbids exact L in every bad field. The universal Laurent rule gives
border L over every field for the very same instance.

## Sharp additive coordinate premium, and asymptotic exact rate

First concatenate r copies on the inner index with r chosen so r n≡−1 mod B.
Then L=m r n/B is still integral and remains the border optimum in every
field. In a bad characteristic each full-width contracted coordinate
projection has zero trace. Since the trace of the target has outside rank
mp and each outside map rank ≤p, at least m calls must have nonzero trace.
Each loses ≥1 unit of contracted rank. Consequently the budget is at least
L+m/B. Ordinary slicing attains this bound (r n≡−1 mod B), with rank-one
outside rows and padded last B-lane blocks. Since B|m, this premium is
integral; row replication or tensor powering makes it unbounded. The lower
bound does not cover weighted or arbitrarily oblique contracted maps after
there is slack.

For any given target and uniform primitive where the volume saturates,
write T(t)=T+O(t) for the universal wrapper. Its tensor powers are still
T^⊗k+O(t), using L^k calls of the tensor-powered primitive. Clear the rational
wrappers with a fixed polynomial and a fixed power of t; after powering,
all degrees are O(k). Recover the characteristic-independent leading target
coefficient from O(k) evaluations/interpolation, avoiding the finite set of
poles. Over a finite field, an extension of degree O(log k) has enough
points. Keep the sandwiches when translating back: expand each extension-
valued factor matrix in a base-field basis, then multiply out the four input
factors and the two output factors. This takes at most O(log⁶(k+2)) base
wrapped calls per extension eval. Apply a base-linear coefficient map
sending 1 to 1 after the interpolation, which only changes scalar weights
on the resulting base wrappers. This yields

    L^k ≤ E_k ≤ O(k log⁶(k+2)) L^k

for exact calls, with O(k) instead of O(k log⁶(k+2)) over infinite fields.
The upper bound is valid with output sandwiches. Allowing an arbitrary
linear decoder absorbs its two factors, giving O(k log⁴(k+2)) instead.
Thus the root rate is exactly L in every field despite arbitrary finite
one-shot failure spectra.

## Offline audit

From `ultra-two-nonslicing/`:

```
python3 -B biaxial/universal-border/replay.py
python3 -B biaxial/universal-border/spectra.py
```

The Laurent replay independently expands inverse geometric factors for 36
native-field/shape cases, including unequal widths and two-axis grouping,
and checks 49,302 negative/constant coefficients. It checks the cyclic
incidence counts and hashes the expanded schedules for the existing
12×256 and 48×2,849 examples. The arithmetic replay selects actual Paley
prime pairs and CRT paddings beyond the old atlas (including 29,31,37,43,
101), using trial-division primality and exact integer tests. It does not
materialize the exponentially large call sets in those examples. No external
repository was modified.
