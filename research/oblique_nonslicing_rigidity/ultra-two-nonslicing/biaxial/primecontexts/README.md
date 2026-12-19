# Matrix-product call resources with exact spectra of characteristics

This packet extends the [binary exact/border construction](../contextual/README.md).
A call is an ordinary (a,b,c) matrix product. Each input can be encoded by a
rectangular sandwich, the linear output decoder can be arbitrary, and one
composition is attempting to compute one ordinary matrix product. These are
fixed-resource results, not scalar-rank or time records.

## Statement of results

For **every nonempty subset S of {2,3,5,7,11,13,17,19}**, there is a uniform,
volume-tight primitive-call instance that works exactly over **every field
whose characteristic is not in S**, and fails exactly at that call budget
over every field whose characteristic is in S. The no-go proof allows
arbitrary contracted maps and arbitrary output decoding. It does not impose
sign equivariance or force coordinate subproducts. Independent finite
certificate code verifies the parameter arithmetic for all **255 subsets**.
The constructions tensor-power at arbitrary prescribed prime exponents; the
minimal common denominator of normalized outside projections over Q is then
exactly the product of those prime powers.

For **S={2,3}** a particularly small simultaneous example is

| Target | Primitive | Border over every field | Exact outside char 2 and 3 | Coordinate-exact in char 2 and 3 |
|---|---|---:|---:|---:|
| (48,2849,p) | (1,6,p) | **22,792** | **22,792** | **22,800** |

Every p≥1 works. Exact unrestricted contracted maps in characteristic two
or three cost **at least 22,793 and at most 22,800**; this packet does not
narrow that interval. More generally the coordinate-exact premium can be
made unbounded while preserving the sharp spectrum. No border claim in the
other forbidden characteristics is inferred from exact obstruction alone.

## The sign-context mechanism

Let H be an m-by-m Hadamard matrix with entries ±1 and first row all ones.
The column rays are represented as bit words with first coordinate zero.
Coordinate sign flips act by addition on G=F₂^(m−1), regularly on these rays.
A context is one orthogonal basis obtained by applying such a sign flip.
Using the **full** orbit of contexts, write s for the stabilizer size of the
original context. Then s divides both m and 2^(m−1) (the stabilizer acts freely
on individual rays), so there are n=2^(m−1)/s contexts. Each ray belongs to
exactly m/s contexts. For each ray u use its outside projector uuᵀ/m and the
contracted coordinate projection on the contexts containing it. The sum
is identity: at each context the m orthogonal projectors resolve identity.
The total call volume is exactly mn. If an odd prime ℓ divides m, it divides
the uniform leaf width b=m/s but not n, hence trace forbids this resource
budget in characteristic ℓ even with entirely different exact wrappers.
This gives an instance for every odd prime: choose a prime q≡−1 modulo 4ℓ
by Dirichlet, and use Paley order m=q+1. If m has other odd factors, this
form alone does not assert a characteristic selector for ℓ in isolation.

**Smaller orbit and leaf width ℓ.** Partition the m base rays into ℓ-tuples.
Let H₀ be the subgroup spanned by differences within each tuple, and keep
only contexts in its orbit. Every H₀ coset meets the base ray set in a
multiple of ℓ. For a ray in such a coset, its occurrence count is this
multiple divided by the subgroup-context stabilizer order (a power of 2);
it is still a multiple of ℓ. Split these occurrences into ℓ-tuples, assigning
one contracted rank-ℓ projection per tuple with the same outside rank-one
projector. The new n is still a power of two and L=mn/ℓ. This supplies
smaller compact certificates without losing the trace obstruction.

For clarity, the Paley witness has top row and left column all ones and
lower block Q−I with Q_ij=χ(i−j), χ the quadratic character over F_q.
For q≡3 mod4 the character matrix is skew; its Gram is qI−J because for
unequal rows the substitution (x−a)/(x−b) gives the sum of χ over all
values except 1, equal to −1. These identities verify the full Hadamard
Gram (q+1)I. The atlas explicitly checks it, including order 28 using
F₂₇=F₃[t]/(t³−t−1); that cubic has no F₃ root and is irreducible.

## Single-prime denominators by a lattice change

For m=2^hℓ with h=2 or 3, the binary span of the base columns is respectively
even or doubly even. All nontrivial columns and pair differences have
weight m/2. For h=3, pairwise support intersections have size m/4 and
are even, so the binary span is orthogonal to itself and retains weight
divisible by four. Thus *any* used rays u,v satisfy u·v≡0 mod 2^h, since
their difference sign pattern has weight divisible by 2^(h−1).

Let L₀ be the lattice of integer x satisfying u·x≡0 mod 2^h for every used
ray u. Every used ray belongs to L₀ by divisibility. Consequently ℓ times
each ray projector, x↦u(u·x)/2^h, preserves L₀. In any integer basis of L₀
its matrix has denominator dividing ℓ, with integral rank-one factors
before scaling by 1/ℓ. This removes every unwanted denominator including
two, even if the original Euclidean coordinates cannot be reduced modulo
two. The transformed identities hold over Z[1/ℓ], so they extend to every
field of characteristic not ℓ. Trace proves that at least one normalized
projector has denominator divisible by ℓ; the construction attains it.

The independently checked Paley orders m=12,20,28,44,104,68,152 give single
selectors ℓ=3,5,7,11,13,17,19 respectively. The base D₄ selector supplies 2.
The (12,256,1) exact example uses 1,024 rank-three calls. Its expanded
3,072-factor rational identity has common denominator three; all 9,437,184
coefficients and three noncommuting-block tests passed.

## Simultaneous spectra and sharp coordinate-exact excess

For a selected prime ℓ, append any number of ordinary inner blocks of
length ℓ: they use m rank-ℓ calls each, one per coordinate row. This raises
n by a multiple of ℓ and preserves exact good fields as well as a bad-field
border witness if available. Choose the integer padding by CRT so that each
new n is coprime to every selected prime. Tensor the wrappers. The combined
primitive width b is the product of the selected primes; the target inner
width n is coprime to b, and the total call count at the dimension bound is
mn/b. The explicit product projections need denominators dividing b, and
partial trace b·ΣK=nI forces every prime of b in their common denominator.
Tensor powers give individual prime powers and the same exact valuation
lower bound. Rank-one outside projectors remain rank one under tensoring.

To make a sharp positive excess, concatenate r complete copies on the inner
index, choosing r so that r n≡−1 mod b. The base comparison remains the
volume budget L=m r n/b, and now the ordinary coordinate packing uses
L+m/b calls. In any forbidden characteristic, trace of the target is
nonzero. A full-width **coordinate projection** has trace b=0 there. Thus
at least m calls must have nonzero trace, since their outer ranks are
at most 1 (or at most p when the outside column side is inflated by p).
Each loses ≥1 unit of contracted rank. Dimension implies L′b−m≥m r n,
so L′≥L+m/b, exactly the ordinary value. This premium grows unboundedly
under tensor powers. For arbitrary contracted maps, the proven lower
bound in a forbidden field is only L+1.

## Characteristic-three border at the volume budget

Use the small subgroup certificate at m=12, n=256. Its four ray orbits
are the cosets of the generated subgroup; each base context contains exactly
three rays per orbit. In characteristic three the 12 base ray projections
have numerator sum HHᵀ=0. For a ray u in orbit α, write one Laurent factor
as

    t⁻¹ ((I+t D_α)u)((I+t D_α)u)ᵀ ⊗ Y_u(t),

with D_α diagonal and Y_u(t) a diagonal contraction supported on the three
incident contexts, weights 1+tγ_j on the corresponding base incidences.
Sign-flip equivariance reduces the constant-term equations to the base
context. If M_α=Σ_{j in orbit α}u_j u_jᵀ, this equation is

    Σ_α(D_α M_α + M_α D_α) + Σ_j γ_j u_j u_jᵀ = I₁₂.

`tangent.py` solves it over F₃: 60 coordinates, rank 43, zero residual.
`verify_border3.py` does not import this solver or its elimination. It
recovers each context's sign translation, builds the explicitly factored
1,024 Laurent calls, and multiplies their binary-sized polynomial
coordinates over F₃. All 147,456 diagonal coefficients are checked; the
other 37,601,280 coefficients vanish structurally because these contracted
matrices are diagonal. The nonzero counts by Laurent degree −1,0,1,2 are
**0, 3,072, 24,064, 26,624**, and degree zero is identity. Thus characteristic
three attains the exact border volume count, without attaining exact cost.
The same witness extends to all fields of characteristic three. The
full-orbit and fixed partitions for 5,7,11 do not demonstrate such a lift;
no general negative or positive border claim is made for those primes.

For the 2/3 table above, pad the binary inner side 9 with two ordinary
indices, and the ternary side 256 with three. Tensoring produces
m=4·12=48, n=11·259=2849, b=2·3=6. In characteristic two use the binary
Laurent witness and the ternary exact construction; in characteristic three
use the reverse. All other fields use the two exact constructions. In both
bad fields volume and trace give the separation; n≡−1 mod 6 makes the
coordinate-exact premium exactly eight. This gives one fixed ordinary
product whose border volume bound is universally achievable but whose
exact volume bound detects a prescribed pair of characteristics.
