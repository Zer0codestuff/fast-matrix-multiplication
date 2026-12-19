# The exact characteristic spectrum can depend on which index is contracted

We study a single ordinary matrix multiplication built from fixed-size calls.
An orientation chooses one of its three physical index spaces as the
contracted space. Each of the two inputs must use a separate rectangular
sandwich. The output decoder may be arbitrary linear, or may itself be
required to be a sandwich. The scalar counts of the underlying multipliers
are not addressed by these fixed-resource results.

## The theorem

For any finite set of **odd** primes, independently at each selected prime
prescribe any nonempty subset of the three contracted-axis choices as
forbidden. There is one target format and a uniform primitive
format whose border cost in every field and every orientation is the volume
bound L with **all three wrappers sandwiches**. At the same exact budget
with arbitrary output decoding, the prime forbids precisely the prescribed
choices. At all unselected characteristics (including zero and two), all
choices work exactly. If a selected prime permits one orientation, that
orientation **requires** a nonsandwich output decoder at the volume budget.

The binary single-prime case also realizes any desired subset, and a binary
singleton can be combined with unrestricted odd patterns as noted below.
For binary pairs or all-three exclusions mixed with odd exclusions, the
construction has the compatibility condition below; it does not assert every
possible mixed profile including 2.

### Two partial traces of the exact saturated identity

In the [reshuffled representation](../contextual/README.md), for any fixed
orientation the target is I_H⊗I_V. Write h=dim H for the product of the two
outside sizes, n=dim V for the contracted size, and c,a,b for the analogous
primitive sizes, with b contracted. Exact saturation (L abc=hn) forces
complementary product projections K_i⊗Y_i, of respective ranks ac,b.
Taking the partial trace along V, and separately along H, gives

    b Σ_i K_i = n I_H,       ac Σ_i Y_i = h I_V.

Thus exact saturation is impossible when the characteristic divides b but
not n; it is also impossible when it divides ac but not h. Both obstructions
hold with an arbitrary linear output decoder. A border degeneration does
not require these exact projection equations.

### One prime and one exempt orientation

Fix an odd prime ℓ. Use the [arbitrary-prime selector](../universal-border/README.md):
for two Paley primes q satisfying q≡3 mod 8 and q≡ℓ−1 mod ℓ², the two
localized formulas have denominators (q+1)/4 whose gcd can be made ℓ. Their
shapes are inflated to the same (m,n,1) by repeating outer rows in separate
blocks and repeating their power-of-two contracted context sets. The common
primitive is (1,ℓ,1). The actual values satisfy ℓ|m and ℓ∤n; exact and
border decompositions over the good fields have all three wrappers
sandwiches. Border feasibility in the bad field comes from the field-uniform
Laurent formula, with all three wrappers sandwiches as well.

In the original (n-contracted) orientation the first trace forbids exact L.
In the m-contracted orientation, the outside primitive dimension product
is ℓ but its target is n, so the second trace forbids exact L. In the third
orientation the contracted size is one. The problem then has outside sizes
m,n and unit-row ℓ-column leaves; the elementary triangular cover below
attains the exact volume budget over every field. If its output decoder
could be a sandwich, permuting the trace factors would produce a sandwich
wrapper in one of the forbidden orientations. Hence a nonsandwich output
decoder is essential in the exempt orientation.

### A simpler unit-outer triangular decoder

Lay out all outside cells in row-major order. Assign each leaf its
consecutive interval of contracted-output labels of length ≤n, where n is
the target's physical number of columns. A leaf touches either one row or
two adjacent rows. Take their sum as row encoder and use the natural column
labels (distinct within any such interval) as the column encoder. Each
measurement is matched to its allotted physical cell. A row-boundary
crossing may introduce one extraneous term from the adjacent row at the
same column. At most one leaf straddles a given boundary. In any fixed
column, the off-diagonal graph is an oriented subgraph of a path with no
opposite directed pair; it is acyclic. Subtract earlier dependencies in
topological order. The decoder uses only additions/subtractions and works
over any ring supporting the component products. Unequal unit-row leaf
widths also work, with clipping/padding of the last leaf for a cover.

The exact local 18-call (4,1,9) instance in this directory passed all 1,296
coefficient equations and three noncommuting-block tests with denominator
one. Modulo two its decoded matrices include calls of row-span dimension
two, impossible for a sandwich decoder on a one-row leaf. Rotating the
same target/primitive to either other contracted axis is forbidden at 18
in characteristic two by the projection trace, even with arbitrary output
maps. The corresponding 18-call border works in all three orientations.

### Single forbidden orientation instead of a pair

Inflate the exempt outside axis of the basic selector from 1 to ℓ while
keeping its primitive width 1. In the good fields, repeat its known exact
sandwich construction on the ℓ coordinate columns. The prime now divides
the target dimensions on both sides other than its primitive ℓ axis. Trace
still forbids contraction on that latter axis. In each other orientation
the primitive contraction width is one; split into ordinary contracted
slices, and apply the exact unit-outer triangular decoder to each. Thus the
modified instance forbids just one contracted choice.

For ℓ=2, the base (4,9,2) from (1,2,1) has 36 calls at the dimension bound.
Only the middle axis is forbidden in characteristic two. Its two allowed
orientations have explicit 72-product integral factors at denominator one,
with all 5,184 coefficient checks and three noncommuting-block tests each
passing. These factors demonstrate exact composition with free output
decoding, not a scalar-product saving over classical multiplication.

### Compose the spectra without allowing primes to interfere

For each selected odd prime ℓ, choose its two Paley primes also satisfying
q≡1 modulo every other selected odd prime. All the congruence classes remain
reduced (ℓ, 8, and the other primes are coprime). The common m=q+1 row
inflation then contains ℓ but none of the other selected odd primes; n is
a power of two. Put the primitive ℓ at whichever physical axis S should
carry the selected bad divisibility and the target factor m at the other
forbidden physical axis T. For a singleton use the extra ℓ-sized target
axis above. For a profile that forbids all three, use two original
selector factors with the same T and the two different values of S. Tensor the
permuted wrappers, multiplying shapes and budgets coordinatewise. Each
selected odd prime has the prescribed source/target divisibility flags
without contamination from the other factors. This guarantees precisely the
claimed obstructions by the two traces above.

For actual exact feasibility in an exempt orientation, use the triangular
unit-outer decoder on the one relevant ℓ-factor (contracted side one), and
exact sandwich constructions on every other factor because their
characteristics are good. Tensor products of the input sandwiches remain
sandwiches, and arbitrary output decoding is preserved in the tensor
product. For border feasibility, tensor the full-sandwich Laurent families;
there is no divisibility requirement on the resulting three coordinate
ratios. For the optional prime 2, put its even target dimension on a
common axis T. It can coexist when all odd selectors can put their even m
on this same axis (T lies in each forbidden set). Pad the binary context
size by even multiples so it is coprime to all chosen odd primes; pad the
odd context sizes by odd multiples of their own primes, avoiding the other
primes as needed by CRT, so no additional even target factors appear.

### Minimum number of free variable-space maps

At the optimal budget, the same constructions realize minimums **zero, one,
or two** of the three variable spaces needing general linear maps,
characteristic by characteristic. Good fields need zero. A selected field
with a nonempty proper forbidden set needs one: zero would rotate to a
forbidden orientation, while an exempt orientation has an explicit decoder.
A field with all three forbidden choices needs at least two by definition.
For that profile the two constituent selectors have distinct exempt
variable-space modes, and tensoring their exact bad-field formulas uses
exactly those two free modes. Every other prime-specific constituent is
sandwich-exact in this field. The minimum in the border is zero in every
characteristic. No example requiring all three free modes is claimed.

For a binary singleton one can coexist with any odd profiles: in each odd
selector put its even Hadamard row size away from the single binary-forbidden
axis (possible for each pair and singleton, or both factors for all-three),
and add an odd multiple of its own prime to its context width to make it
odd while preserving residues at other odd primes. The singleton's extra
odd target axis does not interfere. This leaves the binary-forbidden target
axis odd. As before pad the binary context count to avoid all chosen odd
primes. Pair/all-three binary profiles may need the earlier common-axis
compatibility condition.

## Concrete cyclic nondivisible instance

Use the previously verified 3, 5 and 7 selectors, with directed placements
primitive axis→even-imaged target axis respectively 1→2, 2→3, 3→1.
The target is **(7168, 786432, 335544320)**, primitive **(3,5,7)**. None of
the three primitive sizes divides the corresponding target size. All
orientations have border cost exactly **2^54**, the volume bound, in all
fields. At the same exact budget (arbitrary output decoder):

| Characteristic | Only allowed contracted axis |
|---|---:|
| 3 | 3 |
| 5 | 1 |
| 7 | 2 |

Every other characteristic allows every orientation. The huge format is
specified by tensor-product formulas, not by explicitly expanding its
calls. The compact audit checks all 512 combinations of arbitrary forbidden subsets for the three primes.

### Replay (from `ultra-two-nonslicing/`)

```
python3 -B biaxial/orientation/orientation_atlas.py
python3 -B biaxial/orientation/unit_oriented.py /tmp/4x1x9_m36_Z_arbitrary_output.txt.gz
python3 -B biaxial/orientation/singleton.py
c++ -O3 -std=c++17 -Wall -Wextra -Werror ../../../verify.cpp -lz -o /tmp/fmm-check
/tmp/fmm-check /tmp/4x1x9_m36_Z_arbitrary_output.txt.gz
```

Nothing was pushed or published. These conclusions concern ordinary
matrix-product resource conversions, not unrestricted scalar rank.
