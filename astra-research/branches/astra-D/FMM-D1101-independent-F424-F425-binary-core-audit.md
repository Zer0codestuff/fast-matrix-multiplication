# Independent audit of the fixed DPS48 paired core (F424/F425)

**PASS** on the exact arithmetic, the F423 necessary capacities and distinctness,
the heavy-direction DFS pruning/transport, and the final all-nonheavy graph logic.
I did not rerun the millions of heavy-search nodes. The earlier D988 two-heavy
conclusion is not an input: F424 verifies the underlying guards and actual tensor
symmetries anew. Source histories matter: D1069 is a private reparameterization of
a rational seed, not a published integral 48-product algorithm.

## Independent arithmetic and border replay

Run `python3 -B verify_D1101_F424_F425_fixed_core_arithmetic.py`; exact artifact
`verify-D1101-F424-F425-fixed-core-arithmetic.json`, SHA256
`57d924385ee78690918861ae5e790eb90fcc71f44739339c58422fdf933d09b4`.
This recomputes all 4,096 full Brent coordinates at (-1,-1,-1) with fractions,
checks both subtotals are integral, and sees all 48 original terms active.
The **full** reduction of the 16-term subtotal agrees coefficientwise with
D961 (1,068 entries), not just an 8-cube projection. Full and projected Tucker
ranks are each (8,8,8), and projection yields the pinned 124-entry tensor.

The independent split-border check uses a different engine from F425: over
GF(16) with polynomial x^4+x+1, compute the Brent equations at eight different
s-values avoiding 0 and 1, all valid denominators. A common clearing factor is
s²(1+s)², and an independent binomial-expansion bound gives degree at most 7
for every cleared coefficient (degree of the denominator alone would NOT prove
this). Thus the 32,768 equalities certify the Laurent identity over the literal
F₂(s). Each core term has valuation exactly -2, and all 32 exterior terms are
regular and give their identical rational mod-two terms at s=0. Subtraction
from the constant structural tensor, not a termwise limit of a polar term,
gives the exact same fixed core. This proves an actual split border upper 16,
not a border lower and not ordinary rank over any proper extension of F₂.

## F423 finite lower-capacity ingredients

For each flag, the Koszul map domain consists of b wedge copies of the input
leg. Restricting to the annihilator of an actual direction removes b domain
dimensions and removes rho kernel dimensions, since rho is the rank of the
componentwise contraction on the kernel. Thus its matrix rank is r-b+rho.
One actual slot is killed, so testing <=(m-1)c and requiring allowed directions
to span the *actual* marginal is a necessary test, with no arbitrary full-span
or minimality assumption on the intermediate projection. Reversing legs uses
the transpose. The F₂^3 rank table enumerates genuine binary multiplicity
vectors; saturation of each of the seven output counts at 8 is exact because a
physical slice has rank at most 8. Puncturing loses one exactly for a nonzero
vector in the original slice image. The duality between normal flags and
hyperplane incidence has constant (2^d-2) survival count for every nonzero
projected direction (with multiplicity). The recurrence's ceiling is therefore
a lower bound on term count, not the opposite. The six residual possible
repetitions have ambient span only six after all capacity-two sets containing
the repeated vector forbid every other label; allowing the repeated vector
back does not restore span eight. This rules out repetitions without an
independence assumption on the opposite dyads.

## F424 pruning

I reviewed `verify_F424_rank16_heavy_exclusion.cpp` (SHA f9aab94c…) against the
literal specification. Root filtering stores supersets of a saturated W only
as unions over the very same capacity and contained small span; each element
in the mask is forbidden by at least one such W. For c distinct labels a
span's minimum dimension is ceil(log₂(c+1)), exactly the lower enumerator
index (binary length of c), and the upper index is min(c,dim W). Only
subsets containing the newly selected label need updating. An early return
inside restrict() occurs only when not even the *present* full candidate set
is large enough. Therefore incomplete updates never create an unsound
coloring; adjacency probes with too few candidates instead discard that
vertex completely. All surviving adjacency pairs are symmetric. Greedy
partitions are independent color classes, so their sorted prefix color
bound applies when branching in reverse. Slice rank pruning uses actual
available labels and errs only toward too many prospective active terms.
Large capacity sets are tested at terminals, even though never used to prune.
Independently decoded all three root-17 terminals (and re-read their input
flags): normal complements of [209,130,24], [209,130,40], [209,130,40]
respectively each contain 9 selected labels, exceeding their valid capacity 8.

The orbit-minimum branch need not assume the relaxation is equivariant. Apply
an actual stabilizer fixing 17, moving some member of the least occupied
second orbit to its minimum; invariant orbit labels then guarantee no member
of an earlier orbit appears. Since every mask is a necessary rule on actual
tapes, the transported actual tape survives all early branch masks. The
root-22 run does not use this quotient. Every transport used in all modes
preserves the full 512 entries; only existence of the individual checked
maps and invariant orbit labels is needed, not an unverified claim that a
generator list defines the full automorphism group.

For the all-nonheavy branch, a 2D guard has three actual rank-8 slices and
every nonannihilated direction contributes exactly twice. Hence it costs at
least 12 terms; the six guards cost 64. Every remaining label has weight at
most 4, so all budgets and all component slices are tight. A slice of rank 8
among exactly eight active dyads is a square factorization with both legs
invertible; its inverse bilinear pairing is exactly the Kronecker delta.
Thus the exact graph tests necessary self and cross conditions (not implied
sufficient). A proper 6-coloring of each later-neighborhood excludes 16
regardless of how the colors were found.

## Scope and first-source comparison

Over Z_(2) or Z₂, an integral complete rank-one atom reduces to rank at most
one even if the individually presented factors have denominators: all three
flattenings have identically zero 2×2 minors and this characterization
commutes with reduction over a field. In the fixed D961 geometry, normalize
each exterior whole atom by its odd unit trace; the reduction is unchanged.
Then the existing lattice readback applies. F424 excludes **arbitrary**
2-integral 16-term completions *of that fixed exterior incidence type*, not
only pairs or physical rank≤2 core factors. It says nothing about completely
different exterior factors or all possible 48-product tapes. No sharp rational
rank, geometric border rank, exact F₂ upper, or matrix multiplication
exponent is being asserted.

Primary comparisons: Dumas–Pernet–Sedoglavic [2603.18699v3](https://arxiv.org/abs/2603.18699v3)
and [2506.13242v7](https://arxiv.org/abs/2506.13242v7) provide fixed rational
48-product full algorithms with their ring limitations; Li–Wang–Hu
[2607.15069v2](https://arxiv.org/abs/2607.15069v2) provides related rational
charts and inequivalent full 48-term algorithms; DPSST
[2609.12027v2](https://arxiv.org/abs/2609.12027v2) uses the invert-2 setting.
These references do not assert this fixed binary residual lower or a split
binary Laurent upper for the same core. No broad novelty is claimed for
characteristic-dependent tensor rank or a rank–border gap.
