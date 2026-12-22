# D1174 — the unaltered integral D1046 strain has continuous leaf radius exactly 24

For the **precise unaltered** D1046 8×8/336 integer tape, the minimum
number of original MM₂ leaves needed for a continuous exact movement
that changes a leaf subtotal is 24, over every characteristic-zero
field. The lower bound allows arbitrary partial packets and prohibits
cross-leaf continuous exits on up to 23 leaves (up to 161 products).
The matching rational Q(t) arc uses all seven products on each
of 24 leaves (168 products), no preparatory strain or extension.
This is a leaf-support statement, not a minimum **product** count
for such a continuous move, not a discrete refactor threshold, and
not a 335-product algorithm.

Compare D1158: if one is allowed to change the separated leaf
strains first, over the split Eisenstein field a 12-product crossing
already exists on 12 leaves. The two radii answer different questions.

## Lower bound at the displayed integer strain

D1143 describes the 64 full-plane F₄ tangent codes. Run its exhaustive
zero-block covering with threshold 23, without returning early on
feasible subspaces. At a terminal subspace of weight-capacity at most
23, record its entire active block mask. For a hypothetical word of
weight at most 23, say f blocks are compulsory (the coordinate map is
injective on the current subspace). If f>23 there is no such word.
Otherwise it must vanish on some member of any 24−f selected
nonzero noninjective block maps; recurse on all those kernels.
The schedule changes only the search cost, not the covering. At
terminal masks all possible words in that subspace are confined to
that mask. The 64 complete searches give only core16, labels 32–47,
and four subsets of size 12, already inside core16. This proves
every word of weight at most 23 is supported inside core16, without
asserting any stronger minimum weight for the pure full-plane code.

Now use **the actual initial Strassen dyads**, over the *same*
residue field. Take the complete core16-supported subspace of each
sector code by imposing zero on all other blocks. There are exactly
four dimensions in each of 16 sectors and none in the other 48.
For each core leaf and mode, project its subtotal derivative
outside the native plane in that mode. With the original seven
opposite dyads frozen, that projection lies in the tensor product of
the external quotient with the span of those dyads; every selected
subset has this necessary constraint. The seven dyads are independent
in the 16-dimensional local pair space over F₄. Their exact
9-dimensional annihilator and each one-ray external quotient apply
to the 64 core tangent-code coefficients. The resulting constraint
map has full column rank 64. Consequently the combined zero-sum
and actual-dyad necessary constraints have no solution supported
on at most 23 leaves over F₄.

This finite characteristic check is legitimately a characteristic-zero
rank certificate. All native sector charts and projected source
factors are the D1121 exact lifts, with unit residue pivots. For the
actual opposite dyads choose a nonzero 7-minor (their maximal possible
rank), solve their annihilator over the localized Eisenstein ring,
and reduce. The same applies to the single-ray quotient, whose
rank is precisely one. Thus independent columns of the combined
system over F₄ certify independence in the characteristic-zero problem.
In particular no inference is made from the failure of a mod-p
rank test, and no characteristic-zero kernel is merely assumed to
be supported inside the core. The finite-field **combined system**
has full rank on every selected support; this is what lifts.

The base is the original strain. After each native subtotal derivative
vanishes, its seven independent opposite dyads force each old
selected factor variation to stay in its original native plane.
The product of D1126's smooth intrinsic partial-Strassen stabilizer
germs realizes the entire tangent. This gives a regular unique local
component whose closure preserves every selected subtotal and does
not admit a vanishing product. It excludes all formal/continuous
departures from that displayed point on up to 23 leaves.

## Matching rational movement from the original point

D1045/D1046 used D887's independent vertex channels, evaluated by the
two-dimensional Eisenstein regular representation. Keep the two
other vertex parameters and the physical alignment gauges exactly
constant at their original values. At the middle vertex replace
u by u+t, where originally u+1=−conjugate(z). The primitive channel
numerators have degree at most two in u, and the original channel
denominator is proportional to 1+u. Its quadratic rational norm
under this replacement is t²−t+1. Thus the rational physical A and B
coordinates of that family have numerator degree at most three after
clearing this common denominator; C stays fixed. The original source
normalizations and the two inner-lattice repairs on slots 40 and 42
are held constant. The repaired t=0 maps match the pinned original
D1046 maps exactly; the final within-product rescalings match all
336 displayed starts with reciprocal products one.

Reconstruct the physical degree-three coefficient arrays from four
rational samples in this known channel parameterization, then check
the entire polynomial identity independently: all 262,144 ordered
Brent coordinates at each of seven degrees (degree at most six),
integer no-wrap bound enforced. The target is the usual 8×8 tensor
multiplied by (t²−t+1)² and the three integer clearing factors.
This is an exact coefficient replay, not interpolated correctness
from four numerical matrix multiplications.

Exactly these 24 leaf labels have changed displayed products:

    3 4 6 8 10 11 12 13 18 20 22 23 26 29 30 31
    32 34 36 37 38 39 41 43

All 168 participating products are regular and nonzero near zero.
For each of those 24 leaves and at least one of its A/B legs, the
span of its four old native plane rows together with the new
first-derivative factor rows has dimension eight, certified by
a modulo-251 rank check. Thus the native support displacement is
genuine, not just reciprocal rescaling or an internal seven-term
isotopy. The exact geometric threshold for leaves from this initial
strain is therefore 24, even over Q.

## Receipts

* Complete threshold-23 masks: `D1170-all-supports-up-to23.log`.
* Actual F₄ code compatibility: `verify-D1171-DPS48-actual-core-tangent-code-F4.json`, SHA256 `576fbd9252cd1558556d28e231c9fb5c6ea7a24671ae1f8bc14ac07cf7ea7443`.
* Explicit rational arc and exact full replay: `verify-D1173-DPS48-original-24-leaf-mixed-arc.json`,
  SHA256 `3de8c72cec4c37479af731e4fbdb6188b70240b62bc66759c145c6642b985dec`.
