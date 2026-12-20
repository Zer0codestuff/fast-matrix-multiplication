# Six rank-47 ordinary 4x4 binary charts are vertical

The six pinned binary tensor decompositions of ordinary 4x4 matrix multiplication have no lift to a characteristic-zero valuation ring, even with arbitrary ramification at 2. This applies when the individual rank-one terms have finite integral reduction in one of these charts. It does not exclude rank-47 formulas with genuine individual poles, with a different reduction, or with no useful place of reduction at 2.

## An exact test for a vertical chart

Let F be the integer Brent residual on the coefficients of a labelled r-term split expansion. Fix a binary root x0, using literal 0/1 integer representatives. Let N be the number of ambient coefficients. Suppose g local coefficient gauges preserve the zero set of F, their tangent vectors form a basis for ker dF(x0) over F2, and the system has no point mod 4 reducing to x0. Assume the gauges come from rational one-parameter actions regular near their identity, with invertible residual transformations. Then the completed local ring of the Brent solution scheme at x0 is F2[[u_1,...,u_g]]. In particular, 2 is zero in the ordinary local ring as well, by faithful flatness of completion. There is a Zariski open neighbourhood of x0 in the full solution scheme contained scheme-theoretically in the characteristic-2 fibre.

Choose g ambient coordinates for which the g gauge vectors give an invertible submatrix modulo 2. Freeze these coordinates to their literal representatives, leaving a transversal with N-g variables. Take the product of the selected gauge actions with independent formal parameters, acting on this transversal. The resulting N-variable coordinate change has invertible linear part modulo 2 and a formal inverse over Z_2. The pulled-back Brent ideal is exactly the ideal of the slice residuals: term scalings fix the residual, and shared-index physical basis changes apply an invertible linear operator to it. The target tensor is fixed by all these actions.

The slice Jacobian has column rank N-g. Select N-g equations giving an invertible square minor. The formal implicit function theorem solves those equations uniquely over Z_2, with the required binary reduction. It eliminates every slice variable; the remaining equations are now constants in Z_2, all congruent to zero mod 2. If all those constants vanished mod 4, the normalized solution itself would supply a lift mod 4. By assumption one has valuation exactly one, so their ideal is precisely (2). The remaining formal variables are the g gauge parameters. This proves the claimed completed local ring. To get an ordinary open neighbourhood, from 2=0 in the localization choose a denominator outside the maximal ideal that annihilates 2. The prime ideal of any specialization from a characteristic-zero valuation ring reducing to x0 would have to meet that open set, which is impossible.

For discretely valued rings one can also see the obstruction without formal geometry. If the ramification index is e, at each order j<e the first nonzero correction solves the homogeneous mod-2 Jacobian system. Lift its decomposition as a sum of gauge tangents to one composition of unit gauges with parameters divisible by pi^j. Remove that correction and continue to j=e. The carry at pi^e is a nonzero residue scalar times the original mod-4 carry. The latter is not in the Jacobian image, which rules out the lift. The formal local-ring proof also covers non-discrete valuation rings and ramification of arbitrary residue degree.

## Exact 4x4 data

Each pinned seed has N=2,256 coefficient coordinates and 4,096 Brent equations. Its Jacobian rank is 2,117 in characteristic two. The 94 independent-per-term scaling candidates and 48 shared-index matrix-unit candidates have combined rank 139; the three relations come from scalar changes of physical bases, which coincide with sums of term scalings. The checker uses only the rank, not a classification of gauge stabilizers. It checks every candidate lies in the Jacobian kernel. The mod-4 dual covectors have the following support sizes:

| Seed | Jacobian rank | Gauge rank | Dual support |
|---|---:|---:|---:|
| AT47 | 2117 | 139 | 523 |
| KM47 | 2117 | 139 | 292 |
| C3 | 2117 | 139 | 598 |
| C4 | 2117 | 139 | 608 |
| C5 | 2117 | 139 | 261 |
| Zaru47 | 2117 | 139 | 672 |

The dual covector pairs to one with the mod-4 carry `(F(x0)/2) mod 2` and annihilates the full Jacobian. Every assertion is replayable by binary integer bit arithmetic; the carry is formed by expanding the literal integer products before reduction. In particular no numerical matrix rank or decision solver enters this result.

A term whose *tensor* is integral at a valuation can be factored into three integral vectors by shifting uniformizers between the factors. To see this, choose a minimum-valuation nonzero entry of each vector; the three minima add to the minimum valuation of the term's tensor entries. That sum is nonnegative, so leave the associated total scale in one of the normalized factors. If the term's reduction is nonzero, the sum is zero. Thus a change of term representatives cannot evade this test. Physical isotypes are covered when the defining invertible residue basis changes are lifted to unit matrices at the place. Terms with actual negative tensor valuation are outside the argument; cancellations between such terms can occur before reduction.

## General ramified carry scout

If the tangent kernel is larger than the gauge span, a quadratic ramification with uniformizer pi and v(2)=2 has a nontrivial first test. Let J=dF(x0) mod 2, C=F(x0)/2 mod 2, and Q be the quadratic term of F(x0+u) over the residue field. For a lift `x0+pi*u+pi^2*v` mod pi^3 one needs

    J u=0,    J v + Q(u) + c C=0,

where c is the nonzero class of 2/pi^2. The quadratic map to coker J is unchanged by adding gauge tangents: apply the corresponding formal gauge transformation to x0+t*u modulo t^3 and compare degree two, using J u=0. Thus the finite test can work on a basis of kernel modulo gauges. The linear span of its quadratic basis values and polar values contains all possible Q(u), even after residue-field extension. A dual covector separating C from this span rules out every quadratic-ramified lift. Passing this linear test does not assert existence of a first jet, much less an exact lift. The six rank-47 seeds pass no such test because their quotient kernel is zero; the stronger all-ramification result above follows independently.

Replay from the lane directory:

    python3 -B coefficient-lattice/ramified/quadratic.py --full --data <new-empty-path>

The emitted JSON should match `coefficient-lattice/ramified/native47.json` exactly. The reader uses the pinned local term arrays through `fused_carry.seeds` and does not modify any source array or catalog.

## Smooth special fibres beyond physical gauges

The complete-gauge condition can be replaced by a characteristic-2 formal family whose parameter tangent map has full rank d=dim ker J. Choose N-d independent equations and complementary eliminated coordinates first. Their quotient is Z_2[[u_1,...,u_d]], by the same formal implicit function theorem, and every remaining equation has the form G_i(u). The formal special-fibre family with d parameters induces a map F2[[u]] -> F2[[v]] with invertible derivative, so the map is an isomorphism. It kills every mod-2 residual, hence every G_i is divisible by 2 as a power series. In a mod-4 lift all u_i lie in 2 Z/4, so G_i(u)=G_i(0) mod 4. The carry obstruction implies one G_i(0)/2 is odd. This G_i is 2 times a formal unit, and the same completed-ring conclusion follows, with d rather than just the gauge rank. The family can come from internal moves of a small packet, and does not have to extend to ambient gauge actions.

The 48-slot anneal seed `carry48-anneal-88431.txt` has Jacobian rank 2,159 and tangent dimension 145; gauges account for 141. The four remaining directions come from the three local labels 9,39,47 (zero based). Use local first and second bases a0,a1 and b0,b1. In the third basis c0,c1 their tensor is described by the two slices

    M0 = a0*b0 + a1*b0,
    M1 = a0*b1 + a1*b0.

The packet is rank two over F2, without reference to the anchors. Its two paired rank-one lines of the regular pencil follow from `(M0, M0+M1)` and their distinct linear determinantal roots. To describe a smooth neighbourhood of the displayed three-term decomposition, vary the 3-dimensional pair space through the planes

    z11 = lambda (z00 + z01 + z10)

that all contain both target slices. Normalize the central dyad by A=(1,x), B=(1,y); put lambda=xy/(1+x+y). Take the two other dyads with A=(s,1), B=(1,z) and A=(1,w), B=(h,1), respectively, with

    z=lambda(1+s)/(1+lambda*s),
    w=lambda(1+h)/(1+lambda*h).

These are power series with unit denominators at zero. Their first three coordinates have nonsingular determinant at zero and span the plane; solve the two target slices in this basis to get the third factors. Thus this is a genuine four-parameter exact characteristic-2 family. The four tangent directions exchange the central dyad with one of its two peripheral dyads and adjust the corresponding third factor. The checker verifies rank four modulo the 141 gauges. Together they give a smooth special-fibre family of dimension 145. A mod-4 dual of support 632 then proves that this entire completed native-48 chart is also vertical. It does not say all binary rank-48 formulas are vertical.

`smooth_packet.py` additionally evaluates this exact plane construction and solves both slices over F2, F4, F8 and F16 for 48,928 admissible normalized parameter tuples. The field checks are a replay of the finite formulas, not the proof of formal dimension. Three other 48-stock charts in `native48-scout.json` have respectively 10,18,18 nongauge tangents; their linear quadratic spans all miss the carry. The resulting obstruction for those three is only quadratic ramification, not arbitrary ramification.

## Invisible first-order ghost at a native pair

For quadratic ramification, one can also seek a 48th slot of the form `pi*(u+pi*u')*(b+pi*b')*(c+pi*c')` near a rank-47 reduction. If `b,c` are the two fixed rays from one native term, cancel the first-order ghost by moving just the other factor of that same leaf. That first-order lift has Q=0. Any other first-order lift differs by a gauge tangent since the 47 kernel consists only of gauges; conjugating a putative lift by the appropriate near-identity gauge leaves the ghost's leading rays unchanged and brings the visible first jet to this choice. At second order the extra terms either lie in im J or in the sum of the two fixed coordinate bands `V_A tensor V_B tensor c + V_A tensor b tensor V_C`. The exact linear relaxation in `ghost_bridge.py` rejects all 846 native choices across six sources, even allowing arbitrary matrices in both bands in place of shared rank-one factors. The linear calculation extends to residue field extensions and any nonzero 2/pi² class. This concerns a ghost of term valuation 1 and two native rays, not all ghosts or general 48-term lift conditions.

The cross-pair variant allows the two leading rays to come from **different** native labels, still independently chosen from their native mode palettes. For fixed leading rays b,c, compute the space U of u with `u tensor b tensor c` in im J. For every u in a basis of U, solve its first visible jet against J. Include all their quadratic and mixed polar values, and all ghost tangent slots for this basis, in a linear carry relaxation. Choosing another first lift changes it only by an exact gauge to the needed order, so this relaxation is valid over every residue extension. It rejected all 38,916 distinct-side choices (6,486 per seed). This excludes a one-invisible-slot quadratic-ramified lift when the two leading projective rays are native, even if they do not occur together. `cross_pair_fast.py` reuses projected coordinate bands and uses the explicit first jet supported on the two native families when its directions span U. `cross_pair_ghost.py` constructs all first jets by independent Jacobian preimages; it is slower. These tests do not address ghosts whose leading rays are both genuinely nonnative, extra slots of other valuations, or arbitrary higher ramification in the rank-48 but not rank-47 problem.

The standalone `verify_vertical.py` uses only the saved term masks and certificate coordinates in this folder, and constructs Jacobian equations by rows rather than columns. Its clean replay log is `verify-vertical.log`; it cross-checks all 28,672 Brent positions for the seven vertical charts. Proofs of the formal coefficient steps were checked separately by other research lanes.
