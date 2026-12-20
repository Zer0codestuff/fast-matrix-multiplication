# Lane 1 resume checkpoint

The adaptive two-fault construction in ADAPTIVE-DOUBLE.md is verified and included in release_candidate. It uses 327 products without a fault and 337 in the worst case over characteristic-zero fields and the 61-bit prime field; 334 suffices whenever both faults are already identified as having happened before the third query. It does not improve the arbitrary-ring single-fault 338/359 bound or ordinary rank.

The post-338 mixed-prefix search found no better all-ring singleton prefix. hybrid_shared.py enumerates the previously justified one-probe rank-drop checksum masks and pairs at total shared cost at most 10. For single shared masks passing the global omission filter, hybrid_shared.cpp exhausts all 130,816 nondecreasing binary right-vector pairs and their left completions. No configuration got below 25 new products when two ordinary checks and individual repeats are added. For two shared masks, the run is limited to 16,000 deterministically shuffled right-vector pairs per eligible configuration, so its negative result is only bounded evidence. The coordinate search in prefix_balance.cpp also did not improve the certified 359 worst case; it is not a lower bound. These exploratory sources stay outside the package.

The most promising next direction is either to shrink the 337 tail by certifying a cheaper alternate adaptive recheck when the candidate support has size three, or construct a small-prime deterministic separating family with a provable worst-case bound. Do not equate extensive layout experiments, bit-length arithmetic, hash verification, or query optimality with a new tensor rank. All work remains private on the Mac.

## Three-fault upgrade

The three-fault reference now uses 334 clean / 352 worst over characteristic zero and the 61-bit prime. It repeats one adaptive checksum twice. Ambiguity proves all three faults have occurred, leaving safe direct rechecks. Exact prefix and raw pair overlap scans, three auxiliary-axis support audits, and deliberately forged physical faults reproduce the claim. An explicit four-direction obstruction proves four direct rechecks are necessary on the stated five-probe architecture's ambiguous path. The current self-contained release_candidate is still private. The additional bounded singleton balancing search did not improve 338/359 and is not a lower bound. Keeping the standalone 61-bit witness distinct from the fixed 31-bit construction avoids misapplying the larger-field counting argument.

## Characteristic-two optimum

CHARACTERISTIC-TWO.md gives two-fault exact recovery over any associative ring of characteristic two in 390 clean / 425 worst-case products. The scalar transcript lower bound excludes 15 separately recomputed queries; the characteristic-two transfer and actual independently valued noncommuting-block faults passed. The 10-query prefix has 21 collided groups, each split by its own first adaptive probe. The SHA-pinned scalar tree checks all 43,219 padded transcripts. The retained 72-file release candidate remains private.

A bounded exact follow-up tested every two-probe completion of all 74 eligible eight-probe subsets of the existing eleven-probe set. No ten-check clean code completed. That does not rule out a different 10- or 9-check family, shared computations, or a more general clean-path improvement.

## Universal fault protection

UNIVERSAL-THEOREM.md proves uniform fault correction for any integer matrix product formula in O(f log(2+D/f)) rank-one checks over every associative ring, with a matching-order classical-product lower bound. There is also a Boolean-only variant with an additive double-logarithmic coefficient-norm term. The explicit Boolean A255 24-check witness takes 390 clean / 481 worst for two faults over any ring. Exact row-lattice audits cover 362,918,634 support/deletion cases, and separate noncommuting Z and Z/6 runs pass. The signed control passed the same exhaustive audit. PROBE-GRID.md classifies exact fixed measurements of arbitrary 2×2 outputs after erasures, including every distance residue. The 94-file self-contained release_candidate remains local and unpublished.

## Joint-redundancy lower bound beyond separate checks

The new joint-strassen/JOINT-STRASSEN.md packet proves exact worst-case cost 7^h+2fn for every integer 1≤f≤n/2 when n=2^h and the original recursive Strassen circuit is preserved, even allowing arbitrary jointly evaluated rank-one augmentations and reuse in the decoder. The lower bound is field-independent; characteristic zero and sufficiently large finite fields attain it. The adaptive all-zero clean-path lower is 7^h+fn. The exact selector generalizes to rectangular classical/Strassen tensor products. In-span-only redundancy is classified separately: its rank-one locus consists exclusively of original products, so it needs 2f+1 copies of each. Exact tensor expansions, unit minors, finite-field controls, and the actual noncommutative 65-product fault replay passed. The old 94-file universal packet is unchanged; the new proof and checksums remain local.

## Adaptive vs fixed joint correction

ADAPTIVE-GAP.md extends the joint packet. A general indistinguishable-prefix argument proves d_f+f lower for adaptive correction whenever d_f additional bilinear measures are needed for zero-path f-fault detection. Classical matrix multiplication meets it: fn clean and fn+f worst for f up to the larger outside dimension, with exact fixed comparison 2fn for twice f up to that dimension. The one-majority-chunk decoder also gives fn+fk worst for a fast Strassen-tiled formula with inner chunks of width k versus exact fixed 2fn. Choose k=n/polylog(n) to get an asymptotic factor-two redundancy gap at the Strassen exponent. Actual noncommuting rational block replays include 74 versus 80 on classical 4×4 and 468 versus 480 on an 8×8 width-2 hybrid, with faults in the adaptive tail. Nine hashes pass; no publication.

## Untiled adaptive obstruction

joint-strassen/UNTILED-RIGIDITY.md classifies every full-support rank-n recombination in the recursive Strassen dyad span: it is exactly a true rank-one output contraction. The proof holds over every field. In the bilinear-feedback model, one-fault adaptive protection of the genuine untiled recursion over an infinite field needs at least n+max(2,ceil(3n/(368 log₂ n))) extra products in its worst case, improving the previous unconditional n+1. If its clean path is minimal, the overhead is at least n+max(2,ceil(3n/(32√log₂ n))). A virtual zero-path completion, exact cube-edge relations, a one-sided separator bound and a nested transcript adversary prove the general result. The exact adaptive base n=2 optimum is four extras. The twelve-file packet has exact full-support base counts over F2/F3/F5, tensor edge replays through n=16, all cube subsets up to dimension four, and the previous noncommuting physical runs. No publication.

## Unrestricted fault-resilient rank and fixed-field gap

The new unrestricted/UNRESTRICTED-FAULT-RANK.md removes the retained-circuit restriction. Matrix-vector and vector-matrix multiplication have exact unrestricted adaptive/fixed worst count a+b+2f−1 over characteristic zero or fields large enough for paired projective evaluations. Every fixed equality design is forced to be a paired univariate evaluation scheme via the one-dimensional Krylov-growth and puncture-gluing arguments. The fixed finite-field threshold is q+1≥a+b+2f−1 when both input dimensions are at least two. For genuine matrix products m,p≥2, a+b+2f is an unrestricted lower bound also for adaptive protection, exploiting the decomposition of every tight one-erasure detector into real inner-index packets.

Over F₂ binary dot product has adaptive optimum 2n+1 but every fixed list needs 2n+Ω(log n), even if the data circuit changes. The rank-one matroid component proof extends the fixed-field logarithmic excess to arbitrary concise bilinear outputs. BINARY-DOT.md and an exhaustive parity-space replay prove n=3 fixed optimum nine versus adaptive seven, and a conditional √n excess for active balanced-parity lists. Rational / F₁₁ projective-infinity and F₂/F₅ noncommuting physical replays passed; all eight hashes verified. No publication.

## Sublinear fixed overhead over every ring, and polynomial adaptive gap

The new universal-dot/UNIVERSAL-DOT.md packet gives a signed Boolean-cube construction over every associative ring, with a characteristic-blind decoder using only trusted additions, negations and equality. For f fixed it takes 2n+O(n log(f+1)/sqrt(log n)+f sqrt(n)) nonadaptive product queries to recover all n coordinatewise products, and hence their dot product. The leading 2 is optimal. A degree-two masked idempotent and binary affine-cube rank averaging prove that any fixed F2 one-fault dot formula requires N>=2n+sqrt(N/6), without balanced parity or retained products. The polynomial additive gap is against exact adaptive 2n+1; the upper and lower additive orders do not yet match. Exact certified examples are 22 terms in 63 products for one fault, and 29 terms in 125 for two, even over noncommuting blocks. The verifier passed 53,725 signed coefficient checks, 131,328 rank identities, and 210 physical runs. No publication.

## Universal matrix-vector protection at the dimension bound

The new universal-matvec/UNIVERSAL-MATVEC.md packet extends the signed-cube method to m×n times n×1 for every fixed m,f, using one integer bilinear circuit over every associative ring and (m+1)n+O_{m,f}(n/sqrt(log n)) fixed multiplication queries. The leading constant matches the general unrestricted dimension lower bound. Unlike protecting the rows separately, it pays for the shared right input only once in the leading term. A new integer simultaneous-compression theorem uses transitivity and a codimension-two incidence count, binary field witnesses, a generic line, and two CRT steps to make all maximal minors jointly primitive; separate fieldwise formulas are not the conclusion. The explicit two-row length-29 witness takes 127 products for one fault versus 145 in a simple universal per-column construction. The integral encoder, independent Python replay, 18,212 exact coefficient equations, 384 noncommuting physical fault runs, and six verified hashes remain private. The result is a product-count theorem, not an ordinary rank or timing claim. A higher next target is simultaneous two-sided compression for genuine m×n by n×p with m,p>=2; the one-sided incidence proof does not give that bound automatically.

## Owner's square-rank priority

Switched from fault resilience to exact ordinary square rank. The new square-strassen/SQUARE-STRASSEN.md packet contains no square record. Strassen cube remains rank 343 over Z in this lane, and its fourth-order square seeds remain rank 49. Exact ternary and bounded-wide plus/flip searches, alternate archived integer starts, frozen residual attempts, and direct dyad dependencies did not cross those benchmarks.

Constructed and verified a 27-product integral 4×2×4 auxiliary by recycling four Strassen projector products on each compatible pair of diagonal types; the characteristic-zero construction gives 26. This makes any full 2-plane pair four-packet in an integer rank-49 4×4 seed sufficient for 342 after doubling. Nine local rank-49 seeds lack every full rectangular packet with both low dimensions >=2, by exact two-plane and certified matroid-flat screens. An exact rank-50 seed has two disjoint four-packets. They share the same four-dimensional middle space and their middle-coordinate change is a Kronecker shear, so jointly they are an ordinary embedded Strassen core; replacing them with seven terms returns to 49. Separate substitutions give a reproducible 348-product integer square, explicitly worse than 343. A future target is a genuinely nonseparable common-middle pair, a topology-changing rewrite at preserved rank 49, or a new exact nonlocal starting seed. The 26-file square checkpoint passed its hashes; no publication.

## Second square-record checkpoint: nonseparable paired cores and cube petals

square-strassen/ROUND2-SQUARE.md is the new continuation report. No square record yet. General common-middle packets at rank 51 can have a non-Kronecker middle map; when its defect becomes a single row after changing the two plane bases, one integral Strassen factor absorbs the defect. Exact repair plus dyad reduction produced nine rank-49 4×4 witnesses, all verified integrally. One orbit has fixed-mode tangent dimensions (39,39,39), versus (51,51,51) for canonical recursion and (19,19,19) for the archived DPS integer anchor, all certified via exact lifted modular bases. Thus this seed really leaves both tested orbits, although its rank is unchanged. Exact Krylov secants and poles, extra graph generations, and mod-4/mod-3 screens did not drop rank.

The 8×8 cube has a direct 19-term ten-dimensional three-petal cross with 324 frozen products. A rank-18 integer core would yield 342. Four exact 343-term completions and all three monomial/mixed/trace two-petal 49-term completions passed all Brent equations. No rank-12 two-petal or rank-18 three-petal candidate emerged from tested walks or numeric prefilters. An exact analytic argument now bars a local deformation of the separated 6k-term notch initialization restoring the shared term for every petal count: private dyad independence eliminates cross-branch tangents, and the 15k-dimensional gauge/isotopy fibre fills the local projected level set. This excludes only that local route, not the desired rank in general. Next use a different starting graph or integrate several interacting, nonsplit core replacements; do not repeat first-order perturbations of the separated petals. The ROUND2.sha256 manifest is verified; all work stays private.

## Third square-record checkpoint: full notches and cyclic 3×3

No square record. See square-strassen/ROUND3-FULL-NOTCH.md and cyclic22/CYCLIC22.md; ROUND4.sha256 verifies 64 saved files. Ten heterogeneous 19-term crosses have exact 30-term exteriors completing 4×4 in 49, but none compressed to 18. The full recursive notch has an exact tensor-power dual separator even when every retained factor may change. The mixed and trace 48-term near-squares have gauge-fixed nullity 123, with all exact rational lifts verified. All 7,626 polarized quadratic dual equations vanish for each. The cubic response is nonzero but the bounded sparse and curved searches found no candidate. The monomial full notch additionally cannot restore its missing coefficient along a straight tangent line, in the checked square/cube controls. These are restricted local statements.

The independent 3×3/22 route fixes one trace cube and seven cyclic triples; it matches the Newton cubic det(X−tr(X)I) and an alternating wedge simultaneously. A 5-Chow determinant seed plus two spare orbits cannot complete in any determinant basis regular at 3: all 5,616 matrices in SL3(F3) and all 32 orientation choices had wedge support rank at least seven. This only rules out that architecture. A separate five-root-plane-plus-seven-cube layout requires eight cubes by essential dimension. Bounded exact integer, dyadic, mod-3 and one-leg completion attempts did not improve the pinned integral Laderman 23, whose single deletions all fail first-order tangent membership. Next avoid repeating isolated petals, full straight notches, and these fixed determinant-frame cyclic layouts; seek a genuinely different exact construction. No publication.

## Fifth square-record checkpoint: nonlocal splice and oblique crop

No historical record. See square-strassen/ROUND5-SPLICE.md and ROUND5.sha256. The strongest new general tool is an exact characterization of a packet rank drop after freezing its two-mode factors outside the packet but allowing *all* external output coefficients to change: the projected packet slice space must lie in the span of rank-one signatures modulo the frozen pair span. For one extra slot beyond full output dimension, this is a single affine-coset rank test, exact over any field. Binary replay excluded all tested 2,125 three-output 24-to-22 candidates and 60 three-output Laderman 23-to-22 candidates; the local 49-term integer square searches did not attain 48.

Each pair span of 13 integral rank-49 seeds has fully independent squarefree wedge columns, so no rerank entirely inside such an original pair span is possible. Arbitrary split 4-to-3 deletions of canonical Strassen rows cost at least 25 if the seven rows are priced separately, by exact triangular/punctured trace lower bounds and 5,775 projective profiles. Coupling yields 40 new exact 24-product integer crops; this does not meet the pinned 23 benchmark. Verify all Brent equations again before any future claim. Keep the work local; no publication.

## Sixth square-record checkpoint: native ordinary 7×7

See ../ultra1-square-seven/SEVEN-SQUARE.md and its SHA256SUMS. No rank record. Recovered the exact native 246/Q architecture: 154 integral anchors, two isomorphic 44-term rational cores with dimensions (16,15,16), and four native seam terms. The two middle packets are integer-linear embeddings of one primitive. A 43-term rational primitive would give 244/Q. The *entire* integral residual also equals two integer-linear images of ordinary 4×4 MM with B_33=0 plus four common monomials, giving the sharp construction targets 248/Z from a 45-term integer puncture or 249/Z from 45+46. Tested integer punctures stayed at 48.

The core Jacobian has exact nullity 15 after gauge fixing. Nine directions are stabilizer action, all 21 nongauge quadratic obstructions lifted exactly, two exact rational nongauge curves verified with polynomial identities, and all sampled/contact/pole searches retained at least 44 core gates. Independently verified benchmark 246/Q, 250/Z and 486/Z for 7,7,9, respectively. All 13 full algorithms passed 1,943,229 exact Brent equations and 39 block tests. Keep the work local and avoid repeating the same one-parameter walks.

## Seventh checkpoint: 248 integral split products for ordinary 7×7

See ../ultra1-square-seven/seam-round/INTEGER-248.md and CHECKPOINT-7.md.
Two adapted 45-gate integral quotient cores share the original four seam
gates of Orly's pinned 246/Q architecture, leaving its 154 integral anchors
unchanged. The standalone 248-product witness passed all 117,649 Brent
equations independently twice, three noncommuting-block checks, and
independent peer verification of the equivalent original witness. The audited
250 split-Z benchmark is separate from 246/Q and Waksman's mixed-input count.

For improvement, try one 44/Z quotient or one 43/Q quotient; each replaces
only one of two equal core copies. The 157 checked rank-43/44 binary chart
specializations cannot lift mod 4 with unchanged parity factors. The exact
rational curves and ordinary integral neighborhoods tested so far did not
decrease the count. Keep the work Mac-local and private.

## Owner follow-up: ternary 248 independently verified, 247 lead isolated

See ../ultra1-square-seven/neon-followup/CHECKPOINT.md. The owner's
untouched ternary 248-product ordinary 7×7 scheme is exactly valid
and strengthens the magnitude-two 248/Z witness. Three independent
coefficient expansions, all 117,649 equations, and three
noncommuting-block tests agree. No product-count improvement beyond
248/Z was found this round.

The private first chart has 43 gates and an integral six-direction
exterior pair mask; the other chart has 45 and the original four
directions. Six exact integral 4×4/49 bases were reconstructed.
All 860,052 bounded bridge release packets with at most four
additional private gates were excluded for fewer integer products.
All 314 archived mixed-chart mod-four tests also failed.

One zero-based gate, 52, has a genuine nonlocal exact integer
deleting tangent. It is the only binary linear endpoint among all
248 single deletions, but it does not yet give a 247-product
formula. Tested second-order directions, including the finite
8,192-setting pool, fail. For a meaningful next step, search the
remaining nonlocal first-order nullspace for a simultaneous
quadratic correction, or try a different parity/topology chart.
No push or publication.

## Full quadratic and widened parity checkpoint

See ../ultra1-square-seven/quadratic-followup/CHECKPOINT.md. No ordinary
square count below the earlier 248/Z (including the owner's untouched
ternary 248) was verified. The owner's deleting tangent now has a
167-equation second-order obstruction on the *entire* 398-dimensional
normalized binary affine space. Nine new exact double-mask 248
formulas and 26 exact exterior basis variants were independently
replayed. All nine additional linear deleting routes also fail
quadratic continuation in their fixed target lines. Whole F2 packet
replacement is excluded through seven original gates in the owner
seed, and in the precisely described class of eight-gate extensions.

For the mixed 246 diagnostic parity source, ambient splits and all
two-to-three nonzero parity replacements fail mod four. One 47-gate
binary basis exchange is genuine but none of its 47 choices lifts,
including all directed one-slot insertions. The arbitrary parity-zero
extra gate and moving-deleted-ray curvature remain open. Next avoid
more single chart tangent polishing; seek a coupled phase transition
which changes at least three parity terms, a genuinely new exact
4×4 integer primitive, or a more distant ordinary square starting
geometry. All files remain local on the Mac.

## Nonlocal bowtie anchor release

See ../ultra1-square-seven/bowtie-global/CHECKPOINT.md. In exact compact
coordinates the residual left by the 154 pinned integral anchors is a
4-row multiplication with 31 middle entries across two four-by-four
cliques sharing one vertex. The entire first-order compact correction
image of the 154 anchors has dimension 100 over Q, certified by 642
independently reconstructed rational null vectors. The full image
integrates into a simultaneous exact affine integer family: three
free middle-factor ports (93 directions) and seven compatible
multiaxis directions. Independently verified exact cross-phase port
flips give 26 additional ordinary 7×7 witnesses, without reducing
246/Q or 248/Z. The next untested record route is an exact compact
rank-93 (Z) or rank-91 (Q) solve modulo this entire 100D release
space. No publication.

## Compact quotient rational curves and exact parity exclusions

In `../ultra1-square-seven/quotient-search/CHECKPOINT.md`, six nonconstant
compact rational curves with genuinely moving anchors are verified by a
complete denominator-cleared polynomial identity over Q. Two separate
248/Z and two 246/Q exports passed the repository C++ verifier on all
117,649 coefficients and three noncommuting-block tests each. The pole
search reaches 249/Z, not a count improvement. The stronger binary
carry result excludes 24,649 ordered pure phase-pairs at unchanged
parity assignments by 314 separate mod-4 tests including the complete
projected anchor release. Changing parity or intersecting independent
exact curve directions remains open. Work is local only.

## Exact multi-parameter ordinary 7×7 families

The full local checkpoint is `../ultra1-square-seven/surface-search/CHECKPOINT.md`.
The 246/Q and 248/Z ordinary upper bounds stand. The new exact rational
charts have four and six independent parameters modulo physical basis
changes respectively, using mixed anchor-release expansions and
commuting universal port shears. Independent polynomial and physical
Brent replays are preserved. For their smaller 3D and 4D parent charts,
all three pair-factor matrices are provably full column rank throughout
the regular domain. Continue with new several-leg moves or the singular
intersections, not fixed-pair deletions on those regular charts.


## Reusable exact coefficient compiler and seven-square pair space

Continue from `../ultra1-square-seven/packet-compiler/CHECKPOINT.md`.
The verified Smirnov Laurent leaves now have termwise regradings and
exact integer coefficient compilers, with lower same-source finite
bounds on square families 3^h, 4^h and 12^h. This does not change a
flagship square count or claim a new asymptotic exponent. Six explicit
small witnesses have independent C++ Brent replays.

`../ultra1-square-seven/packet-redesign/CHECKPOINT.md` closes whole
internal 114/116-dimensional pair-space seams for six seven-square
charts. A reduction in this line has to leave that space or release
more anchors. The independently verified 248/Z ordinary formula in
`seam-round` is preserved.


## Small-degree CRT and ordered Laurent charts

Continue from `../ultra1-square-seven/jet-moments/CHECKPOINT.md`.
The degree-block and Hermite CRT identities are fully integral.
For the same regraded Laurent matrix leaves this reduces the count
bounds at 3^96, 4^163 and 12^80 by 68.5%, 67.6% and 74.4%, respectively.
The independent finite comparison goes below N^2.77 at 3^176 and 12^147,
which beats all padded compositions of the 14 specified ordinary
integer leaves. It does not claim global priority, an exponent change,
or improved direct flagship square ranks.

The 24-slot integral ordered 2×4×4 charts are another construction.
Their word restrictions have exact independent replays, but their small
examples do not beat known ordinary counts. Uniform physical types
cannot prune their slot count exponentially. The signed and fixed-chart
private-scalar exclusions, source data and independently counted results
are preserved in the same directory.


## Shared upper Laurent jets; new 6 and 18 recursive families

Continue at `../ultra1-square-seven/jet-cover/CHECKPOINT.md`.
Exact shared upper-jet extraction with integral unit CRT lowers the old
same-leaf budgets a further 26.5%, 30.3% and 37.1% at 3^96, 4^163 and
12^80. Independent integer histograms confirm the 14-reference-leaf
composition comparison at 3^168, 4^800, 12^138 and 18^85. The verified
rectangular sources also yield an exact compiler below direct rank-153
recursion at 6^80, not a 140-product exact 6×6 algorithm. These are finite,
constructive same-source comparisons, not global exponent or rank records.
Independent GMP logs check every coefficient of three example circuits.

`../ultra1-square-seven/secondary-grade/CHECKPOINT.md` holds adaptive
signed cancellation partners and two improved integral Laurent degree
profiles. `../ultra1-square-seven/valued-flips/CHECKPOINT.md` holds the
valued near-ray flip elimination criterion and scoped unsuccessful searches.
No new ordinary rank or border-rank reduction. The original 7³/248Z
certificate and all owner files are preserved. No release or push.

 
## Integral one-slice speedups and lower paid widths

Continue from `../ultra1-square-seven/integral-speedup/CHECKPOINT.md`.
The primitive-Z tensor semiring and the PID of integral Laurent series
allow one-slice spectral deductions over every associative unital ring.
Unit-weight simultaneous dyad cancellation reduces the paid width 4→2
for Strassen, 9→6 for Smirnov3, and 16→12 for Smirnov4, and yields
paid width 12 for a mixed 140-Laurent-slot six-square recursor. Its
coordinate-independent spectral inequality is exactly certified below
2.585, which is a restricted construction, not a world exponent or
native finite square rank. Independent checks and complete reduced
Strassen coefficient identities are preserved.

The exact projection bounds for small CW and Strassen dyads persist
under all tensor powers even with nonseparable full-support weights.
Continue beyond fixed diagonal reweightings on those sharp charts if
seeking a better lower paid width. No source was changed or published.
