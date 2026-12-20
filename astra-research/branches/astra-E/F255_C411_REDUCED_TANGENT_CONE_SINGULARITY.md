# c411's reduced 63-term decomposition germ is singular

Work over rational coefficients, with geometric assertions after characteristic-zero field extension. Fix the tensor ⟨3,3,9⟩ and order its 63 triples. The point is the public c411 ZT witness, `naive_addition_reduced_ZT/3x3x9_m63_c411_ZT.json`, with the baseline factor normalization used in F193. This is a result about the local parameter space of ordered decompositions; it is not a rank lower bound.

## Exact affine-scheme and tangent-cone data

F193 computes its affine equation scheme tangent space T of dimension 287. Calling its exact ordered basis coefficients c_i, put λ=c263−c265. F236 supplies a first-order tangent with no second-order lift: the row indexed (3,19,21) has identically zero derivative, while its second coefficient on that direction is −1. This alone certifies non-smoothness of the equation scheme, not its reduction.

F239 expands every structural zero-Jacobian row to second degree. The 128 nonzero quadratic forms all factor as λ times a rational linear form. The 52 projective companion rays span a 29-dimensional space L, with λ independent of L. F241 separately verifies that the complete differential of first-factor projective disparity on the 27 originally proportional pairs has rank one, with functional λ, visible on 15 pairs. Therefore the tangent cone of the reduced germ lies in H∪K, where H={λ=0} inside T has dimension 286 and K={μ=0: μ∈L} has dimension 258. Indeed the linear equations of T and the structural quadratic initial forms belong to its initial ideal, also as elements of the radical defining ideal before taking initial forms.

## Both cone parts are necessary

1. F228/F231 has one exact seven-parameter fixed-first-factor deformation, with seven independent derivatives modulo the appropriate gauges. The ordinary global/term gauge and independent pair mixing directions together have dimension 276. Acting on the fixed-first-factor family by these actual gauge parameters gives one rational map with derivative rank 283 at the point, all first-factor pairs remaining proportional. Thus the cone contains a 283-dimensional linear subspace of H, and contains a point outside K. Each vector in the derivative image is the leading direction of a regular curve obtained by a straight parameter line near the origin.
2. F253 reconstructs three actual rational curves with derivative λ=1, modulo no formal approximation assumption. F255 verifies each after multiplication by D³ using integer polynomial arithmetic: D has degree25 and D(0)=1, and all 1,620 touched tensor entries satisfy the coefficient identity exactly over Z[t] with the appropriate normalized integer denominators. Each arc splits the same 15 original first-factor pairs to first order. For independent regular samples t=1,2 all 63 products survive, A has 12 pairs and39 singletons; B,C have63 singleton rays each. In particular the cone has a point outside H.

A closed cone contained in a union of two proper closed linear loci but lying in neither is reducible; a smooth reduced germ has a single linear tangent space as its tangent cone. Thus the **reduced germ is singular**. Combined with the differential rank and cone containment, its local dimension lies in [283,286]. This does not classify the irreducible components of the germ or prove that either cone locus is filled completely.

## Reproduction and limits

- Exact tangent: `F193-3x3x9-3x3x9_m63_c411_ZT-EXACT-TANGENT-LIFT.json`.
- Pair differential and companion rays: `F241-C411-EXACT-PAIR-SPLITTING-TANGENT-FUNCTION.json` and F239.
- Regular seven-dimensional fixed-A chart and its smoothness separately: `F231_C411_FIXED_A_SMOOTH_SEVEN_PARAMETER_THEOREM.md`.
- Actual split curves: `F253-PAIR-SPLITTING-PER-COORDINATE-RATIONAL-RECONSTRUCTION.json`, SHA256 `7220d074f7532e51d46da0af54f5cce529031250f9619e4698c18d06fdc198d1`.
- Independent cleared-identity replay: `F255_verify_split_curves_and_reduced_singularity.py` and `F255-C411-EXACT-SPLIT-CURVE-AND-REDUCED-SINGULARITY.json`.
- F256 tests rational poles,∞ and the exact coefficient 0/±1 breakpoints of these curves. None gave rank62 in this restricted boundary-receiver menu; nothing here excludes rank62 elsewhere.
