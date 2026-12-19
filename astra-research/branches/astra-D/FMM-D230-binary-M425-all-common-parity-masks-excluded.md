# No rank-32 binary grid scheme with any nonzero common row/column masks

Let W be the third leg of a hypothetical exact rank-32 decomposition of
binary ⟨4,2,5⟩. This result excludes the following architecture, independent
of A/B: its 32 W slots consist of 20 physical cell forms, four row forms
with a **shared** nonzero binary mask r on the five column labels, five
column forms with a **shared** nonzero binary mask c on the four row labels,
and three arbitrary further output forms. The two masks are unrelated and
may have weight one (repeated output rays in different slots are allowed).
It is not a rank lower bound for arbitrary W.

## Reduction

D180's coupled bound makes the four standard row-complement cuts have at
least 26 active slots and the five column-complement cuts at least 27.
Before the last three slots, there are exactly 23 and 24 active,
respectively: only the five or four removed grid forms and the associated
row or column parity are absent. The other mask family still has nonzero
restriction when its weight is at least two. At weight one, if the
removed physical coordinate is the sole supported index of the opposite
mask, those five or four further parity terms vanish; the resulting cut
has strictly fewer active terms than required, so all weight-one cases
are already impossible. Thus for weights both at least two, each of the
three arbitrary W must survive every standard cut; active counts are
26/27 exactly. Tensor rank lower bounds on the cuts are 25/26, so
D210's pair-span lemma assigns an annihilator color u_i,v_j∈F₂²∖{0}
to absent A/B physical coordinates. It applies also if an annihilator
space has dimension two, by choosing any nonzero element.

On the (i,j) corner test, the sole term surviving both annihilators is
the grid term, so α_ij β_ij=u_i·v_j, where α and β evaluate the two
physical annihilators on that term. For fixed i, α_ij=0 implies r_j=1
and forces the row-parity B factor to the singleton B direction u_i on
column j. Two distinct such j are incompatible. Mutatis mutandis,
at most one β-zero per column. A complete orthogonal m×n rectangle
therefore requires mn≤m+n.

On a complete nonorthogonal rectangle I×J, α=β=1. The row/column
slices then give grid factors
  A_ij = E_i(v_j) + c_i S_j,
  B_ij = E_j(u_i) + r_j R_i,
where E locates the color in one physical input row/column, and S_j
and R_i are the corresponding parity factors scaled by a binary
coefficient. If both color classes are constant, test A and B against
colors perpendicular to the constant v,u respectively; their pairing
is one, and their distinguished contributions vanish. For mixed
compatible colors exactly one side can vary (with at most two colors).
Use the same perpendicular test for the fixed side and choose the
other test to pair to one; the possible remaining unit term is
killed on the varying side by imposing the additional constraint
Σ_j r_j μ_j X_ij=0 or its transpose, where μ is its color-dependent
evaluation. In all cases also impose cᵀX=Xr=0. On this test
domain the exact remaining coefficient map from grid terms is a
twisted transpose fXᵀgᵀ, with f scaled by r and g scaled by c.
Each omitted direction lowers the actual domain dimension by at
most one; if necessary shrink to the dimensions calculated by D226.
The difference from the target identity has image in a span of at
most three rank-one dyads, from the final three W slots.

On an a×b domain the fixed-space argument of D221 applies with
d≤min(a,b, |supp(c|I)|−1, |supp(r|J)|−1), interpreting empty
supports as rank bound zero. Thus the image has rank ≥ab−d(d+1)/2.
When that is >3 the color assignment is impossible; the D221
rank-one classification also rules out equality 3 at 3×3 and 2×3.
The independent D230 script recomputes both the weaker filter and
the true weighted bit-pattern codimensions, using all compatible
rectangles and exact finite field elimination.

For any remaining colors, restrict W tests to ker(cᵀ)⊗ker(rᵀ),
which annihilates all nine parity terms. Project the first two axes
onto each of the four and five annihilator lines. The target entry
on row i/column j for an elementary projected test is their fixed
inner pairing multiplied by its physical X_ij. The grid entries
contribute products of single binary projected coordinates; the
three arbitrary global slots contribute three rank-one 4×5 dyads
with separately free coefficients on all 12 test-basis directions.
The encoded constraints also impose the necessary exact one-input
slices and all corner products. This is a relaxation of the full
Brent equations; UNSAT suffices.

## Replay

The first, relevant mask weights are 2..5 and 2..4. For each of the
12 pairs, physical row/column permutations send the respective
supports to prefixes. The remaining support-preserving permutations
and simultaneous dual inner GL₂ reduce the color assignments to
a finite list. D226's quotient SAT has **726 UNSAT out of 726**
conservative-pattern representatives. D230 independently enumerates
canonical sets by four independent color multisets (active/inactive
on both axes), rederives the exact dual GL₂ action, matches all retained
representatives and verifies every solver log status. The 8 weight-one
classes also gave 239 UNSAT out of 239 in the same relaxation, but
that computational output is unnecessary since the forced cut
argument excludes them outright. Across all weight classes the
independent census contains 4,367 color orbits before filtering.

Files: binary425_D226_uniform_parity_masks_colored_quotient.py,
binary425_D230_uniform_parity_independent_coverage.py,
binary425-D230-uniform-parity-audit.{json,log}, and the 20 class logs.
No rank-32 algorithm for unconstrained binary ⟨4,2,5⟩ is asserted.
