# The full D1046 pair spans contain no mixed rank-one dyads

Fix any two of the three legs of the integral Eisenstein-vertex 8³/336
construction D1046. In their 64×64 matrix space let E be the sum of all
48 native 4×4 pair-support subspaces. Over an algebraic closure of a
characteristic-zero field:

1. These 48 spaces are mutually direct (dim E=768).
2. The rank-one points in E are exactly the rank-one points in its
   individual native pair supports. The projective rank-one intersection
   is the reduced disjoint union of 48 copies of P³×P³.
3. Consequently, any exact nonincreasing refactor of **any size** whose
   resulting dyads in that pair of modes all remain in E preserves each
   original leaf subtotal. In particular a sufficient condition requiring
   no constraint on the proposed new factors is that the selected old
   factors are linearly independent in the opposite mode.

The same assertions about E hold over an algebraic closure of F₂ for the
specified reduced plane data; the no-shortening consequence then uses
rank-seven Strassen leaves as long as that is the starting decomposition.
No claim for unrestricted rank 336 or packets that leave the native pair
span with all three mode ranks deficient.

## Exact sector reduction (not just modular rank)

Split each inner regular Eisenstein companion T into its two eigenlines
over Q(zeta), zeta²−zeta+1=0. The columns of S are (1,−zeta) and
(1,zeta−1). In the A,B coefficient legs use the dual block action
S^T M S^(−T); in the transposed stored output use S^(-1) M S. This
distinction is essential in characteristic zero (a different valid
F₄-only sector reduction sufficed in D1114). The verifier can use the
adjugate rather than inverse without affecting subspaces or lines:
det S=2 zeta−1 has odd norm, and its residue is a unit.

For each of 144 planes the projected rank in each of four row/column
sectors is exactly one, with a specific primitive projected row as its
generator. All 36,864 coefficient cross-products are checked over
Z[zeta] with unbounded pairs of integers. Full plane rank four is
independently certified over F₄ (and therefore rationally). Since the
four projected ranks sum to four, the exact plane is the direct sum
of those four rays: no part of the proof assumes that a mod-two
rank-one projection already implies a rank-one lift.

## Rank-one test sector by sector

For sector pair (s,t) of two physical modes, write the 48 exact
rays b_i,c_i. The rank-one generators of its projected E are the
48 b_i⊗c_i. Test the 1,128 columns
`(b_i ∧ b_j) ⊗ (c_i ∧ c_j)`, i<j, in the 120×120 wedge space.
All 48 different mode/sector pairs have full 1,128-column rank after
reduction to F₄, and hence over Q(zeta) and its extensions. This is the
usual second-compound condition, in the sense of
[Domanov–De Lathauwer, Part I](https://arxiv.org/abs/1301.4602);
the new part is its verification and compatibility across all sectors
of this specific integral 336 witness.

For a linear combination of opposite rank-one atoms, the pairwise
products z_i z_j are its compound coefficients. The compound test
therefore says that rank at most one forces at most one coefficient
nonzero. It also proves independence of the 48 sector dyads (apply
it to a putative zero combination). Summing those 16 independent
sector blocks proves dim E=768, in addition to the independent
dense modulo-251 pair-span check D1119.

Now let b⊗c lie in E, decompose both factors by sector, and take any
nonzero block (s0,t0). It equals a single native sector ray pair,
say label i. Any other nonzero block sharing row sector s0 must use
the same label because b_s0 is fixed and distinct native rays in
that sector are nonproportional (also implied by the wedge ranks).
Likewise the column sector t0 fixes all other nonzero b_s. Hence the
whole b⊗c belongs to the single native pair support of i.

For the scheme statement, localize the Segre coordinates at a nonzero
coefficient z_i in some block (s0,t0) and at nonzero chosen coordinates
of b_s0,c_t0. The wedge equations are the individual products z_i z_j
in that block, since the column matrix has a linear left inverse.
After localization they force every j≠i coefficient to vanish and
fix both respective sector rays over the localized ring. In any other
block of that row sector, wedging its first factor with b_i gives a
linear combination of (b_i∧b_j)⊗c_j, j≠i. These vectors remain
independent: wedge their second factor with c_i and use the same
verified compound columns. Thus the vanishing is scheme-theoretic
and forces every other c sector onto its label-i ray. The transpose
argument controls the b sectors. The localized equations give exactly
the corresponding product of linear 4D spaces with their Segre
coordinates, which is reduced. These charts cover all projective
points. Pairwise-disjoint native factor spaces make the union disjoint.

## Refactor consequence

After any already separated state, the selected old subtotal on each
leaf uses a minimal number of products (otherwise that whole rank-seven
leaf would shorten). If a replacement uses only pair dyads from E,
the point theorem assigns each dyad to a unique native leaf and the
direct sum of pair supports separates all subtotals. Each leaf requires
at least the original number of selected terms, hence the nonincrease
budget is tight everywhere; minimality forces the remaining factor to
stay in its leaf's intrinsic mode span. This proves the invariant.

Alternatively, if r selected old factors in the opposite mode are
independent, their r opposite pair dyads are independent as well:
inside a leaf this follows from minimality; between leaves it follows
from the direct pair-support sum. The corresponding flattening has
rank r, and any replacement at most r terms has exactly r dyads
spanning this identical image, contained in E. Thus the earlier
consequence applies without assuming the new dyads preserve E.

## Replay

Run `verify_D1121_DPS48_exact_sector_pair_rigidity.py --rays` to emit the
exact-lift F₄ ray coordinates. Run the C++20 standalone
`scout_D1120_DPS48_sector_dyad_wedge_rank.cpp` on
`D1121-exact-lift-sector-ray-mod4.in` to recreate
`D1121-exact-lift-sector-wedge.log`. Then run the Python verifier
without arguments. The full exact result is
`verify-D1121-DPS48-exact-sector-pair-rigidity.json`,
pin `251064b9d0de512d14c57f2a4ae71fbe3a003d6e8b4de5e96ac55e439fee0adf`.
The actual exact-lift ray file pin is
`bb1065e9c4347d1306059b1bb720886be4f2f7d3b94524db7289da08675ed6da`,
distinct from the earlier F₄-only scout; all 48 ranks are rerun.
