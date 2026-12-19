# Coupled lower-C rows without counting the B column voucher twice

Assume d≥5 in the native singly deficient chart (2d,2d+1,2d+1),
L=d−1 and X=2d. For each h in 1,...,L−1 except 2, native C
has the fixed left ray l_h=e_d−e_(d+h) and the raw lower
right family (write lambda_i for the signed lower S rows):

- edge(h,i) slots 1 and 4: lambda_i and lambda_i+lambda_h;
- vertex(h) slots 2,4: lambda_h twice;
- column(h,i) slot5: lambda_i (real i≠h) and sum lambda for synthetic;
- boundary(h) slot16: sum lambda.

The edge(2,3) slot4 is already removed by E35, hence exclusion.
For h ordinary nonexceptional all formulae and the B boundary19
ray rho_h⊗e_X are checked from every raw tagged factor at d7/8/12.
See `audit_E35_C_lower_raw_slots.py` and its result JSON.

For C's extra rows use a narrower suffix of u selected lower
lambda_i coordinates. Put those pure lower directions first in
G0's suffix flag; put upper alpha from T next. Choose the u lower
names from the first w_C−u upper names, so all their matching
alpha_i are present in the wide C band. Each selected pair
alpha_i,lambda_i already captures beta_i=alpha_i−lambda_i, so
the wide strong C cohort still gives d*w_C (plus d at full width).
The ordinary A star families now have effective hole widths max(0,
w_Aj−u), using the upper dual basis above the u lower slots.
For w_C≥2u+2 there are enough ordinary choices: among these upper
names at most h=0,L are unavailable as lower pivots. For w_C≥2u+3
we can also avoid h=2 and make every one eligible as a C star.
Otherwise at most one chosen name is ineligible.

On the other shared axis, choose a B upper carrier p with
p[X]≠0 and l_h·p=0 at the distinguished physical coordinate X.
The B lower carriers beta_h=g_h−lambda_h have l-frame pairing
exactly the identity on the selected C stars. Use beta_h cleaned
against p as the basis column at C row h's intended physical
location. Clean other basis columns against p and these selected
beta_h columns; complete with similarly cleaned units. This sends
all chosen C left rays to their intended single coordinates and
keeps the original e_X pure. If a selected C row lies inside the
wide B band, its beta_h contributes exactly the old strong B
cohort, so the C column-five terms are **already counted in B**.
Those rows add only the C edge/vertex packet: u terms if h is
not a selected lower name, 2u otherwise. If the C row is outside
the wide B band, the extra column-five terms are disjoint and add
u or u−1 respectively. Synthetic terms never used for u<d.
The B narrower staircase assigns only regular stars on the
remaining physical columns; these B upper rays are annihilated
by every l_h and are therefore unaffected by the lower cleaning.

This produces a useful quadratic masked-leaf family: take one A
band width d, B wide width1 (no B regular extras), C wide width d
and u additional C rows of width u, for u=floor((d−3)/2), d≥7.
All additional C rows are outside the wide B band; use u eligible
names among the selected lower columns. The C extra packet saves
u(3u−1), while A loses 2u+1 relative to its older A-only price.
Net rank improvement against that named analytic three-single-band
certificate: `3u²−3u−1`. This is not a full matrix multiplication
bound unless an outer routing creates exactly these holes.

- d8 fixture B8, A8, C8 plus four C rows of width3: **2,387**
  vs 2,401 when the actual old three-band witness is projected
  onto these identical masks (no additional terms die in it).
  All 21,381,376 exact coefficients and three noncommuting tests
  pass for both. In the first gauge the rank improvement costs 198
  extra linear operations (22,903 vs 22,705), so report the tradeoff.
- d12 uniform family W=1,u=4: **6,930** vs analytic 6,965.
  All 225,000,000 exact masked coefficients and three noncommuting
  tests pass. Digest and full masks in `24x25x25_m6930_Q_B-E35-one-defect-triple-staircase-s0-A12x1-B1-0-C12x4x4-certificate.json`.

## Uniform Winograd C-only large-strip family

For d≥5 set n=2d+1, 0≤s≤d−3, and use the exact Winograd
outer widths `(2d,d)`, `(n,2d)`, `(n,n−s−1)`. Global shape
is `(3d,4d+1,4d−s)`. Product 6 has shape (2d,n,n), no A or
B holes, and scatters C to blocks (0,1), (1,0), (1,1) in trace
order: its only missing entries are the last s+1 C rows over
its last d short columns. This follows directly by taking the
coordinatewise union of those three block supports. Consequently
one may substitute:

- Ordinary strong upper layout: C rebate d² (one last row).
- Pair layout with u=floor((d−3)/2): rebate
  `d² + 2us + (u−1)min(u,s)`; all selected lower C rows are
  outside the nonexistent B hole and their column-five packets
  add rather than overlap.
- Fully lower layout: the entire d-wide short band is lower.
  The only pure-X strong C ray contained here is B_D=e_(2d−1),
  giving d; every selected extra ordinary row gives its full
  `3d+1` packet. Rebate `d+s(3d+1)`. These are all different tags.

Take the maximum rebate. The lower layout saves **2d²−7d−3**
over the same strong-C wrapper when s=d−3. An explicit uniform
full rank upper bound follows from charging the five other shapes
and the untouched duplicate exactly as routed: write R_d for any
known exact cube rank at d, R_e for even cube (2d), R1/R2 for
one-/two-defect odd leaves at this d, and F=max(rebates). Then

    rank <= 2R1 + R2 + R_e + 12R_d + 2d² + 2d(n−s−1) − F.

Indeed the other leaves have dimensions (2d,n,n), (2d,2d,n),
(2d,2d,n−s−1), (d,2d,n), and twice (d,n,n−s−1). Pad the third
into even cube, use four d-cube products and 2d² scalar fringe
for the fourth, and four d-cube products and d(n−s−1) scalar
fringe each for the last two. This explicit uniform fallback
need not attain the examples' stronger exact rectangular leaf
prices. The C-only local d8/s5 full-lower fixture verifies rank
2,413, all 21,381,376 exact coefficients and three noncommuting
block checks. No global optimum is asserted.

## Verified complete outer instances and recursive propagation

`45x61x57_m69796_Q_B-E35-C-lower-outer-hierarchy.json`: 69,796 vs
69,864 (−68), all 64 Winograd outer identities and all seven
exact archived leaves; 7,695 independent output blocks checked.
Changed leaf rank12,599 with all 831,168,900 exact projected
coefficient equations. Source Orly archive fingerprints are
in B-E35-C-LOWER-PUBLIC-LEAF-PROVENANCE.json; the 11,384 sibling
triangle bridge leaf is verified independently here too.

`72x89x87_m220616_Q_B-E35-C-lower-outer-hierarchy.json`: 220,616
vs 220,644 (−28), 64 Strassen outer identities and exact archived
leaves; 18,792 independent blocks. Changed leaf rank36,120 with
7,938,810,000 exact projected equations. These are exact
hierarchical proofs, not physically flattened global Brent replays.

Matched ordinary closure starts by adding 98 improved old-only
recipes from the *same* stencil/width palette. Then new labels
improve 103 distinct formats: 85 direct and 18 propagated, with
2,089 saved products summed across formats. The closure admits
only exact crop, split and tensor products; nine checked
provenance trees are in B-E35-C-LOWER-MATCHED-FIXEDPOINT-cap96.json.

## Uniform raw coefficient derivation (not inferred from samples)

In normalized coordinates P/t,Q (t=d−2) let `X_b(i,j)` be the
unshifted view and `Y_b` the source view. For real j the upper Q
row is `(alpha_j,0,1)` and its lower mate `(alpha_j,−lambda_j,1)`;
the special inserted Q row is `−t e_X`. The lower P row of h is
`−T_h` in the lower block. Consequently, for `Z(h,j)=Y2(h,j)+Y3(h,j)`
with real h<L, the column offsets cancel in differences across h:

    Z(h,j)−Z(0,j) = (e_d−e_(d+h)) tensor lambda_j  (j real).

At synthetic j=D the analogous right form is `sum lambda_j / t`:
the signed Q row-dot is `sum lambda_j − t e_X`, and adding the
special Q row divided by its weight adds the compensating `e_X`.
E35's anchor pivots impose `Z(0,j)=0` for j=1..L−1 directly by
edge slot1, for j=0 by vertex slot2, and for j=D by boundary16.
The weighted row sum is zero for every h, since the normalized
X row closes by the above Q sum and `sum_j w_j(a_j+b_j)=0`
by the source definition. Thus `Z(0,L)=0` as well. Finally
`ell_h=Z(h,h)`, as `Y3(h,h)=Gamma` by the source diagonal rule.
In the actual cyclic recipes this supplies edge slots1 (`-Z`) and
4 (`Z+ell_h`), vertex slots2,4, column slot5 (`Z`) and boundary16
(`-Z` at j=D), up to nonzero rank-term weights. The chart's explicit
drop list removes no such eligible terms once h=0,2,L are excluded.

The B phase of column slot5 is the lower raw column defect.
Weighted P rows collapse to the pure left `e_X` (the upper/lower
T blocks cancel, the S upper sum is canceled by the inserted row,
and its X entry remains). Its right vector is the lower Q row
`beta_h=g_h−lambda_h`. The pairing with selected `e_d−e_(d+h)`
is diagonal since these h are positive and strictly below L.
For B boundary19 the heptad rotation gives `Y0+Y2` at (h,D),
whose offsets cancel. The P upper+lower row is `rho_h` and the
weighted synthetic Q direction is `e_X`. This yields the separate
`rho_h tensor e_X` boundary cohort used by the B/C flow.

## Saturating the full lower C packet

The previous ordinary choice left out h=L and h=2. At h=L the
left ray is e_d (since T_0−T_L=e_0) and its beta_L is orthogonal
to the other lower row directions; their pairing is still the
identity up to scale. At h=2 the sole missing tag is edge(2,3)
slot4, so it contributes the full packet minus one in the
full-width lower flag. Include all h=1..L when that flag is used.

There is also the anchor V(0,j)=Y0(0,j)+Y1(0,j). Because E35
imposes Z(0,j)=Y2(0,j)+Y3(0,j)=0, its offset-adjusted sum is
exactly the sum of the four raw X blocks at row0. In P/t,Q this
is e0 tensor lambda_j (and the synthetic sum). Therefore its
edge(0,j)6, vertex0 1/5, boundary0 20 and column(0,j)2 rays give
2d+2 further products on C's fixed left e0. With B's wide
band empty they are disjoint from all ordinary C cohorts.

Finally edge(i,0) slot11 in C is
`V(0,i) + Z(i,0) + ell_i + u_0`, cleanly
`(e0+l_i) tensor (lambda_0+lambda_i)` for each i=1..L. These
are d−1 additional bridge products supported in the same full
lower rectangle, with no tag overlap. As a result the C-only
mask of d+1 last long rows by d lower short coordinates gives
exactly the counted rebate `3d²+2d−1` (and potentially other
incidental zeros for other d). The Winograd wrapper above can
realize it with s=d, giving shape `(3d,4d+1,3d)` and a relative
savings `2d²+2d−1` over the same conventional strong C patch.
The ordinary chart full-rank formula still holds; this is a
projected subproblem and not an independent complete-format win.

At d8 the complete seven lower stars give rank2,364 vs 2,389
from the real old five-star gauge projected onto identical masks.
The anchor and bridges then give rank2,339; reprojecting the
seven-star archive onto this larger mask happens to reach the
same 2,339, so the 25 is uniform bookkeeping, not a new further
physical gauge improvement. Both full comparison tensors are
verified at all 21,381,376 exact coefficients and 3 block trials.
