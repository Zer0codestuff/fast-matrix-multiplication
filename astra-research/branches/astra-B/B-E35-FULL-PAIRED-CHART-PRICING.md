# Full paired chart and exact rectangle pricing

This work concerns exact rational E35 masked multiplication, not
an optimality claim over all gauges or about the unmasked literature.

## Completion closes the exceptional real label too

For ordinary i<L, put U_i=e_i, T_i=e_(d+i)+e_(2d−1),
α_i=e_i+e_L and λ_i=e_(d+i). For L=d−1 put

    U_L=e_L−Σ_{i<L}e_i,    T_L=e_(2d−1),
    α_L=e_L,             λ_L=e_(2d−1)−Σ_{i<L}e_(d+i).

The raw normalized P rows are U_i+T_i and −T_i, Q rows α_i+e_X
and −α_i+λ_i−e_X, including L. Put l_i=T_0−T_i (thus l_L=e_d,
l_0=0). The explicit completion formula has Φ(T_i)=0 and
Φ(U_i)=−U_i⊗α_i+l_i⊗λ_i for **all** real labels. For L subtract
Σ_{i<L}Φ(e_i) from Φ(e_L): the upper part is
(Σ_{i<L}e_i−e_L)⊗e_L, while the lower part is
 e_d⊗(e_(2d−1)−Σ_{i<L}e_(d+i)). The identities for ordinary
vectors thus extend with no denominator or special-case price.

A full long basis of C factors is {e_X,l_1,…,l_L,U_0,…,U_L,
 e_(2d−1)} and the full short basis {α_0,…,α_L,λ_0,…,λ_L}.
Both are unimodular. Remaining intermediate axis is untouched.
Physical permutations choose independent subsets or flags on
these axes. `E35_C_full_chart.py` conjugates all three factors
(including the dual action on B), then zeros the exact physical
masks; it uses common reverse-axis trace convention.

For fixed selected short set J and common long set K, a C factor
vanishes iff its short support lies in J and its long support lies
in K. For a one-row B band using the same long set K, each
eligible B factor vanishes iff its right support is contained in K.
A surviving rank is therefore obtained by counting the union of
both zero conditions, not by adding their prices. For each J, a
signed event list from support B, support C and their union
is exactly subset-zeta transformed. This allows complete
search over all long and short subsets at d8, not merely greedy
unimodular gauge search.

## d8 exact, d16 bounded heuristic, d21 orbit census

- At d8, C8×14 and B8: exact 2115 products, 431 omissions from
  2546 and all 21,381,376 coefficients checked +3 blocks.
  Exclusion of a better coordinate permutation in this chart:
  all 120×24,310=2,917,200 positional subset pairs, 90 optimal
  pairs, exact integer support counting. Prior paired cubic 2145;
  previous partial-upper 2278 or 2248 after exact common-leg.
- At d16, identical C16×30 and B16: 12831 vs previous 12985,
  all 1,214,383,104 exact coefficients checked +3 blocks.
  Search was bounded and has **no exact-minimum claim**.
- At d21, fix the short set {α_0,α_2,α_3,λ_0,λ_2,λ_3},
  and price every same-suffix C19×6+B19 realization of the long
  rows in this chart. The requirement list is exactly grouped in
  35 signed orbits, with all orbit multiplicities verified.
  Each of the 17 free names has a 0/U/l/U+l role. For fixed
  special bits and counts cᵤ,cₗ,cᵦ, a required orbit of counts
  aᵤ,aₗ,aᵦ contributes per-mask multiplicity

      C(cᵦ,aᵦ) Σ_{p,q} C(cᵤ,aᵤ−p) C(cₗ,aₗ−q)
                             C(cᵦ−aᵦ,p) C(cᵦ−aᵦ−p,q).

  Exact 34,863 profiles, unique optimum profile (all nine
  special coordinates and five free pairs), gives 31,516
  products versus prior paired 31,555 at the identical full
  holes. Exact ranks for other short masks are not claimed.

## Uniform λ-only rectangle: 4tw + 2w² exact savings guarantee

Let T consist of t nonzero real labels, J⊆T have w labels; mask
short columns λ_j for j∈J and long rows U₀ plus both U_i,l_i
for i∈T. This is a C-only (2t+1)×w rectangle. This construction
uses no gamma assumption: its relevant factor sums cancel it.
The ordinary cells obey

    Y2(i,j)+Y3(i,j)=l_i⊗λ_j,
    Y0(i,j)+Y1(i,j)=(U_i−l_i)⊗λ_j,
    Y2(i,i)+Γ=l_i⊗λ_i,
    Y1(i,i)+Γ=(U_i−l_i)⊗λ_i.

Column 2 and edge 6 each supply tw distinct off-diagonal terms
on (T∪{0})×J. Column 5 and edge 1 each supply (t−1)w on T×J.
Edge 4 has C factor l_i⊗(λ_i+λ_j), edge 11 has C factor
(U_j+l_i−l_j)⊗(λ_i+λ_j): each supplies w(w−1) on J×J.
Four single-vertex factors per j supply 4w. The selected tags
exclude the old row-0 corrections. Keep the pair (2,3) from
lying wholly in J to avoid the two already absent edge slots
4/11. If w=d−1 or J otherwise has both anchors, subtract two.
The disjoint tally is then 4tw+2w² (less the possible two).
No strong C e_X cohort is used or needed. For an even available
height, use one less row and apply the additional physical
crop afterward, never worsening the price. This construction
competes with prior strong/anchor schemes on the same masks;
its rebate may not be added to them.

## Uniform wide paired λ/α window: refinement by 9 + 6s

Set S={0,2,3} in the original two-colour-short formula. Add to
the common long mask the full nine special coordinates
{e_X,e_(2d−1),U₀,U₂,U₃,U_L,l₂,l₃,l_L}, and optionally both
U_h,l_h for s other real h, or just U_h for one extra last row.
The same W long coordinates must be absent in B's last row and
in C's six selected short columns. They include W full strong B
carriers: g₀,g₂,g₃,g_L,β₂,β₃,β_L and the two synthetic carriers,
plus both ordinary carriers per new pair (or only g_h for a
single U_h). Their supports follow from the dual-pairing table:
g_i requires e_X and U_i; β_i adds l_i, and β_L additionally
uses e_(2d−1). The synthetic carrier requirements are {e_X}
and {e_X,e_(2d−1)}.

The 6d strong C terms and all eighty non-column old cubic-mask
terms are separate from those B carriers. The six edge1/6
terms from the newly inserted outgoing row L to S, and the same
six from each extra full pair h, follow from the two sums in the
λ-only proof. C boundary23 at each i in S is proportional to
Y2(D,i)+Y3(D,i)=T_i⊗λ_i (both raw X2,X3 at synthetic row D
are zero); T_i=l_L−l_i+e_(2d−1) now lies in the shared span.
All three boundary terms are distinct from the original cubic
count. We need not include any old column2/5 overlap: the exact
combined guaranteed rebate for W≥9 is

    d(W+6) + 89 + 6 floor((W−9)/2).

Relative to the old same physical B-wide+C-minimal cube bound,
this saves 9+6 floor((W−9)/2) products. At d21 with W=19 the
formula gives 644 omissions, the same as the verified fixed-
short orbit optimum and the physical 31,516 archive. Full
78×85×67/182,604 replay: matched 182,643/182,650/182,660
comparators, 64 Strassen coefficients and 15,678 integration
block outputs, with individually Brent-verified leaves.

## Exact arithmetic and triangular pair-map audit

The d8 structured circuit admits nine exact two-fixed-factor
merges; same-hole 2115 becomes 2106, versus 2248 after the same
common-leg pass on the prior upper-anchor gauge. With exact
signed or projective coefficient CSE and optional separable
pullback, the independently replayed live tape costs **17,538**
linear operations (including rank-wise output accumulation):
5,815+5,382+3,196 forward/trace additions, 1,946 adjoint adds,
and 383+319+497 nonunit scalar operations. All 6318 exact
coefficient arrays of the live tape checked, with all
21,381,376 tensor coefficients and three block products on its
reference archive. This is not a wall-clock measurement or
an unrestricted arithmetic lower bound. On d16, basic matched
structured compilation costs 108,136 linears (12,831 terms),
versus 114,014 (12,985) in the previous cubic gauge.

The fixed d8 chart factorization before these nine mergers has
pair ranks [2115,2106,2115] modulo 65521. Exact rational replay
of the nine two-fixed-factor mergers proves these are the only
single-mode pair dependencies of that particular presentation.
Their support spans disjoint pairs, so the two other legs stay
full rank after taking sums of independent columns. This is
not a tensor rank lower bound or exclusion of redistributed
factorizations. The raw phase2 log from a later wildcard run
is not used: only `...pair-span-leg2-correct-p65521.json` is the
same 2115-term archive.

## Latest scoped exact hierarchy replays

`66x69x53_m101869_Q_B-E35-lambda-only-outer-hierarchy.json`
changes only d17 leaf (34,35,35) to 17,984 on C17×2, from
17,989 on that mask, versus outer 101,874. Independently exact
1,734,722,500 Brent coefficients in the replacement leaf.
`76x81x65_m164207_Q_B-E35-lambda-only-outer-hierarchy.json`
changes only d20 leaf (40,41,41) to 27,962 on C17×4, from
27,968 on that mask, versus outer 164,213. Independently exact
4,521,217,600 Brent coefficients in the replacement leaf.
The 7,550-stencil finite matched scan found 33 same-stencil
local reductions and 22 strict portfolio improvements (max61),
not all materialized. `B-E35-C-REFINED-PALETTE-cap96-budget4.json`.

## Combining the λ-only crop with a same-suffix B band

If the same q long coordinates are missing from C's short λ
columns and B's last row, reserve e_X and U₀, and use t full
(U_h,l_h) pairs of ordinary nonzero labels, avoiding L while
q≤2d−1. Set t=floor((q−2)/2), clipped to d−2, and use the
remaining one slot as U_h outside the pairs, or U_L at q=2d−1.
Then exactly q strong B carriers qualify: e_X, g₀, both g/β
per pair, and an additional g_h or g_L when needed. For q=2d
add the residual e_(2d−1) to obtain the synthetic β_D, while
t=d−2 still. For q=2d+1 add l_L, obtain β_L, and take t=d−1.
The λ-only C count from the full pairs is unchanged. Its two
column cohorts, tw and (t−1)w, overlap the B strong carriers
and are subtracted; its edge and vertex omissions are disjoint.
The guaranteed combined rebate is therefore

    dq + (2t+1)w + 2w² − 2*[J contains both 2 and 3].

Choose J avoiding the two anchors when w≤d−2. If available B
width differs from q, this proof still prices any common-width
suffix not exceeding both holes, with subsequent clipping;
no gain is booked for additional holes outside that footprint.

## Arbitrary rectangle height in the λ-only palette

For height q≤2d−1, select r individual l rows, p corresponding
U rows, and optionally U₀, with r+p+e=q. Each selected row
earns 2w in the basic two families; the apparent diagonal
exclusion in column and edge terms is restored by the two
corresponding vertex terms whenever λ_i is among the w
selected short rays. In particular l_i alone needs no U_i.
For the two extra edge families, let r_s=min(r,w) of the row
names be selected short names, and p_s=min(p,r_s) of the paired
names also be selected. Edge4 earns r_s(w−1), since only its
left l_i and the two short λ directions are needed. Edge11
earns p_s(r_s−1) by choosing i,j among the r_s and the j name
additionally paired. For q≤w take r=q,p=0; for w≤q≤2w use
r=w,p=q−w; for q≥2w first choose all w pairs and use any
remaining pairs, individual l rows or U₀. Thus for any such
rectangle the guaranteed removal count is

    2qw + (w−1) min(q,2w) − 2*[both anchor names chosen].

Choose w≤d−2 names avoiding both anchors. Widths can be thin
or odd, and adding a single even-height row gives 2w extra
when q≥2w. Earlier 4tw+2w² is the q=2t+1≥2w+1 case.

## Ferrers flags and comparison against *all* outer placements

For general C suffix width ρ(x) on each row, choose λ columns
at suffix ordinals p_j. For lower ray l_i and upper companion
U_i ordered so ρ(l_i)≥ρ(U_i), the basic contribution equals
2ρ(l_i)+2ρ(U_i) (widths capped to the λ subset), because the
vertex tags restore precisely the two exclusions at j=i.
A separate U₀ contributes 2ρ(U₀). Edge4 contributes

    sum_i [p_i≤ρ(l_i)](ρ(l_i)−1),

and edge11 contributes one per ordered i≠j when its three
supporting row rays all cover max(p_i,p_j). `E35_lambda_ferrers_price.py`
constructively arranges lower rays before the upper companions.
For the d8 profile (1,2,2,4,5,6), it guarantees 40+12+2=54
omissions, all physically verified (2,492 products, same
profile, 21,381,376 exact coefficients and 3 blocks); the best
contained λ-only rectangle guarantees 33. This is a fixed
family price, not a global assignment optimality claim.

The strongest current portfolio comparison prices **all** 7,550
placements, including those with no eligible new repair. It
compares the same outer palette and same old leaf portfolio:
104 reductions on a fixed stencil, 8 strict full-shape
improvements over 4,600 formats, maximum39. The optional
Ferrers price makes no additional strict full-shape win in
that finite scan. Manifests `B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json`
and `B-E35-C-FERRERS-PALETTE-cap96-budget4-fullmatched.json`.

The exact 58×61×33/53,828 hierarchy materializes the recipe of
53,893 on the same stencil with a 65-product leaf improvement
(12,837→12,772), and beats the earlier filtered comparison
53,889, but is **not** a strict shape-wise win against the all-
placements control above. The rational 1,253-product Orly
ordinary leaf has coefficients beyond signed64 (up to 131 bits):
all 3,240,000 Brent coordinates were checked by seven exact
centered integer-valued binary64 products with a deterministic
CRT absolute-sum bound. The ordinary 12,142-product Sidebottom
leaf is Git-blob- and coefficient-payload-pinned, with a classic
exact full verifier (678,081,600 coordinates). Seven exact
leaves, 64 Winograd identities and 5,742 integrated blocks
in `58x61x33_m53828_Q_B-E35-lambda-only-outer-hierarchy.json`.

`64x69x53_m100405_Q_B-E35-lambda-only-outer-hierarchy.json` is
also completely replayed, −22 versus the all-placements
control (prior100,427), changing to the 17,896 d17 C17×4
leaf (1,734,722,500 exact coefficients). The 9,764-product
normal subleaf uses exact 7-term E49 packing with explicit
public Orly and 40×29 small leaves, and the 16,954-product
ordinary subleaf uses E38 d17 four-ghost completion.

## Two-defect λ-only and the independent F66 A-star band

On the exact (2d,2d,2d+1) E35 source, C's factors keep the
one-defect gauge. The additional middle cut already removed
all C column slots 2/5, and its remaining row0 omissions use
other λ-only tags. In the rectangular λ count, taking out
these two column families changes the base from 2qw to
qw+r_s+p_s. The same edge count remains. At the explicit
choices of r,p above this gives

    C₂λ = qw + w min(q,2w),

less at most the two original fresh-anchor slots if both
names 2 and 3 are chosen. Use d−2 or fewer λ names to avoid
the pair.

F66 A-star rows have vector r_h=e_d−e_(d+h) in the shared
short axis, with h ordinary ≥3. The C λ_j are covectors in
that axis. Their pairing is diagonal up to sign on ordinary
h=j≠0, and pairs to zero for λ_L. Thus by assigning exactly
a prescribed intersection count of star labels to λ labels,
one packs the two independent physical sets via the exact
dual-flag lemma. The other coordinates of A (middle) and C
(long) are independent. Standard F66 for k≤w_A≤d−1 gives
k(3w_A−1) A omissions; only vertex slot1 of an intersecting
name can overlap Cλ, and only if its C upper companion is
part of the masked long rows. Subtracting the shared-label
count is safe and exact in the d8 test.

Fixture: (16,16,17), C9×4, A2×4 with one shared short slot,
drops 22+68−1=89 products, giving **2,296** over Q from 2,385.
All exact 18,939,904 Brent coordinates and three noncommuting
blocks checked. `materialize_B_E35_two_defect_A_lambda.py`.

## Exact hybrid and zero-gamma experiments (no added full-shape wins)

A paired cubic packet on `S` of u names (including 0,2,3) uses
2u columns and 2u long rows. Add v λ-only columns and more
lower rows/upper companions while retaining the whole original
footprint. The λ-only family on `J=(S\{0})∪extra`, with q−1
non-e_X long axes, has price

    2(q−1)|J| + r_s(|J|−1)+p_s(r_s−1) − 2.

Its intersection with the counted old cubic packet is exactly
its old restriction to J₀=S\{0}, worth
2(2u−1)(u−1)+2(u−1)(u−2)−2: the old strong terms use columns
1/4 whereas λ-only uses 2/5, and the original non-column terms
eligible for both are wholly among the old names. Thus add the
price difference rather than double count the old packet.
Physical d8 (u3, q10, w8) exact rank 2,322, validating this
fixed-u overlap calculation; it is not better than every
other packing on those same holes. At all 7,550 matched
outer placements there was one same-stencil improvement and
no new shape-wise win (already priced against the other leaves).

The independently formal gamma variable theorem E35 permits
setting gamma_C=0 while keeping fresh (2,3) anchors in A/B.
This restores only two old cyclic edge terms (5,9), raising the
raw one-defect source count by two. The E35 star fill is unchanged:
its pivots are in gamma-invariant sums, the vertex ell, and
column defect factors. Thus C can use 2u paired columns and
just u long lower/e_X rows, with **no** upper U_i and no need
to occupy row U_2 for the gamma anchor. Strong C gives 2du;
barred cubes 2*C(u,3); edge1/4 give 2u(u−1)−2(u−1); lower
vertices give 2u−2; col5 gives (u−1)². Deduct one additional
already absent edge(2,3)/4 iff both names are used. Relative to
the old fresh-gamma source, after the two revived terms this is

    2du + 2*C(u,3) + 3u²−4u−1 − [both 2,3 in S].

The same B paired suffix cost adds dW−(u−1)min(W−1,u−1) for
W>0. d8 u6, avoid name3, C6×12: ranks 2,327 and 2,280 adding
B width9, all physical coefficients and blocks exact. The
full matched sweep observed no new full-shape win for this
restricted family.

## New local verification checkpoint

66×73×55/113,325 is fully exact, versus 113,364 in the 7,550
all-placement comparator; seven normal/masked leaves, 64
Strassen identities and 10,890 integrated block outputs.
`66x73x55_m113325_Q_B-E35-wide-paired-outer-hierarchy.json`.
The nested 19,983 normal leaf is itself physically verified
on 1,686,744,900 Brent equations, including an explicit
long-axis transposition for its inner mask; the earlier
wrong-permutation file is isolated under `.INVALID`.

Strong d16 fixed-mask arithmetic across the same exact quotient
compiler: old 12,985+98,005, full paired 12,831+93,336, and
new stabilizer simplification 12,831+92,777. The latter tape
was independently compared on all 38,493 factor coefficients.

## Exact terminal-scale transfer and independent reverse-tape replay

The factored adjoint transports all removable terminal scales
from A/B into C and factors the reverse linear channels. Each
of 40 policies is priced interchangeably on the same live
tape. The selected C map is checked on every nonzero dual
coefficient; then an independent archive reader expands the
three executable maps and verifies every original product
factor and weight against the already Brent-verified archive.

- d8 C8×14+B8, rank2106: **17,268**, then exact projective CSE
  on the explicit reverse DAG yields **17,229**; all 6,318
  factors independently replayed (`B-E35-FULL-PAIRED-d8-DELAYED-ADJOINT.log`).
- d16 C16×30+B16, rank12831: **91,928** with all 38,493
  factors replayed. Prior cubic chart under identical CSE and
  terminal-channel policy has rank12985 and **96,641** linears;
  its additional flag stabilizer comparison is separate.
  `B-E35-FULL-PAIRED-d8-d16-LANE-ADJOINT-INDEPENDENT-AUDIT.log`.

## Three independent optimal formal-gamma choices in a fixed chart

The E35 independent gamma-shift theorem allows one arbitrary
linear form per phase. On a fully fixed chart and physical
mask, expand each rank factor as F_i(X)+q_i δ(X). A zero with
q_i≠0 forces precisely δ=−F_i/q_i; a zero with q_i=0 is
fixed. Thus all possible rank reductions for this family are
an exact maximum union of one coefficient-equality class per
phase, plus the fixed zeros. Classes are grouped over Q, and
the complete union search is pruned only by the sum-of-cardinalities
bound. This does not lower-bound unrestricted tensor rank.
`E35_masked_gamma_exact_cover.py` verifies the old source count
at δ=0, then materializes and independently checks the winner.

- d8 raw canonical chart 2,115→2,113, then the same nine
  common-leg merges give **2,104**, independently full Brent
  checked on the same C8×14+B8 masks. Three phase class counts
  1,561/1,560/1,149 before duplicate effect removal. The
  unconstrained zero-cover theorem concerns the raw chart; it
  does not jointly optimize extra nonlocal merges.
- d16 previous arithmetically stabilized 12,831→**12,829**,
  all 1,214,383,104 exact coefficients checked +3 blocks.
  Phase candidate counts 11,441/11,440/7,073. In both tests
  the cardinality upper bound is attained by the first sorted
  triple, so the complete exact optimum certificate is cheap.
