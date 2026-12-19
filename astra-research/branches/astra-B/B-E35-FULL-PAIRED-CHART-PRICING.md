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
