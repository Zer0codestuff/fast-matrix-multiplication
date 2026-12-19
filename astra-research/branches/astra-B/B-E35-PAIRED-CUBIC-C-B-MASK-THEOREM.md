# A paired C flag with a cubic zero packet, also compatible with B

Take the ordinary fresh-gamma E35 one-defect chart (2d,2d+1,2d+1).
Let S have u real names in 0..d−2 and contain 0,2,3 (so u≥3).
Write L=d−1, alpha_i=e_i+e_L and lambda_i=e_(d+i) on the short
axis. On the long C row axis write T_i=e_(d+i)+e_(d+L),
l_i=e_d−e_(d+i), and e_X=e_(2d). Mask a rectangle with column
span {alpha_i,lambda_i : i∈S} and row span
{e_X}∪{e_i : i∈S}∪{l_i : i∈S except 0}; both have dimension
2u. "Span" here means choosing independent axes to pack the
specified physical row/column coordinates before deleting them.

## The exact cube and triangle equations

For ordinary selected i the explicit E35 ghost is
Phi(e_i)=−e_i⊗alpha_i+l_i⊗lambda_i and Phi(T_i)=0.
The normalized P rows are e_i+T_i and −T_i, Q rows are
alpha_i+e_X and −alpha_i+lambda_i−e_X. In particular with
a,b∈S the usual gamma evaluation simplifies to

    3 Gamma_ab = (e_a + l_b − l_a) ⊗ (alpha_a − alpha_b + lambda_b).

Thus the actual fresh Gamma on (2,3) projects to zero, with
no global gamma modification. Expand Y in the original offsets
against Phi and discard this masked Gamma. For i,j∈S the
four resulting factors have precisely the supports

    Y0(i,j) in span(e_i,l_i,l_j) ⊗ span(alpha_i,alpha_j,lambda_i,lambda_j)
    Y1(i,j) in span(e_i,l_i,l_j) ⊗ span(alpha_i,alpha_j,lambda_i,lambda_j)
    Y2(i,j) = (l_i−l_j)⊗alpha_j + l_j⊗lambda_j
    Y3(i,j) = (l_i−l_j) ⊗ (lambda_j−alpha_j).

For example X2(i,j)+X0(j,j) gives Y2; the T_j terms in
X0(i,j) from the ghost yield the e_i⊗(alpha_j−alpha_i)
contribution and the lower differences in Y0. All four vanish.
Every mixed triple on S in both parities therefore vanishes,
and both monochromatic cycle orientations vanish in both
parities. Count 2u(u−1)(u−2)+4 choose(u,3), with no source
drops of those families for the one-defect chart.

## Remaining tagged contributions and overlap

C's strong X row gives 2du terms (two paired carriers per name).
Ten edge slots per directed distinct pair vanish (all except
half-sum slots 0 and 8). Subtract 2(u−1) already absent on
outgoing row0 and six already absent at the fresh (2,3) anchor.
The four vertex slots 1/2/4/5 contribute 4u−2 after subtracting
the two pre-existing zeros at 0. Column slots 2/5 contribute
u(u−1)+(u−1)^2, excluding the already missing slot5 at 0.
Boundary slot18 for every i∈S gives
−Phi(e_i), because the normalized upper synthetic Q row is
−e_X. Boundary slot14 at i=0 is its opposite by
Y2(0,D)+Y3(0,D)=0. Hence total guaranteed C rebate is

    D1(d,u) = 2du + 2u(u−1)(u−2) + 4 choose(u,3)
              +12u²−10u−4.

For an additional physical B last-row band of width W, write
g_i=alpha_i+e_X and beta_i=g_i−lambda_i, for i>0.
The raw col2/5 strong rays are g_i for i∈S and beta_i for
i∈S\{0}, each with d terms. The g_i−e_X are dual to e_i;
beta_i−g_i are dual to l_i. Include e_X as the last member;
order e_i coordinates before each beta_i extension toward the
B tail when W<2u. If W≥2u, the remaining B carriers g_h,beta_h
with h outside S, plus the synthetic carrier, pair zero with
every selected e_i and l_i. Extend the chosen tail basis by
them modulo e_X, obtaining all W strong B rays whenever
W≤2d+1. For W>0 add dW−(u−1) min(W−1,2u−1):
each paired g or beta already counts u−1 old C column terms,
and e_X and exterior carriers have no such overlap. No other
counted C tag occurs in B's strong column recipe.

For the additional middle-axis E35 defect, C factors themselves
are unchanged (C uses axes 2 and 0). The second completion
only removes, among the listed C tags, all the old slot2/5
overlap groups, the d strong slot4 entries from row0, and
u−1 outgoing slot3 terms plus vertex0 slot1. Thus the guaranteed
C rebate there is D1(d,u)−(u−1)(2u−1)−d−u.
No B wide band is added to this middle-defect variant.

## Fixed physical benchmarks

- d8, u4: C-only 2,270, simultaneous B width8 2,227. The
  literal gamma_C=0 numerical gauge and the regular fresh-gamma
  gauge produce the same C-projected rank 2,270 on these masks;
  the latter was used for the theorem. Arbitrary gamma-zero
  without the support relation is not asserted equivalent.
- d16, u8: C-only 13,494; simultaneous B width16 **13,343**
  versus **14,564** prior full lower anchor at identical B+C
  holes. All 1,214,383,104 exact coefficients checked +3 blocks.
  Two-defect with the same C rectangle **13,046**, all
  1,141,899,264 exact coefficients +3 blocks.
- d21, u3, B width19: guarantee and projected archive
  **31,555**, before extending the C mask to all available
  rows of the physical wrapper.

Direct finite shape scope: uniform 13,148 width/orientation
placements and a narrower targeted palette give two strict
guaranteed full-shape compositions, maximum thirteen products,
against the earlier anchor/sentinel same source controls and
ordinary exact closure. The much larger masked improvement
does not by itself imply a large unmasked rank gain.

## Asymmetric rectangular masks

Retain all 2u short vectors for S, but choose the upper rows e_i
only for i in E⊆S, 2∈E. Put m=|E|, q=u+m; the long flag has
height q. For each distinct ordered pair (i,j) in S² the two
lower forms Y₂,Y₃ always vanish; Y₀,Y₁ vanish when i∈E.
The two cube parities contribute 2*C(u,3)+2*C(m,3), the two
mixed parities m(u−1)(u−2)+m(m−1)(u−2). This is in total
2*C(q,3)−2m(q−2). The tagged remainder is explicit:

- Edge slots 1/4 require only i,j∈S; 2/5/6/7/9/10 require i∈E;
  11 requires j∈E; 3 requires both. Count
  2u(u−1)+7m(u−1)+m(m−1) before corrections, subtract
  2(u−1) for row0 and 4+2*[3∈E] for the original gamma pivot.
- Vertices contribute 2u−2 lower and 2m upper terms.
- Column slots 5 and 2 contribute (u−1)² and m(u−1).
- Boundary slot18 supplies m terms, slot14 at 0 supplies [0∈E].
- The strong C row contributes 2du terms, disjointly.

Thus the C rebate in the fresh-gamma source is

    D_asym = 2du + 2*C(q,3) + 3u²+6um−m²−4u−2m−3−2*[3∈E]+[0∈E].

When m<u prefer E containing 2 and, if m≥2, 0, and not 3.
For the B band the tail can include e_X, then α_i for i∈E,
and β_h−g_h or β_h−e_X for each h∈S\{0}, depending on
whether h∈E or not. These are dual to the selected C rows.
If the B width is smaller than q, order the q columns so e_X
and any W−1 such paired pivots lie inside it. If W is larger,
add any exterior strong B carrier orthogonal to the selected
C rows. Exactly (u−1) terms overlap the projected C cohort
per masked ordinary B carrier inside those q−1. B's added
rebate is dW−(u−1) min(W−1,q−1). For a second middle-axis
defect rather than B, subtract (u−1)²+m(u−1)+m*[0∈E]+d.

The one-defect d8 u7,m1 (E={2}) raw rank is 2167 (C-only)
or 2145 (B width8, C 8×14); both independently checked on
all 21,381,376 exact coefficients and three block products.
The equivalent previous partial-upper-anchor physical gauge
uses the same 8+112 holes and has 2278 products before applying
identical optional common-leg compression. At d16 u15,m1,
B width16 and C 16×30 the exact omission census gives 12985.
The finite *uniform* cap96 closure has no additional wins in
20,140 layouts over the symmetric theorem. This audit does not
price irregular row/column masks or varying outer stencils.

## Whole 78×85×67 composition

The paired-cubic d21 leaf has 31,555 products both on its
minimal C6×6 mask and after exact projection to the actual
wrapper's C19×6 mask (the B width19 is unchanged). The matched
old three-colour sentinel has 31,562 on that same full mask.
All 6,030,764,964 Brent coefficients and three block cases
pass for the full masked leaf. The exact Strassen hierarchy
`78x85x67_m182643_Q_B-E35-anchor-refined-outer-hierarchy.json`
uses this changed leaf and six independently verified ordinary
leaves, obtaining 182,643 versus 182,650 on the same stencil
or 182,660 in the previously frozen scoped portfolio.
