# One-side 8+6 face relation and wide odd cohort

Only C must satisfy P_C=Q_C=0 along the three arcs of a directed ordinary
face. A is completely unconstrained. With the same signs as before,
the six signed mixed A⊗C dyads minus the two signed cubic dyads equal

    −Σ_e (P_A(e)+Q_A(e)) ⊗ D_C(e),  D_C=Y0_C+Y1_C.

Proof: by linearity in A split the arbitrary A colors into the chart
where Y2_A=−Y0_A used in the older 8+3 relation and the residual whose
only component is P_A in Y2. The residual contributes zero cubic
terms. Its two mixed factors at rotation e use P_A on the next arc
and on the third arc. The corresponding C factors are
`y_e−x_(e+1)−x_(e+2)` and
`x_e−y_(e+1)−y_(e+2)`. Summing the two occurrences of P_A on any
given arc a gives exactly `−x_a−y_a`, with all other terms cancelling.
Odd normalized signs fold the barred sign into the third factor;
even source weights are transferred by the exact physical constructor.
The two RHS dyads are native edge slot1 and slot6: Q_A, P_A
respectively, same C factor D_C. Thus one exact pivot per oriented
face using six existing edge receivers. The symbolic exact audit
`E35_triangle_star_weaker_symbolic_pairs.py` reproduces both
14-term relations using all raw color coefficients and a complete
local pair basis. The weak A/C gauges in that program are only finite
local tests, not global obstructions.

A second convenient variant imposes only (P_A+Q_A=0) instead of
P_A=0. Then all six RHS contributions cancel and the eight angular
dyads alone give the identity. This is a thin A geometry distinct
from the older A condition, not a simultaneous rebate.

## Odd two-defect leaf with no A mask

Use S={1,…,s}, 3≤s≤d−1. Choose a fat C rectangle s×(2s−1),
compatible star row functionals and fat column difference space
as in the main potential theorem. There is no shared pairing
requirement with A. Solve the C differential potentials to make
P_C=Q_C=0 on S×S; leave A unchanged. Across the inner edges C kills
slots 2,3,7,10 and on selected vertices C kills 1,2,4,5. Exactly
slots3/10 on (2,3) overlap with the original Gamma kills. At most
two previously-zero row-0 edge terms per selected label and one
boundary slot16 return; the row-0 column slot5 still vanishes on B's
unchanged structural defect. Thus relative to R2 the basic direct
rebate is (4s(s−1)+2s−3). Then install (2 \binom{s}{3}) face pivots
and a single Gamma_B pivot using the reasoning in the main theorem.
The fact that A is unconstrained does not affect the opposite
C kills at the two anchored π slots. Retained B edge slot6 receiver
is D_B on the relevant arc, nonzero before any optional B projection.
With an additional B mask concentrated on a single column g, its
native B functional involving distinct ordinary inputs cannot be a
pure g-only row: independently vary an unmasked long-column
ordinary X entry outside the three-coordinate support of g. This
guards receiver survival in exact materializations; a projection
after a previously certified rank decomposition is always valid.
The auxiliary B count below uses distinct slots and is justified
before the face merges.

## Wide rank rebate with additional one-row cohort

For s≤d−2 select no 0 or L labels. Let w≥2s be the target fat C
width and add the native long X functional as one additional masked
row. The previous (2s-1)-space on the short column axis consists
of differences of (alpha_j,eta_j), j∈S. Adding a single
(alpha_{j0}) spans all (2s) independent ordinary cohorts
there. Append (w-2s) other independent cohort covectors, putting
the ordinary upper α directions first and α0 before any other.
As these are exact native cohort basis rays, all (dw)
products in those directions now die on C's fixed long row X,
disjoint from selected edge/vertex/boundary/face charges.

The signed raw Q_D row has only the omitted adapted X coefficient.
For any chosen upper α_j, (P_C(i,j)) on a selected row equals
the same missing-column contribution as (P_C(i,D)): both have
coefficient 1 on that X after dividing by w_D at D, and the
physical short contribution of α_j is killed. Thus the same
potential makes (P_C(i,D)=0), removing forward boundary slot18
(the C factor (-h_0-h_1 = Y0_C+Y2_C)) for each i∈S.
Each additionally chosen α_j with j∉S supplies s additional
edge slot7 zeros. If one of these is α0 then P_C(0,0)=ell_C(0)=0
from the old stock chart and the unchanged s_0=0, so edge slot10
adds another s independent drops. The total additional improvement
over the basic construction is
`d*w+s+s*p+s*[p>0]` with `p=min(d−s,w−2s)`.

Optionally add the opposite native B one-column mask on u short
rows. Its long covector g=e0+eL+eX pairs to 1 with the selected
X functional and can be aligned with **one** of the s+1 C-mask
row coordinates. The rest of the C row space may be freely chosen
in ker(g). A is unmasked so the middle upper row space can be
chosen independently. The whole opposite-band rebate is
(2\min(u,d)+[u≥d]) from the known edge(i,0)8/11, vertex(0)0/5
and boundary(0)26, disjoint from all selected C charges and
from all Gamma_B derivative recipients. No untested triple
addition of independent counts is used.

## Verification and arithmetic rebase

- Even stock 16³, only C 3×6 / 4×8 / 5×10 rectangles:
  exact paired ranks 2196 / 2164 / 2118; direct all Brent zero.
- Odd native 16×16×17, C-only plus cohort with s3 gives 2304;
  s4 with width10 and opposite-B width8: **2210**; s6 with width14
  and opposite-B width8: **2062**. All masks literal, complete
  18,939,904 Brent +3 zero. A is unmasked. Both wide scores are
  upper bounds and pin only this layout.
- d12/s6/w14/B12 yields **6422** by exact pair installation, with full
  207,360,000 Brent +3 verified. The all-ordinary label case is
  excluded here because β_L differs and 0-anchor charges overlap.
- For any face recipient pair, let updated B rows be F+U and G+U
  after normalizing its common raw C row. Rebase the two dyads to
  `(A1+A6)⊗(F+U) + A6⊗(G−F)`. This removes the duplicated update
  from the second B coefficient vector while preserving products.
  On the exact d8 s4 wide witness 12 pairs use 466 fewer nonzero
  factor coefficients (B −400, A −66); complete Brent +3 zero.
  This is coefficient sparsity, not an arithmetic operation or
  timing claim; the matched factored DAG experiment is separate.
- Current sampled cap64 portfolio scout also tests pinned
  E45/F05/D controls, existing C row pricing and simple same-mask
  output splits. No comparison should be claimed merely from a
  local-price or stock-stencil improvement.

## Two Gamma zeros and the one-defect chart

An ordinary Gamma_B anchor uses the same B factor pi(i,j) in
native edge slots 3 and 10. Our star contains (2,3) and C already
annihilates both fixed pairs at that old anchor, even when A is
unmasked. We can therefore choose another Gamma_B directly,
so that pi is zero on an arrow outside the inner face set, and
inactivate two new slots instead of using a single dense
Gamma derivative pivot. Use an arrow having both products live
or charge either already vanished tag as an uncounted zero.
For 3≤s≤d−2 the ordinary choice i=L out of S and j=3 in S avoids
all counted C edge families (they require origin i∈S) and the
two face receivers 1/6. A B mask may already annihilate those
terms; its counted B cohort uses different slots/vertex tags.
Reanchoring cannot revive the old pair, irrespective of inter-
actions with face updates, because their A⊗C dyads are identically
zero. Retain two products rather than one. The implementation
groups the exact affine equation of every Gamma-dependent B
factor. Joint independent A/B/C Gamma directions tested at
small physical charts have not improved on this two-zero anchor.

With one E35 defect (native 2d×(2d+1)×(2d+1)) the C chart and C
logical invariance remain valid. The C star revives at most s+1
extra old row-0 slot5 products, since B no longer has the second
short-row defect suppressing this cohort. Relative to the full
one-defect rank R1=Rodd−2d(d+1)−4d−1, the C-only basic
rebate **including** the faces and two Gamma pivots is therefore
4s(s−1)+s−2+2 binom(s,3). The wide C cohort rebate from above
is unchanged; if w=2d all of the unique dependent strong C
direction is also removed, so add another d.

For the optional B rectangle in this one-defect chart, k
missing B columns (the same high K tail in both B and C) supports
dk strong deletions on the native last row. The B cohort
directions in the long axis consist of both raw upper/lower
directions and a synthetic direction. The exact pairing of a C
star row i with the real direction labelled j is (d−2) times
Kronecker delta(i,j), irrespective of upper/lower colour. The
native C long row X pairs nontrivially with the upper direction
j=0. Thus choosing upper directions labelled 0 and S first
realizes a maximal s+1-rank joint pairing with the C-star+X row
space; it fits overlapping physical high-tail slots. For the
nested B rectangle, include z further independent left directions
rho_i, choosing max overlap with the marked eligible upper
directions m (exclude 3, at least min(k−1,d−1) if k≥s+1).
The extra ordinary B cohort rebate certified for the prior
one-defect nested rectangle is then z*m+z*min(z,m)+m*[z=d].
Subtract possible overlaps at vertex(h) slot5 when h belongs
to all three marked sets, at most min(z,m,s). Other B receivers
and deletion slots/boundaries do not overlap.

Exact one-defect physical witnesses include 16×17×17 at 2,353
and 2,191 for the single-row B complements; adding 3 or 4 more
B rows yields 2,331 and 2,150 (all 21,381,376 Brent +3).
At 24×25×25, the nested B construction at s6/w14/B7+4 has
6,666 products, zero of 225,000,000 exact Brent +3. These
are masked leaves with literal coordinates in their certificates.

The frame with s4,w10,B8 after two E35 defects:
- same-masks stock prepotential and prefusion **2277+19,830**
  in the identical structured compile/reverse pipeline;
- rank2210, late Gamma **21,022** linears; Gamma before the
  factor DAG/face updates **19,561**, the same projective
  term factors. The extra 466 sparsity from the two-recipient
  transfer does not beat this particular best tape by itself;
- two native Gamma pivots + receiver rebase **2209+19,541**.
  The tape's 6,627 exact normalized factors and all output
  coefficients were independently checked; −68 products and
  −289 linears relative to the archived matched predecessor.
  These counts are not measured times.

## Full compositions already independently replayed

Using the one-defect source in routed Winograd/Strassen leaves,
all ordinary and masked leaves have exact certified physical
factors. The outer stencils were verified coefficient-for-
coefficient and checked on independent noncommuting integrated
block outputs. Full exact hierarchical upper bounds:
45×61×57/69,770 (−9 vs fully reprojected 69,779; earlier 69,780),
45×61×58/70,290 (−60 vs pinned 70,350),
31×45×42/28,681 (−29 vs 28,710), and
29×41×38/22,662 (−10 vs stronger ordinary closure 22,672).
The seven-source matched cap64 scan checks 10,022,152 aggregated
cases. Ordinary and balanced-adaptive fixedpoint cap96 on these
four verified seeds keep all four improvements, without additional
shapes. The cap96 one-defect scan adds two priced high candidates,
not yet part of this verified four-seed statement. No global
novelty, optimum, or relation to Paradigma's separate benchmark
is claimed.
