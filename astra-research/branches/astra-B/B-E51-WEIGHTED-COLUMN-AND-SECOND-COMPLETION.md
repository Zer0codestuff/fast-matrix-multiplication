# E51: weighted column reduction and independent C completion

All witnesses are over Q and stored only on this computer. Write d=(n−1)/2,
t=d−2, D=d for the synthetic vertex, L=d−1 for the last real vertex.
Let K be the set of k real selected rows. Start with the one-defect
reverse-gap A portfolio and improved Γ pivot at shape (2d−k,n,n):

    r_gamma = R_odd − 2d² − 6d − k(8d+k) − 2 binom(k,3) − 1.

## Weighted column reduction: subtract k additional products

For h in K and j≠h, raw column correction slot 5 is the product
of three A/B/C factors

    A_j = Y1^A(h,j) − Y1^A(h,h),
    B_j = w_j · (−defect3^B(h)),
    C_j = Y2^C(h,j) + Y3^C(h,j),
    w_j = 1 for real j, w_D = −t.

The combined two lower raw X halves have weighted row sum zero:
if the two real sums are L0,R0, substitute (L0−R0)/t in the
missing entry, so the two weighted sums are L0 and −L0.
The closing potentials satisfy Σ_j w_j(a_j+b_j)=0, thus Σ_j w_j C_j=0.
Every C_j for j∈K, including the diagonal, vanishes from the lower-column
projection. Subtract A_D from each retained A_j and remove j=D.
One exact reduction per h; the groups are disjoint and avoid cubic pair
pivots. The archive processor instead picks the real L pivot after
normalized exact row elimination; either gives the same count.

D independently checked the symbolic identities, selected diagonals and
all 14,932 descendant rows of n33,k3. Exact Brent checks and 3
noncommuting block trials, zero violations: 29×33×33/14,932 on
997,359,561 equations; 43×47×47/40,790 on 9,022,530,169;
18×33×33/12,600 on 384,238,404. The n33 arithmetic compiler using the
synthetic pivot costs 118,109 native linears (versus 118,076 at rank
14,935). With rotated output it costs 117,956 linears (118,913 including
the number of outputs). Gauge-first transformations were independently
replayed, not selected. These are counts, not times or observed accuracy.

Restricted cap64 comparator, same E48 first stage and E45/E49 fixedpoint,
E43 and earlier E51 on both sides: 552/45,760 formats improve, 84 native,
1,228 summed rank difference. E.g. 51×62×62: 86,293→86,262.
Ledger B-E51-COLUMN-AGGREGATE-CLOSURE-cap64-wide.json. No literature-wide claim.

All three pair-product maps of the 14,932-term fixture are injective
over Q: ranks 5,530/5,530 in the three-marked ordinary orbit quotient
at prime 65,521. The raw archive was checked exactly for equivariance
under both generators of S9 on ordinary labels. A putative nonzero
kernel vector has a nonzero coordinate on a tag using at most three
ordinary names; averaging over their stabilizer retains that coordinate.
All such three-point stabilizers are conjugate to the one tested. This
rules out the fixed decomposition's remaining single-leg eliminations,
not a new decomposition or a lower bound for the full tensor.

## Synthetic C-column swap: subtract one more by changing the support

The E35 defect omits the last adapted row of A and permits an arbitrary
lift of its dual missing column of C. Write Z_j for the last adapted row
of C with original column labels (deleted lower columns set to zero) and
choose any h in K. Change only

    C_ad[2d,2d]  ←  C_ad[2d,2d] + ξ,
    ξ = −(Z_h + Z_L).

In the normalized P/t,Q basis only raw P row D has a nonzero
coefficient on the last adapted row, −1/t. The last Q column is all ones
except its entry −t at D. Consequently δX0(D,j)=−ξ/t and
δX1(D,j)=+ξ/t for every real and synthetic j; all other X
coordinates are unchanged. For the latter equality at synthetic j, the
missing X1 equals (upper row sum−lower row sum)/t and the last Q
column sums to 2 on upper indices and d on lower ones.
Thus Γ and all individual real potentials stay fixed. For the synthetic
potentials, δq=δs=0, δh=ξ/t and δa_D=ξ/(2t)=−δb_D. In particular
both color sums Y0+Y1 and Y2+Y3 stay unchanged everywhere and every
individual Y at real (i,j) stays fixed. The E38 pair rule and slot-5
weighted reduction remain valid after the lift.

The weighted sum of the P/t rows defining either column defect is
e_(2d): real upper/lower rows sum to e_L; the synthetic row cancels that
component and leaves the last adapted coordinate. Real Q rows h and
d+1+h are e_h+e_L and e_h+e_L−e_(d+h), respectively. Therefore the
C factors of column slots 1 and 4 for real h are Z_h+Z_L+ξ and
Z_h+Z_L−Z_(d+h)+ξ. The lower column d+h is deleted; both vanish.

The prior C masks remain except d products (D,j),slot1, whose former
zero common defect becomes ξ. For real edge and π factors in those
masks, the shifted C half sums occur only in slots 0 and 8, not in the
masked ones; masked vertex factors use real diagonals. Masked C
boundary slots 16,23,27 use −(Y2+Y3) or Y0+Y1. Slot 5 in column terms
is a paired sum. Slots 0 and 3 are structurally killed by A on the
first defect, regardless of C. In target row h, all d distinct slot-1
products over j≠h are new omissions. Slot 4 on the real outgoing
columns was counted as killed in A previously, so count only
(h,D),slot4 as one other new omission. The two sets are disjoint from
cubic moves and the slot-5 aggregation. Net gain d+1−d=1,
giving r_gamma−k−1.

Replay: materialize_E51_synthetic_C.py 33 3,4,5 3 --formula.
The original scouted version, equivalent h=3, is
29x33x33_m14931_Q_B-E51-synthetic-C-ghost-1.txt.gz.
It has SHA256 (uncompressed)
74cb9ea6fd02261ea6b7ca8765128402ee737520334791877c76fa57b276425f,
997,359,561 exact Brent checks and 3 noncommuting trials, zero violations.
A distinct rank/linear tradeoff: 119,760 native linears.
The 16 restored terms with common C factor have an exact rank-16 pair
tensor on this fixture, so no additional identical-C collapse there.

## Coupled A exchanges after the synthetic C column swap

The new C zero defect covers every slot-4 column correction in target
row h, including all real destinations. This frees use of the A
high-pair pivots on only that row at a cheaper product price. The
following three disjoint changes can be installed simultaneously on
the original reverse-gap chart (4 exterior anchors, 3∈K⊆[3,d−2]):

1. On target row h, for each real j outside K except j=1, replace
   A edge(h,j),slot0 by π(h,j),slot4; slot11 of this new π is
   identical. In the exact reverse-gap chart, varying this old
   z(h,j) solves for the changed lower coordinate v_j only (for
   j=L it is the solved last lower coordinate), with no change to
   the gap D_h or Γ. In raw real colors only Y1(h,j) and Y3(h,j)
   receive opposite increments, while Y2(j,h) and the A diagonal do
   not change. Therefore the outgoing π responds with unit nonzero
   coefficient, each of these j is independent, and every previously
   fixed incoming π or cube is unaffected. The old column slot4
   twin survives as a C zero. One old omission exchanged for two new
   omissions: d−k−1 additional savings in total.
2. On each other selected row b, replace cube(2,b,0) with π(b,0),
   slots4 and 11. In the explicit coordinates, changing the former
   cube shifts Pbar_b0, P_bb and x in a way that changes only the
   physical u0 of the old ghost solved row; Qbar_b0 moves with
   Pbar_b0, hence all v_i stay fixed. Thus π(b,0) responds with
   unit nonzero coefficient through Y1(b,0), real high-pair balances
   including the b diagonal do not change, and no other cube or
   earlier π pivot is affected. One old omission for two new,
   hence k−1 more.
3. Still on each other row b, replace z(b,L) by edge(b,L),slot3.
   This changes only the lower v_L on row b, so the real high pair
   CD(b,L) changes while its real diagonal and all other real high
   pairs stay fixed. Slot 3 is CD(b,L)+e_b, and
   e_b=Y2(b,b)+Γ=CD(b,b) since Y3(b,b)=Γ identically.
   Thus the diagonal and the only remaining nonzero real high
   term cancel in the weighted row sum; CD(b,D)=0 as well.
   This kills boundary(b),slot15 and column(b,D),slot4 in addition
   to the chosen slot3. Two previous omissions restored (z and its
   real column twin), three new omissions, hence k−1 more.

The old pivot coordinates for these changes are disjoint. Terms in the
cubic rule have only selected real vertices, so none of the changed
outgoing high pairs above is in those cube or edge factors.
The subsequent weighted slot-5 rule uses the same C paired resources.
The three gains total d+k−3 beyond the previous two lifts. In terms of
the original πΓ count this is r_gamma−d−2k+2.

The materializer re-solves the entire Q pivot matrix and checks all
pivots simultaneously. Branch D independently re-solved in *raw
deleted-coordinate variables* (not the relative chart above) for
d5,7,9,16, including nonprefix K and target not equal to 3: improvements
3,6,9,16 respectively, identical to d+k−3. Its d16 99 independent pivots,
18 changed coordinate maps and reversible support masks are in
audit_B_E51_full_A_exchange_uniform_result.json. The A interpolation
change times the C synthetic ghost contribution also vanishes
coefficientwise in that audit.

For n33,K=(3,4,5),h=3: 29×33×33/14,915, from 14,931 after the single
C exchange or 14,936 in the reverse-gap reference.
Archive 29x33x33_m14915_Q_B-E51-synthetic-C-ghost-3-full.txt.gz,
uncompressed SHA256 c0a523dd1b02f3015def22868278b057152ec91837cd5b8ecfb114541095e039.
All 997,359,561 Brent equalities and three noncommuting blocks pass.
Raw tape costs 119,917 linears. Reproduce with
materialize_E51_synthetic_C.py 33 3,4,5 3 --formula --A-exchange=full.
Changing h's reserved j=1 z pivot as well (variant alt) did not make
an additional net gain, so it is excluded from the count. The one C
swap alone is also verified at (43,47,47), nonprefix K=(3,5,7),
target 5, rank 40,789 with 9,022,530,169 exact equations and 3 blocks.
The matched cap64 comparison of the single C swap supplies 553/45,760
wins, 84 native, summed 574. New coupled comparator separate.

An exact one-Γ affine cohort search on B and C after the full simultaneous
A exchanges finds a maximum cohort size 2 in either leg, equal to the
two old Γ zeros that would reopen. It is negative on rank improvement
in that one-dimensional gauge alone; no joint-search exclusion is claimed.

### Last reserved z exchanged for the incoming low pair

The target h retains z(h,1) after the preceding exchanges. Replace it
by edge(1,h),slot8, the A pair Y0+Y1(1,h). This factor is duplicated
in column(1,h),slot1. Both the incoming and reverse π at anchor 1
remain fixed; the old coordinate equation

    D_h = IN(1,h) − IN(h,1) + z(h,1)

shows the physical gap changes with unit coefficient along the
reserved z direction. Because row 1 is outside K, its raw X0 and X1
do not change, so Y0+Y1(1,h) changes by the opposite of that gap via
the scalar potential a_h+b_h. In the now-coupled chart this stays a
unit pivot: every previously imposed outgoing π condition on target
row h can adjust its own v_j independently for j≠1, without influencing
either the diagonal gap or the incoming pair. The old column slot4
twin of z(h,1) stays omitted in C. The selected incoming low pair and
its twin were not otherwise omitted or consumed by the slot5
aggregations. This is +1 additional saving, total d+k−2 after the
single C swap, i.e. r_gamma−d−2k+1.

Exact latest fixture 29×33×33/14,914:
29x33x33_m14914_Q_B-E51-synthetic-C-ghost-3-final-structured.txt.gz
(uncompressed SHA256 4e2703364e997007538e6dc1c0e911ad24e97dca1bb656be276323afb6fe63ec).
Brent exact on 997,359,561 positions, zero violations, +3 noncommuting
blocks. The structured compiler costs 118,337 linears; it checked 8,960
A and 8,958 C factor coefficients as whole sparse forms after using
verified high pair arcs and incoming C paired arcs. Reproduce with
materialize_E51_synthetic_C.py 33 3,4,5 3 --formula --A-exchange=final --structured.
The previous rank14,915 also has a cheaper structured option costing
118,279 linears. These form a concrete tradeoff, not a simultaneous rank
and native-linear improvement over the 118,109-linears rank14,932 point.

Exact one-pivot A screen after the final swap found no further gain in
its 99 independent old-coordinate directions. Extending C's synthetic
column perturbation with the new bottom-row value kept fixed found no
more grace among three exact greedy cohort orders; the protected
variation rank already exhausts the observable 17-dimensional space.
Both restrictions leave open coordinated higher-dimensional changes.

The preceding d+k−3 A construction, without the final incoming pair,
improves 772/45,760 formats, 92 native, 13,949 summed improvements versus
the C-synthetic column swap under the same E48/E45/E49 cap64 regime.
For example (51,62,62) improves from 86,255 to 86,140.
B-E51-COUPLED-AXCH-CLOSURE-cap64-wide.json is the matched ledger;
the d+k−2 stage and comparator are tracked separately.
