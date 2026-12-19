# Three compatible bands on a one-defect E35 leaf

Keep native axes (2d,2d+1,2d+1), defect coordinate X=2d on each
long axis, and L=d−1. Besides the two strong defect cohorts of
native B and C, native A has an edge/vertex/boundary family with
one long-axis covector g=e_0+e_L+e_X and d-dimensional short
coefficient span. In the raw E35 chart, use edge(i,0) slots 6/9
for real i≠0, vert(0) slots 1/3 and boundary(0) slot27.
The short vectors are rho_i, rho_i+rho_0, the repeated fixed
rho_0 and the synthetic sum up to signs, where rho_i are upper
ordinary S rows. These choices do not touch the strong column
correction tags. The known E35 formula and exact tagged replay
give 2 min(w_A,d)+[w_A≥d] drops when those short directions
are packed in w_A positions of factor A's last long column.

The shared short axis admits this together with C because its
selected upper Q directions a_i from T are dual to the rho_i
(S T^T=I). Put those d upper Q rows at the last d positions
of G0 (in reverse order), then fill the other positions with
the lower standard basis. At a tail of width w_A the A left
coefficient map G0^T packs precisely the needed rho flags; at
width w_C the C right map G0^(-1) packs the corresponding a
flags. When w_C>d use the lower coordinate block, where the
b_i=a_i−ell_i and final b_D provide additional strong
directions. The all-short width gets the extra dependent
cohort as before.

On the other shared axis choose G1 equal to identity except its
last column g. Then G1^(-1)g=e_X so A's long line reaches the
missing column, and e_X^T G1=e_X^T so B's defect row remains
pure. Choose G2 as in the two-band proof, with its distinguished
coordinate X located inside the missing B column band. The
remaining C mask is therefore preserved. The three variable
basis changes preserve the underlying trace tensor. Thus on
A/B/C compatible tail bands of widths w_A,w_B,w_C:

    rank <= r_E35-one(d) − d·(w_B+w_C) − d·[w_C=2d]
                         − 2 min(w_A,d) − [w_A≥d].

This needs three actual absent support bands; it is not a full
level-(2d,2d+1,2d+1) rank bound. On a given outer leaf the A
and C bands along the short axis can be nested via the common
basis; for independent arbitrary non-nested short masks the
duality construction need not fit.

At d8 with all widths 8, the exact projection uses 2,401
products, saving 145 from r=2,546 and 17 additional products
relative to using only B/C strong bands. Its three omitted
index sets contain 8 coordinates in each factor. All 21,381,376
exact masked equations and three noncommuting block tests
pass. Reproduce with materialize_E35_one_defect_three_bands.py.
Archive 16x17x17_m2401_Q_B-E35-one-defect-three-bands-A8-B8-C8.txt.gz,
uncompressed SHA256 a56773cbf697b232fc682297de9d8e8b7da40e1d2d698137f6799314891d72c3.

## Uniform full Winograd propagation

For d≥5, use widths (2d,2d−1), (2d,2d+1), (2d+1,2d)
in Winograd. In product 6:
- A's high inner column only occurs in A22 (the shorter row
  block), so A misses its single last short row in that column.
- The high B inner row only occurs in B22 (the shorter output
  block), so B misses its single last output column in that row.
- The high C output column only scatters through C21 (the
  shorter row block), so C misses its single last short coefficient
  along the long row.

Thus the dual short sets are the same single tail, the long
coincidences hold, and all three projected families apply. The
composite rank is bounded by

    2 R2(d) + 2 R1(d) + r51(d,1) + 2(Re(2d)−7d) − (2d+2)
      = (56 d^3+300 d^2+259 d+36)/3

on (4d−1,4d+1,4d+1). Here the even one-cut source is the
original first primary-cut theorem, and the E51 chart uses k=1.
Compared with independently applying B/C alone to the same
geometry, the third A band saves two additional products.
The source palette finite scan (outer axes at most five,
balanced allocations with all proper high masks) found 677 raw
triple-eligible support patterns; 8 strict direct rank gains
relative to the named matching B/C and broad cap comparator,
all with this Winograd usage (two products each). See
B-E35-THREE-BAND-OUTER-PATTERNS-cap96.json. No worldwide claim.
