# F909. Two unrepaired maximum-pole labels must escape any one residue ray, in every width

Private sharpening and structural equality profile of F908, no new unrestricted numeric rank. The conclusion **at least two outside mismatches for every quadratic repair** holds for odd as well as even (t), and the two-mismatch boundary forces a very narrow primitive long span chart.

## 1. Complete-width pencil defect costs at least three physical dimensions

Let (Dsubset k^2otimes W) be any subspace whose full width component span equals W. If its image under a generic single physical covector does NOT fill W, then
[
                         operatorname{codim}Dge3.           	ag{1}
]
Indeed (L=D^perpsubset(k^2)^*otimes W^*) then contains some nonzero (xotimesell) for generic (xin P((k^2)^*)). If (dim Lle2), the rank-one variety meets the projective space of L in infinitely many points, so all of that projective line is rank-one (the defining minors are quadratics; the dimension-zero case is immediate). Two rank-one matrices with independent first directions and independent second directions have a rank-two sum. Hence in the line case with varying first directions, the second factor must be some fixed (ell
e0), and the entire ((k^2)^*otimesell) lies in L. That would make every physical width component of D annihilated by (ell), contrary to its complete width span. This proof includes every characteristic and does not assume the ambient W is the full original width space.

Apply (1) to the complete primitive physical span on at least one of the two long sides, known to be generically evaluation-deficient in a (P=2m) arc by F905. It is important to use **all** primitive coefficients for (1), rather than only the coefficients from the chosen coalesced group, since the latter might not have complete width component span.

## 2. Consequence for residual determinant repair

Retain (Gsubseteq H), (j), (B_0,C_0), (b,c) from F908. Orient so the B evaluation pencil is defective. From F908's coalesced factorization and F909 (1),
[
 t-j le dim D_{B,G}le 2b-3,qquad
 t-j le dim D_{C,G}le 2c,qquad b+cle t .
]
Addition shows (2jge3), hence (jge2) without any parity restriction. In particular neither all the maximum-pole heads coalesced, nor all but one maximum-pole label coalesced, can occur at the exact double pole for any width and characteristic. It also excludes arbitrary off-ray populations which can all but one be matched by one quadratic repair.

If (j=2), the inequalities determine the dimensions:
* (t=2s): ((b,c)=(s+1,s-1)) after orienting the defective side as B, so the complete primitive width spans are complementary. The G primitive C factors already span every physical C coefficient in (U^*otimes C_0). The complete primitive B physical span has codimension 3 or 4.
* (t=2s+1): ((b,c)=(s+1,s)), again complementary. The complete primitive B physical span has codimension exactly 3 and the G primitive B factors already span it; the C span from G has codimension at most 1 in (U^*otimes C_0).

These statements use only the dimension inequalities above and imply that BOTH long evaluation pencils cannot be defective at (j=2) (two defects would cost at least six dimensions). For width eight this confines a two-outside-mismatch scenario to the 5-by-3 complementary primitive width split, with defect on the larger side, not the symmetric 4-by-4 split. No restriction is claimed for arbitrary distributions with many unrepaired off-ray labels.
