import BR09SchurEntriesPack
import BR09ResidualKoszulPack


/- SOURCE R09SchurBorder.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
set_option maxHeartbeats 0

theorem five_border_det (p q r s t a b c d e f g h j:K):
    (!![p,0,a,b,c;0,q,d,e,f;0,0,r,g,0;0,0,0,s,0;0,0,h,j,t]:Matrix (Fin 5) (Fin 5) K).det=p*q*r*s*t:=by
  simp [Matrix.det_succ_column_zero,Fin.sum_univ_succ,Matrix.det_fin_zero] <;> ring
/-- The selected four pivots detect every border entry of the indicated
three rows and two columns. No repeated determinant expansion is needed. -/
theorem schur_zero_border (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hz:z≠0) (hL:(c-1)/b-z≠0) (hr:(schurS a b c x y z).rank≤4)
    (i j:Fin 10) (hi:i=4∨i=6∨i=7) (hj:j=4∨j=6):
    schurS a b c x y z i j=0:=by
  by_contra hn
  let S:=schurS a b c x y z
  let L:=(c-1)/b-z
  let row:Fin 5→Fin 10:=![1,0,3,5,i]
  let col:Fin 5→Fin 10:=![0,1,7,8,j]
  have hi0:S i 0=0:=by
    rcases hi with rfl|rfl|rfl <;>simp [S,zero_4_0,zero_6_0,zero_7_0]
  have hi1:S i 1=0:=by
    rcases hi with rfl|rfl|rfl <;>simp [S,zero_4_1,zero_6_1,zero_7_1]
  have hj3:S 3 j=0:=by
    rcases hj with rfl|rfl <;>simp [S,zero_3_4,zero_3_6]
  have hj5:S 5 j=0:=by
    rcases hj with rfl|rfl <;>simp [S,zero_5_4,zero_5_6]
  have hshape:S.submatrix row col=
    !![z,0,S 1 7,S 1 8,S 1 j;0,z/c,S 0 7,S 0 8,S 0 j;0,0,L/c,S 3 8,0;0,0,0,L,0;0,0,S i 7,S i 8,S i j]:=by
    ext r s
    fin_cases r <;>fin_cases s <;>
      simp [row,col,Matrix.submatrix_apply,hi0,hi1,hj3,hj5] <;>
      simp [S,L,entry10 a b c x y z ha hb hc,entry01 a b c x y z ha hb hc,
        entry58 a b c x y z ha hb hc,entry37 a b c x y z ha hb hc,
        zero_0_0,zero_3_0,zero_5_0,zero_1_1,zero_3_1,zero_5_1,zero_5_7]
  have hd:(S.submatrix row col).det≠0:=by
    rw [hshape,five_border_det]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz (div_ne_zero hz hc)) (div_ne_zero hL hc)) hL) hn
  have hRank:=field_leftInverse_minor_rank S row col (S.submatrix row col)⁻¹
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd))
  rw [Fintype.card_fin] at hRank
  have hr' : S.rank≤4 := hr
  exact (by omega : False)

theorem schur_zero_4_4 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hz:z≠0) (hL:(c-1)/b-z≠0) (hr:(schurS a b c x y z).rank≤4):
    schurS a b c x y z 4 4=0:=
  schur_zero_border a b c x y z ha hb hc hz hL hr 4 4 (by decide) (by decide)
theorem schur_zero_4_6 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hz:z≠0) (hL:(c-1)/b-z≠0) (hr:(schurS a b c x y z).rank≤4):
    schurS a b c x y z 4 6=0:=
  schur_zero_border a b c x y z ha hb hc hz hL hr 4 6 (by decide) (by decide)
theorem schur_zero_6_4 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hz:z≠0) (hL:(c-1)/b-z≠0) (hr:(schurS a b c x y z).rank≤4):
    schurS a b c x y z 6 4=0:=
  schur_zero_border a b c x y z ha hb hc hz hL hr 6 4 (by decide) (by decide)
theorem schur_zero_6_6 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hz:z≠0) (hL:(c-1)/b-z≠0) (hr:(schurS a b c x y z).rank≤4):
    schurS a b c x y z 6 6=0:=
  schur_zero_border a b c x y z ha hb hc hz hL hr 6 6 (by decide) (by decide)
theorem schur_zero_7_4 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hz:z≠0) (hL:(c-1)/b-z≠0) (hr:(schurS a b c x y z).rank≤4):
    schurS a b c x y z 7 4=0:=
  schur_zero_border a b c x y z ha hb hc hz hL hr 7 4 (by decide) (by decide)
theorem schur_zero_7_6 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hz:z≠0) (hL:(c-1)/b-z≠0) (hr:(schurS a b c x y z).rank≤4):
    schurS a b c x y z 7 6=0:=
  schur_zero_border a b c x y z ha hb hc hz hL hr 7 6 (by decide) (by decide)
end M3Graph.R09
#print axioms M3Graph.R09.schur_zero_border
