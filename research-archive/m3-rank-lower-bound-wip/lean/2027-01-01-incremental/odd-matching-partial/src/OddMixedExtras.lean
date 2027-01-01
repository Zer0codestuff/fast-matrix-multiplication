import OddBothCsolo

/-! The mixed AC/C-solo extra pattern: the one exterior A-solo is
the zero-class. Its old-A coefficient is nonzero, while the other
C-solo's identical row point is reciprocal-orthogonal to that old-A
column. This gives a direct literal product contradiction. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 900000 in
theorem mixed_extras_impossible666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀)) (F:FourRows666 D)
    (hZ:D.Z.card=1) (hC:∀j,(oddSetsC j\I₀).card≤1)
    (a:Fin 2) (he:I₀=oddBunion∪{if a=0 then 1 else 3,if a=0 then 10 else 11}):False:=by
  classical
  let z:Fin 21:=if a=0 then 6 else 7
  let i:Fin 21:=if a=0 then 3 else 10
  let j:Fin 21:=if a=0 then 11 else 1
  let v:Fin 21:=if a=0 then 1 else 3
  let u:Fin 21:=if a=0 then 11 else 10
  let c:Fin 2:=if a=0 then 1 else 0
  have hzV:=singleton_exterior_Z666 R.exact (basisE (oldAxis a)) (basisE (oppositeAxis a)) (basisE 2)
    (oddBasisNZ _) (oddBasisNZ _) (oddSetsA a) I₀ (R.Aeq a) (oddSetsA_card a) hplane hn z
    (by rw [he];fin_cases a <;> decide)
  have hzJ:z∈Finset.univ\I₀:=by rw [he];fin_cases a <;> decide
  have hz:z∈D.Z:=(D.Zexact z).mpr ⟨hzJ,hzV⟩
  have hi:i∈oddSetsC 0\I₀:=by rw [he];fin_cases a <;> decide
  have hj:j∈oddSetsC 1\I₀:=by rw [he];fin_cases a <;> decide
  obtain ⟨b,hb,hUi,hUj,hUz⟩:=sole_C_outsiders_common_row666 R I₀ hB hplane hn D F hZ hC i j z hi hj hz
  have hUu:R.T.U u∈rowOnlyBank (K∙b):=by
    fin_cases a
    · exact hUj
    · exact hUi
  have hα:R.T.alpha (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))) z≠0:=by
    have hh:z∈activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))):=by
      rw [R.Aeq];fin_cases a <;> decide
    simpa [activeSlice,MatrixTape.alpha] using hh
  have hDot:=alpha_nonzero_rowpoint666 b (basisE (oldAxis a)) (basisE (oppositeAxis a)) z hUz hα
  have hVv:R.T.V v∈pointBank (basisE (oldAxis a)):=oldA_Vpoint_final666 R a v (by fin_cases a <;> decide)
  have hmin:=exact_minimal21 R.exact (by simp)
  have hprod:=rowpoint_point_product_nonzero666 (R.T.U u) (R.T.V v) b (basisE (oldAxis a))
    (minimal_U_nonzero hmin u) (minimal_U_nonzero (minimal_rotate hmin) v) hUu hVv hDot
  have hzero:=atom_held_cross_zero R.exact (basisE (oldAxis c)) (basisE (oppositeAxis c))
    (oddBasisNZ _) (oddBasisNZ _) (R.C3 c) v u
    (by change v∈activeSlice R.T (Matrix.vecMulVec (basisE (oldAxis c)) (basisE (oppositeAxis c))); rw [R.Ceq];fin_cases a <;> decide)
    (by change u∈activeSlice R.T (Matrix.vecMulVec (basisE (oldAxis c)) (basisE (oppositeAxis c))); rw [R.Ceq];fin_cases a <;> decide)
    (by fin_cases a <;> decide)
  exact hprod hzero

set_option maxHeartbeats 800000 in
theorem odd_old_axis_W_plane8_impossible666 (R:NormalOdd666 K)
    (I₀:Finset (Fin 21)) (h8:I₀.card=8)
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0):False:=by
  classical
  have hn:=saturated_plane_nonzero_exterior666 R.exact (basisE 2) (oddBasisNZ _) I₀ h8 hplane
  obtain ⟨D⟩:=stationary_eight_data666 R.exact (basisE 2) (oddBasisNZ _) I₀ h8 hplane hn
  obtain ⟨hZ,hTag,hGrp⟩:=old_axis_plane8_frame_forced666 R (basisE 2) (oddBasisNZ _) I₀ h8 hB hplane D
  obtain ⟨F⟩:=four_rows666 D R.exact (oddBasisNZ _) hplane hTag hGrp
  have hC:=oldC_outside_le_one666 R I₀ hB hplane hn D F hZ
  rcases odd_plane8_extra_cases666 I₀ h8 hB hC with hAC|hCsolo|hMix|hMix'
  · exact both_AC_extras_impossible666 R I₀ hplane hn D hZ hAC
  · exact both_Csolo_extras_impossible666 R I₀ hB hplane hn D F hZ hC hCsolo
  · exact mixed_extras_impossible666 R I₀ hB hplane hn D F hZ hC 0 hMix
  · exact mixed_extras_impossible666 R I₀ hB hplane hn D F hZ hC 1 hMix'

#print axioms mixed_extras_impossible666
#print axioms odd_old_axis_W_plane8_impossible666
end M3Odd222
