import OddSingleOutsider
import OddPlaneEightExtras
import TwinMatched

/-! Any two sole old-C outsiders and the singleton zero-class share a
literal physical row point. No comparison of the two outsiders' own
stationary group tags is needed. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 800000 in
theorem sole_C_outsiders_common_row666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀)) (F:FourRows666 D)
    (hZ:D.Z.card=1) (hC:∀j,(oddSetsC j\I₀).card≤1)
    (i j z:Fin 21) (hi:i∈oddSetsC 0\I₀) (hj:j∈oddSetsC 1\I₀) (hz:z∈D.Z):
    ∃b:V,b≠0∧R.T.U i∈rowOnlyBank (K∙b)∧R.T.U j∈rowOnlyBank (K∙b)∧
      R.T.U z∈rowOnlyBank (K∙b):=by
  classical
  have hiJ:i∈Finset.univ\I₀:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
  have hjJ:j∈Finset.univ\I₀:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hj).2⟩
  obtain ⟨g,hg⟩:=F.group_of_exterior666 i hiJ (R.oldC_not_Z666 D 0 i (Finset.mem_sdiff.mp hi).1)
  obtain ⟨k,hk⟩:=F.group_of_exterior666 j hjJ (R.oldC_not_Z666 D 1 j (Finset.mem_sdiff.mp hj).1)
  obtain ⟨a,b,hag,hbg,hab,hwa,hwb,hba,hUi⟩:=sole_C_outsider_repeat666 R I₀ hB hplane hn D F hZ 0 (hC 0) i hi g hg
  obtain ⟨a',b',ha'k,hb'k,ha'b',hwa',hwb',hb'a',hUj⟩:=sole_C_outsider_repeat666 R I₀ hB hplane hn D F hZ 1 (hC 1) j hj k hk
  have hspan:=F.normals_span_three666 R.exact (oddBasisNZ _) hplane
  have hprop:F.b b∈K∙F.b a:=common_nonzero_line _ _ _ (F.bNZ a) hba (Submodule.mem_span_singleton_self _)
  have he:=normals_repeat_pair_unique666 F.b F.bNZ hspan a b a' b' hab ha'b' hba hb'a'
  have hUj':R.T.U j∈rowOnlyBank (K∙F.b a):=by
    rcases he with ⟨ha',hb'⟩|⟨ha',hb'⟩
    · simpa [ha'] using hUj
    · intro p
      have hh:=hUj p
      rw [ha'] at hh
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr hprop hh
  exact ⟨F.b a,F.bNZ a,hUi,hUj',
    F.zero_class_row666 R rfl (oddBasisNZ _) hplane hB hZ a b hab hprop z hz⟩

/-- All-field evaluation of a nonzero rowbank literal. -/
theorem alpha_nonzero_rowpoint666 {T:Tape} (b q p:V) (z:Fin 21)
    (hU:T.U z∈rowOnlyBank (K∙b)) (hα:T.alpha (Matrix.vecMulVec q p) z≠0):
    dotProduct b q≠0:=by
  intro he
  obtain ⟨u,hu⟩:=rowBank_outer b (T.U z) hU
  apply hα
  rw [M3Twin.alpha_outer_eval,hu,Matrix.vecMulVec_mulVec,he]
  simp

theorem alpha_zero_point666 {T:Tape} (a q p:V) (i:Fin 21)
    (hU:T.U i∈pointBank a) (he:dotProduct p a=0):
    T.alpha (Matrix.vecMulVec q p) i=0:=by
  obtain ⟨v,hv⟩:=pointBank_outer_exists a (T.U i) hU
  rw [M3Twin.alpha_outer_eval,hv,Matrix.vecMulVec_mulVec,dotProduct_smul,he,smul_zero]

theorem alpha_zero_matching_pointrow666 {T:Tape} (a b q p:V) (i:Fin 21)
    (ha:a≠0) (hb:b≠0) (hUnz:T.U i≠0)
    (hP:T.U i∈pointBank a) (hR:T.U i∈rowOnlyBank (K∙b))
    (hq:dotProduct b q≠0) (hα:T.alpha (Matrix.vecMulVec q p) i=0):
    dotProduct p a=0:=by
  obtain ⟨v,hv⟩:=pointBank_outer_exists a (T.U i) hP
  obtain ⟨u,hu⟩:=rowBank_outer b (T.U i) hR
  obtain ⟨c,hc,hU⟩:=dyad_intersection (T.U i) a b ha hb hUnz ⟨v,hv⟩ ⟨u,hu⟩
  change T.U i=c•Matrix.vecMulVec a b at hU
  rw [M3Twin.alpha_outer_eval,hU,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,smul_smul,dotProduct_smul] at hα
  change (c*dotProduct b q)*dotProduct p a=0 at hα
  exact (mul_eq_zero.mp hα).resolve_left (mul_ne_zero hc hq)

theorem rowpoint_point_product_nonzero666 (U V':M) (b q:V)
    (hU:U≠0) (hV:V'≠0)
    (hR:U∈rowOnlyBank (K∙b)) (hP:V'∈pointBank q)
    (hDot:dotProduct b q≠0):U*V'≠0:=by
  obtain ⟨u,hu⟩:=rowBank_outer b U hR
  obtain ⟨v,hv⟩:=pointBank_outer_exists q V' hP
  have hu0:u≠0:=by intro he;exact hU (by rw [hu,he,Matrix.zero_vecMulVec])
  have hv0:v≠0:=by intro he;exact hV (by rw [hv,he,Matrix.vecMulVec_zero])
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord hu0
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hv0
  intro he
  rw [hu,hv,Matrix.vecMulVec_mul_vecMulVec] at he
  have hh:=congrFun (congrFun he i) j
  simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh
  exact (mul_ne_zero hi (mul_ne_zero hDot hj)) hh

theorem oldA_Vpoint_final666 (R:NormalOdd666 K) (j:Fin 2) (i:Fin 21) (hi:i∈oddSetsA j):
    R.T.V i∈pointBank (basisE (oldAxis j)):=by
  have hh:=rankOne_support3_bank R.exact.rotate (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.A3 j)
  rw [R.Aeq] at hh
  exact hh ▸ activeU_mem R.T.rotate _ i hi

#print axioms sole_C_outsiders_common_row666
#print axioms alpha_nonzero_rowpoint666
#print axioms alpha_zero_point666
#print axioms alpha_zero_matching_pointrow666
#print axioms rowpoint_point_product_nonzero666
end M3Odd222
