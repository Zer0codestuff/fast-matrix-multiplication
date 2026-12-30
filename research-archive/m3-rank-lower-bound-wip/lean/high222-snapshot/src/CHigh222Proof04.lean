import CHigh222Proof03
import TwinMatched

/-! Canonical source body: HighSplitSecond -/

/-! Literal V-bank saturation: the projected five-dimensional space
is the actual independent five-term bank, containing the native
rowpointbank. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Twin
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]
variable {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} {a r:Fin 3→K} {I₀:Finset I}

theorem alpha_old_zero (hT:T.BrentExact) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (q w:Fin 3→K) (hw:dotProduct w a=0) (i:I) (hi:i∈activeSlice T (Matrix.vecMulVec a r)):
    T.alpha (Matrix.vecMulVec q w) i=0:=by
  have hU:T.U i∈pointBank a:=by
    rw [←rankOne_support3_bank hT a r ha hr (by simp) h3]
    exact activeU_mem T _ i hi
  rw [alpha_outer_eval]
  apply columnBank_annihilates_mulVec
  intro j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU j)
  rw [←hc]
  exact Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr hw)

theorem group_V_rowbank (hT:T.BrentExact) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hI₀:∀i∈I₀,wRow T r i=0) (C:TwinPlaneSplit T a r I₀) (g h:Fin 2) (hne:g≠h):
    rowOnlyBank (P:=Fin 3) (K∙r)≤activeV T (C.group g):=by
  classical
  obtain ⟨u,hu,hv⟩:=group_probe C g h hne
  intro M hM
  obtain ⟨q,rfl⟩:=rowBank_outer r M hM
  let A:=Matrix.vecMulVec q (C.normal g)
  let D:=Matrix.vecMulVec u r
  have hnative:A*D=Matrix.vecMulVec q r:=by simp [A,D,Matrix.vecMulVec_mul_vecMulVec,hu]
  rw [←hnative,←hT.mul_cycleAC A D]
  apply Submodule.sum_mem
  intro i hi
  by_cases hg:i∈C.group g
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hg⟩,rfl⟩)
  · have hz:T.alpha A i=0∨T.gamma D i=0:=by
      by_cases hI:i∈I₀
      · exact Or.inr (by simp [D,gamma_outer_wRow,hI₀ i hI])
      · by_cases hL:i∈activeSlice T (Matrix.vecMulVec a r)
        · exact Or.inl (alpha_old_zero hT ha hr h3 q (C.normal g) (C.normalStationZero g) i hL)
        · exact Or.inr (gamma_probe_zero C h u hv i (group_other_mem C g h hne i hI hL hg))
    rcases hz with hz|hz <;>simp [hz]

theorem group_V_independent (hT:T.BrentExact) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hI₀:∀i∈I₀,wRow T r i=0) (C:TwinPlaneSplit T a r I₀) (g h:Fin 2) (hne:g≠h):
    Module.finrank K (activeV T (C.group g))=5 ∧
      LinearIndependent K (fun i:{i // i∈C.group g}=>T.V i):=by
  have hle:=group_V_rowbank hT ha hr h3 hI₀ C g h hne
  have hdim:=C.projectedFive g
  rw [sup_eq_right.mpr hle] at hdim
  refine ⟨hdim,?_⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Fintype.card_coe,C.groupCard g]
  exact hdim.symm

#print axioms alpha_old_zero
#print axioms group_V_rowbank
#print axioms group_V_independent
end M3High222
