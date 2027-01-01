import CommonStarOverlapNine

/-! Seven active forward labels leave a literal V annihilator
of dimension at least four. Three exact old evaluations can be
killed while retaining a nonzero test. The two old B stations
are themselves in the annihilator; no arbitrary span-four
capacity or generic tester assumption enters. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def starThreeOldEval:Mat3 K→ₗ[K](Fin 3→K) where
  toFun B:=![D.betaKnown B 7,D.betaKnown B 8,D.betaKnown B 10]
  map_add' A B:=by
    funext j
    fin_cases j <;>exact congrFun ((D.C.extend D.R).betaLin.map_add A B) _
  map_smul' t A:=by
    funext j
    fin_cases j <;>exact congrFun ((D.C.extend D.R).betaLin.map_smul t A) _

theorem starAnn_dim_ge4 (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=3):4≤Module.finrank K D.StarAnn:=by
  classical
  have hc:=D.fwdActive_card
  have hr:=D.VactiveSpan_rank h2
  have he:=normalTests_finrank D.VactiveSpan
  rw [Fintype.card_fin] at he
  change Module.finrank K D.StarAnn+Module.finrank K D.VactiveSpan=9 at he
  omega

theorem starAnn_nonzero_old_zero (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=3):
    ∃ B:Mat3 K,B∈D.StarAnn∧B≠0∧D.betaKnown B 7=0∧D.betaKnown B 8=0∧D.betaKnown B 10=0:=by
  classical
  let L:=D.starThreeOldEval.comp D.StarAnn.subtype
  have hdim:=LinearMap.finrank_range_add_finrank_ker L
  change Module.finrank K L.range+Module.finrank K L.ker=Module.finrank K D.StarAnn at hdim
  have hr:=Submodule.finrank_le L.range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  have hge:=D.starAnn_dim_ge4 h2 hz
  have hker:0<Module.finrank K L.ker:=by omega
  have hne:L.ker≠⊥:=by intro he;rw [he,finrank_bot] at hker;omega
  obtain ⟨B,hB,hB0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hzero:L B=0:=LinearMap.mem_ker.mp hB
  refine ⟨B.val,B.property,fun he=>hB0 (Subtype.ext he),?_,?_,?_⟩
  · exact congrFun hzero (0:Fin 3)
  · exact congrFun hzero (1:Fin 3)
  · exact congrFun hzero (2:Fin 3)

theorem normalB_mem_starAnn (j:Fin 2):normalB j∈D.StarAnn:=by
  classical
  have h0:D.R.betaLin (normalB j)=0:=beta_residual_zero (D.C.extend D.R) D.R (fun B i=>rfl) _ _ (D.B_support j)
  apply (mem_normalTests _ _).mpr
  intro V hV
  change V∈D.VactiveSpan at hV
  have hle:D.VactiveSpan≤(traceLinearMap (normalB j)).ker:=by
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun h0 i.val)
  exact LinearMap.mem_ker.mp (hle hV)

theorem starAnn_normal_of_old_zero (B:Mat3 K) (h7:D.betaKnown B 7=0) (h8:D.betaKnown B 8=0):
    B∈D.normalV.normalSpace:=by
  classical
  exact ⟨LinearMap.mem_ker.mpr h7,LinearMap.mem_ker.mpr h8⟩

end ExactTriangleChart
#print axioms ExactTriangleChart.starAnn_dim_ge4
#print axioms ExactTriangleChart.starAnn_nonzero_old_zero
#print axioms ExactTriangleChart.normalB_mem_starAnn
end M3TwoTriangle
