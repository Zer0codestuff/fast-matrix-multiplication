import OddFrameFourRows
import DoublePlaneGlobal

/-! Four independent literal selector sections force their reciprocal
normal rows to span the three-dimensional vector space. The proof
uses the injective exterior native evaluation, not dimension heuristics. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace FourRows666

theorem tags_injective {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     : Function.Injective (fun j=>(F.enum j).val) := fun i j he=>F.enum.injective (Subtype.ext he)

theorem section_members_independent666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (h:T.BrentExact) (hr:r≠0)
    (hplane:∀i∈I₀,wRow T r i=0)
    (A:Fin 4→M) (hA:∀j,A j∈alphaSection T (Finset.univ\I₀) D.τ (F.enum j).val)
    (hnz:∀j,A j≠0):LinearIndependent K A:=by
  classical
  let J:=Finset.univ\I₀
  let f:=exteriorAlpha T J
  have hz:∀i∉J,wRow T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  have hf:=exteriorAlpha_injective h r hr J hz
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hzero:f (c j•A j)=0:=by
    funext i
    by_cases hi:D.τ i=(F.enum j).val
    · have he:=congrFun (congrArg f hc) i
      rw [map_sum,map_zero] at he
      simp_rw [map_smul] at he
      change (∑k:Fin 4,c k•f (A k) i)=0 at he
      rw [Finset.sum_eq_single j (by
        intro k hk hkj
        have hn:D.τ i≠(F.enum k).val:=fun he=>hkj (F.tags_injective (he.symm.trans hi))
        have hval:f (A k) i=0:=hA k i hn
        rw [hval,smul_zero]) (by simp)] at he
      simpa only [map_smul,Pi.smul_apply,Pi.zero_apply] using he
    · have he:f (A j) i=0:=hA j i hi
      rw [map_smul]
      change c j•f (A j) i=0
      rw [he,smul_zero]
  have he:c j•A j=0:=hf (by rw [hzero,map_zero])
  exact (smul_eq_zero.mp he).resolve_right (hnz j)

set_option maxHeartbeats 600000 in
theorem normal_no_common_kernel666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (h:T.BrentExact) (hr:r≠0)
    (hplane:∀i∈I₀,wRow T r i=0) (q:V) (hq:q≠0)
    (hann:∀j,dotProduct (F.b j) q=0):False:=by
  classical
  let A:Fin 4→M:=fun j=>Matrix.vecMulVec q (F.w j)
  have hA(j:Fin 4):A j∈alphaSection T (Finset.univ\I₀) D.τ (F.enum j).val:=by
    rw [F.selSection j]
    exact ⟨q,LinearMap.mem_ker.mpr (hann j),rfl⟩
  have hNZ(j:Fin 4):A j≠0:=by
    intro hz
    have he:outerRightLin (P:=Fin 3) (F.w j) q=outerRightLin (P:=Fin 3) (F.w j) 0:=by
      rw [map_zero]
      exact hz
    exact hq (outerRightLin_injective _ (F.wNZ j) he)
  have hLI:=F.section_members_independent666 h hr hplane A hA hNZ
  have hwLI:LinearIndependent K F.w:=by
    apply LinearIndependent.of_comp (outerLeftLin q)
    exact hLI
  have hdim:=finrank_span_eq_card hwLI
  have hcap:=Submodule.finrank_le (Submodule.span K (Set.range F.w))
  rw [hdim,Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hcap
  omega

theorem normals_span_three666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (h:T.BrentExact) (hr:r≠0)
    (hplane:∀i∈I₀,wRow T r i=0):Module.finrank K (Submodule.span K (Set.range F.b))=3:=by
  classical
  let B:=Submodule.span K (Set.range F.b)
  change Module.finrank K B=3
  have hcap:=Submodule.finrank_le B
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hcap
  by_contra he
  have hsmall:Module.finrank K B≤2:=by omega
  have hAnn:=laneAnnihilator_finrank B
  rw [Fintype.card_fin] at hAnn
  have hn:laneAnnihilator B≠⊥:=by
    intro hz
    rw [hz,finrank_bot] at hAnn
    omega
  obtain ⟨q,hq,hq0⟩:=(Submodule.ne_bot_iff _).mp hn
  apply F.normal_no_common_kernel666 h hr hplane q hq0
  intro j
  rw [dotProduct_comm]
  exact (Submodule.mem_dualAnnihilator _).mp hq _ (Submodule.subset_span ⟨j,rfl⟩)

end FourRows666

#print axioms FourRows666.section_members_independent666
#print axioms FourRows666.normal_no_common_kernel666
#print axioms FourRows666.normals_span_three666
end M3Odd222
