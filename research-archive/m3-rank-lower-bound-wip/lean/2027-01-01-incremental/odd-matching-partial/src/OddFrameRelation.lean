import OddFrameNormals

/-! Projective frame linear relation: any three of the four physical
row normals are independent, and every nonzero linear relation on all
four has no zero coefficient. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace FourRows666

theorem triple_rows_independent666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (R:NormalOdd666 K) (hT:T=R.T)
    (hr:r≠0) (hplane:∀i∈I₀,wRow T r i=0)
    (hB:∀j,oddSetsB j⊆I₀) (hZ:D.Z.card=1) (g:Fin 4):
    LinearIndependent K (fun j:{j:Fin 4 // j≠g}=>F.w j.val):=by
  classical
  let E:=Submodule.span K (Set.range fun j:{j:Fin 4 // j≠g}=>F.w j.val)
  have hdim:Module.finrank K E=3:=by
    have hcap:=Submodule.finrank_le E
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hcap
    by_contra hd
    have hsmall:Module.finrank K E≤2:=by omega
    have hrank:=laneAnnihilator_finrank E
    rw [Fintype.card_fin] at hrank
    have hAnn:laneAnnihilator E≠⊥:=by
      intro he
      rw [he,finrank_bot] at hrank
      omega
    obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hAnn
    apply F.no_three_common_ann666 R hT hr hplane hB hZ g a ha0
    intro j hj
    rw [dotProduct_comm]
    exact (Submodule.mem_dualAnnihilator _).mp ha _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card {j:Fin 4 // j≠g}≤Module.finrank K E
  rw [hdim]
  fin_cases g <;> decide

theorem four_row_relation666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (R:NormalOdd666 K) (hT:T=R.T)
    (hr:r≠0) (hplane:∀i∈I₀,wRow T r i=0)
    (hB:∀j,oddSetsB j⊆I₀) (hZ:D.Z.card=1):
    ∃c:Fin 4→K,(∀j,c j≠0)∧∑j:Fin 4,c j•F.w j=0:=by
  classical
  have hnot:¬LinearIndependent K F.w:=by
    intro hli
    have hdim:=finrank_span_eq_card hli
    have hcap:=Submodule.finrank_le (Submodule.span K (Set.range F.w))
    rw [hdim,Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hcap
    omega
  rw [Fintype.linearIndependent_iff] at hnot
  push_neg at hnot
  obtain ⟨c,hc,j,hj⟩:=hnot
  refine ⟨c,?_,hc⟩
  intro k hk
  have hli:=F.triple_rows_independent666 R hT hr hplane hB hZ k
  have he:=Finset.sum_erase_add (Finset.univ:Finset (Fin 4)) (fun l=>c l•F.w l) (Finset.mem_univ k)
  rw [hc,hk,zero_smul,add_zero] at he
  have hsub:∑l:{l:Fin 4 // l≠k},c l.val•F.w l.val=0:=by
    have hh:=Finset.sum_subtype ((Finset.univ:Finset (Fin 4)).erase k) (p:=fun l=>l≠k) (F:=inferInstance) (fun l=>by simp) (fun l=>c l•F.w l)
    exact hh.symm.trans he
  have hzero:=Fintype.linearIndependent_iff.mp hli (fun l=>c l.val) hsub
  by_cases hkj:j=k
  · exact hj (hkj.symm ▸ hk)
  · exact hj (hzero ⟨j,hkj⟩)

end FourRows666

#print axioms FourRows666.triple_rows_independent666
#print axioms FourRows666.four_row_relation666
end M3Odd222
