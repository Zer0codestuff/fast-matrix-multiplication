import NormalHyperplaneTerminal
/-! Full singleton-normal rank bound. Missing tests are represented by
one literal normal; no assumption on that matrix's rank. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_hyperplane18_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:Matrix (Fin 3) (Fin 3) K) (hN:N≠0)
    (h:T.RestrictedExact (normalTests (K∙N))) (hc:Fintype.card I≤18)
    (hU:∀ i,T.U i≠0) : False := by
  classical
  obtain ⟨eta,u₀,c,hc0,heta,hR,h1,hnz,hgen⟩:=normal_singleton_generic_geometry N hN h hU
  let R:=T.rescaleU c
  have heta0:eta≠0:=fun he=>heta (he.symm ▸ (normalRankOneColumns (K∙N)).zero_mem)
  have hNdim:Module.finrank K (normalTests (K∙N))=8:=by
    have hh:=normalTests_finrank (K∙N)
    simp only [finrank_span_singleton hN,Fintype.card_fin] at hh
    omega
  have hM:Module.finrank K (R.maskSpace eta)=3:=by
    simpa using hR.normal_finrank_maskSpace (by simp) (by simp) (by omega) eta heta0
  have hC:Module.finrank K R.testCode=9:=by
    simpa using hR.normal_finrank_testCode (by simp) (by simp) (by omega)
  have hB:Module.finrank K (R.normalZeroBetaCode (K∙N) eta)=5:=by
    have hh:=hR.normal_finrank_zeroBetaCode eta heta
    simp only [finrank_span_singleton hN,Fintype.card_fin] at hh
    change Module.finrank K (R.normalZeroBetaCode (K∙N) eta)+1+3=9 at hh
    omega
  have hOne:1∈R.maskSpace eta:=⟨u₀,funext h1⟩
  let d:=Module.finrank K (R.conductorD eta)
  let e:=Module.finrank K (R.conductorE eta)
  let t:=Module.finrank K (R.normalConductorZ (K∙N) eta)
  have hCount:6≤d+t:=by
    have hh:=hR.normal_two_conductor_count eta hM hOne
    rw [hB,hC] at hh
    change 3*9+3*5≤d+t+2*Fintype.card I at hh
    omega
  have hde:d≤e:=Submodule.finrank_mono (R.conductorD_le_E_of_one eta hOne)
  have ht:t≤3:=by
    by_cases hT:R.normalConductorZ (K∙N) eta=⊥
    · change Module.finrank K (R.normalConductorZ (K∙N) eta)≤3
      rw [hT,finrank_bot]; decide
    · have hh:=hR.normal_hopf_budget eta hM hOne hnz hT
      rw [hB] at hh
      change t+2≤5 at hh
      omega
  have hE:Module.finrank K (R.physicalE eta)=e:=
    hR.normal_finrank_physicalE (by omega) eta
  obtain ⟨D,theta,theta',hli,hη,hθ,hθ',hNs,hDb⟩:=normal_singleton_choose_complement N hN eta heta
  let r:=Matrix.vecMul (D.s ()) N
  let Bank:=rowOnlyBank (P:=Fin 3) (K∙r)
  let k:=Module.finrank K (R.physicalE eta⊓Bank : Submodule K (Matrix (Fin 3) (Fin 3) K))
  have hr:r≠0:=hNs
  have hBank:Module.finrank K Bank=3:=by
    rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]
  have hk:k≤3 := by
    have hh:=Submodule.finrank_mono (inf_le_right : R.physicalE eta⊓Bank≤Bank)
    rw [hBank] at hh
    exact hh
  have hresp:9+2*e≤Fintype.card I+k:=by
    have hh:=hR.normal_physical_bound_singleton (by omega) D eta theta theta' heta hli hη hθ hθ'
    rw [hDb] at hh
    exact hh
  have he:e≤6:=by omega
  have hn_eq : d=e→d≤3 := by
    intro heq
    have hinv:=R.normal_conductor_invariant_of_equal eta hOne heq
    exact normal_invariant_conductor_finrank_le_three N hN hR hc eta u₀ heta h1 hgen hinv
  have ht2:t≤2:=by
    by_contra! hT
    have ht3:3≤t:=by omega
    have hh:=normal_large_t_impossible hR (by omega) eta heta hM hOne hnz ht3
    rw [hE] at hh
    omega
  have ht0:0<t:=by
    by_contra! hT
    have heq:d=e:=by omega
    have hh:=hn_eq heq
    omega
  have he5:5≤e:=by
    by_contra! he'
    have hh:=hn_eq (by omega)
    omega
  let Z:=R.normalConductorZ (K∙N) eta
  have hZ:0<Module.finrank K Z:=ht0
  letI : Nontrivial Z:=Module.nontrivial_of_finrank_pos hZ
  have hH:=hR.normal_physicalE_finrank_sym (by simp) (by simp) (by omega) eta heta
  rw [hE] at hH
  obtain ⟨L,f,hf,hfact⟩:=MMRank.exists_abstract_factor_of_five_jointSymmetrizers
    (hR.normalBfamily eta) (by simp [Module.finrank_fintype_fun_eq_card]) (by simp [Module.finrank_fintype_fun_eq_card])
    (dotLin eta).ker (by rw [normal_perp_dim_two eta heta0]; decide)
    (hR.normalBfamily_perp eta) (by omega)
    (fun z u=>hR.normalBfamily_nz eta hOne hnz z u)
  have hker:=normal_factor_left_kernel hR eta L f hfact
  have ht1:t≤1:=normal_factor_t_le_one N eta (D.s ()) heta0 hη hNs f hf hker
  have he6:e=6:=by
    by_contra! hh
    have hn:=hn_eq (by omega)
    omega
  have hk3:k=3:=by omega
  have hEq: R.physicalE eta⊓Bank=Bank:=by
    apply Submodule.eq_of_le_of_finrank_le inf_le_right
    rw [hBank]
    exact hk3.ge
  have hBankE:Bank≤R.physicalE eta:=by rw [← hEq]; exact inf_le_left
  obtain ⟨z,hz⟩:=exists_ne (0:Z)
  have hfz:(f z).val≠0:=by
    intro he
    apply hz
    apply hf
    rw [map_zero]
    apply Subtype.ext
    exact he
  apply normal_full_rowbank_not_joint hR eta r hr L f hfact z hfz
  intro a
  apply hR.normal_physicalE_joint_le (by simp) (by simp) (by omega) eta heta
  refine ⟨Matrix.vecMulVec a r,hBankE ?_,rfl⟩
  intro p
  change a p • r∈K∙r
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

#print axioms normal_hyperplane18_impossible
end M3Foundation
