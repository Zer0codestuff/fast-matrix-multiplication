import NormalDoublePhysical
import LiteralLineCapacity
/-! Unconditional native codimension-two test rank ≥17, proved by
adapted physical responses and the known joint-symmetrizer lemma. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_codim_two16_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=2)
    (h:T.RestrictedExact (normalTests N)) (hc:Fintype.card I≤16)
    (hU:∀ i,T.U i≠0) : False := by
  classical
  have hn : normalRankOneColumns N≠⊤:=by
    intro he
    have hh:=normalRankOneColumns_finrank N
    have h3:Module.finrank K (normalRankOneColumns N)=3:=by rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    rw [h3,hN] at hh
    omega
  obtain ⟨eta,u₀,c,heta,_,hc0,hR,h1,hnz⟩:=h.exists_normalized_mask hU (fun _:Unit=>normalRankOneColumns N) (fun _=>hn)
  let R:=T.rescaleU c
  have heta':=heta ()
  have heta0:eta≠0:=fun he=>heta' (he.symm ▸ (normalRankOneColumns N).zero_mem)
  have hNdim:Module.finrank K (normalTests N)=7:=by
    have hh:=normalTests_finrank N
    simp only [hN,Fintype.card_fin] at hh
    omega
  have hM:Module.finrank K (R.maskSpace eta)=3:=by
    simpa using hR.normal_finrank_maskSpace (by simp) (by simp) (by omega) eta heta0
  have hC:Module.finrank K R.testCode=9:=by
    simpa using hR.normal_finrank_testCode (by simp) (by simp) (by omega)
  have hB:Module.finrank K (R.normalZeroBetaCode N eta)=4:=by
    have hh:=hR.normal_finrank_zeroBetaCode eta heta'
    simp only [hN,Fintype.card_fin] at hh
    change Module.finrank K (R.normalZeroBetaCode N eta)+2+3=9 at hh
    omega
  have hOne:1∈R.maskSpace eta:=⟨u₀,funext h1⟩
  let d:=Module.finrank K (R.conductorD eta)
  let e:=Module.finrank K (R.conductorE eta)
  let t:=Module.finrank K (R.normalConductorZ N eta)
  have hCount:7≤d+t:=by
    have hh:=hR.normal_two_conductor_count eta hM hOne
    rw [hB,hC] at hh
    change 3*9+3*4≤d+t+2*Fintype.card I at hh
    omega
  have hde:d≤e:=Submodule.finrank_mono (R.conductorD_le_E_of_one eta hOne)
  have ht:t≤2:=by
    by_cases hz:R.normalConductorZ N eta=⊥
    · change Module.finrank K (R.normalConductorZ N eta)≤2
      rw [hz,finrank_bot]; decide
    · have hh:=hR.normal_hopf_budget eta hM hOne hnz hz
      rw [hB] at hh
      change t+2≤4 at hh
      omega
  obtain ⟨D,theta,hli,hη,hdual⟩:=normal_double_choose_complement N hN eta heta'
  have hresp:=hR.normal_double_physical_bounds (by omega) D eta theta heta' hη hdual
  have he:e≤6:=by
    have hh:=hresp.1
    change 9+2*e≤Fintype.card I+6 at hh
    omega
  have ht0:0<t:=by omega
  have he5:5≤e:=by omega
  let Z:=R.normalConductorZ N eta
  have hZ:0<Module.finrank K Z:=ht0
  letI : Nontrivial Z:=Module.nontrivial_of_finrank_pos hZ
  have hH:=hR.normal_physicalE_finrank_sym (by simp) (by simp) (by omega) eta heta'
  rw [hR.normal_finrank_physicalE (by omega) eta] at hH
  change e≤_ at hH
  obtain ⟨L,f,hf,hfact⟩:=MMRank.exists_abstract_factor_of_five_jointSymmetrizers
    (hR.normalBfamily eta) (by simp [Module.finrank_fintype_fun_eq_card]) (by simp [Module.finrank_fintype_fun_eq_card])
    (dotLin eta).ker (by rw [normal_perp_dim_two eta heta0]; decide)
    (hR.normalBfamily_perp eta) (by omega)
    (fun z u=>hR.normalBfamily_nz eta hOne hnz z u)
  have hker:=normal_factor_left_kernel_general hR eta L f hfact
  let r:=Matrix.vecMul (D.s 0) (D.basis 0).val
  have hr:r≠0:=by
    intro he
    have hh:=D.dual 0 0
    rw [if_pos rfl] at hh
    change traceLinearMap (Matrix.vecMulVec (D.a 0) (D.s 0)) (D.basis 0).val=1 at hh
    rw [traceNormal_outer_eval,Matrix.dotProduct_mulVec] at hh
    change dotProduct r (D.a 0)=1 at hh
    rw [he,zero_dotProduct] at hh
    exact zero_ne_one hh
  have ht1:t≤1:=normal_factor_action_le_one (D.basis 0).val eta (D.s 0) heta0 (hη 0) hr f hf
    (fun z=>hker z _ (D.basis 0).property)
  have he6:e=6:=by omega
  obtain ⟨z,hz⟩:=exists_ne (0:Z)
  have hfz:(f z).val≠0:=by
    intro he
    apply hz
    apply hf
    rw [map_zero]
    apply Subtype.ext
    exact he
  have hline:=normal_factor_joint_rowline hR (by omega) eta r heta' hr L f hfact z hfz
  have hh:=hresp.2 _ hline
  change 9+2*e≤Fintype.card I+4 at hh
  omega

#print axioms normal_codim_two16_impossible
end M3Foundation
