import NormalTripleConductor
import NormalDoublePhysical
import NormalTripleComplement
/-! Exact conductor dimensions on the nonrectangular six-dimensional
physical test space. The second conductor vanishes by five symmetry. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_triple_conductor_dimensions
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (hI:Fintype.card I≤15)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (hleft:∀ s:Fin 3→K,(∀ C∈N,Matrix.vecMul s C=0)→dotProduct s eta=0→s=0)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0) :
    Fintype.card I=15∧
    Module.finrank K (T.normalConductorZ N eta)=0∧
    6≤Module.finrank K (T.conductorD eta)∧
    Module.finrank K (T.conductorD eta)≤Module.finrank K (T.conductorE eta)∧
    Module.finrank K (T.conductorE eta)≤7 := by
  classical
  have hα:=normal_triple_alpha_injective h hN hrectCol
  have hγ:=normal_triple_gamma_injective h hN hrectRow
  have hM:=T.normal_mask_dim_of_injective hα eta heta0
  have hC:=T.normal_test_dim_of_injective hγ
  have hB:Module.finrank K (T.normalZeroBetaCode N eta)=3:=by
    have hh:=h.normal_zeroBeta_dim_disjoint eta heta0 heta
    rw [hN] at hh
    omega
  let d:=Module.finrank K (T.conductorD eta)
  let e:=Module.finrank K (T.conductorE eta)
  let t:=Module.finrank K (T.normalConductorZ N eta)
  have hc:=h.normal_two_conductor_count eta hM h1
  rw [hB,hC] at hc
  change 3*9+3*3≤d+t+2*Fintype.card I at hc
  have hde:d≤e:=Submodule.finrank_mono (T.conductorD_le_E_of_one eta h1)
  have ht:t≤1:=by
    by_cases hz:T.normalConductorZ N eta=⊥
    · change Module.finrank K (T.normalConductorZ N eta)≤1
      rw [hz,finrank_bot]; decide
    · have hh:=h.normal_hopf_budget eta hM h1 hnz hz
      rw [hB] at hh
      change t+2≤3 at hh
      omega
  have ht0:t=0:=by
    by_contra ht0
    have hZ:0<Module.finrank K (T.normalConductorZ N eta):=by change 0<t; omega
    letI : Nontrivial (T.normalConductorZ N eta):=Module.nontrivial_of_finrank_pos hZ
    have hE5:5≤e:=by omega
    have hH:=h.normal_physicalE_finrank_sym_disjoint hγ eta heta0 heta
    rw [T.normal_finrank_physicalE_of_injective hγ eta] at hH
    change e≤_ at hH
    obtain ⟨L,f,hf,hfact⟩:=MMRank.exists_abstract_factor_of_five_jointSymmetrizers
      (h.normalBfamily eta) (by simp [Module.finrank_fintype_fun_eq_card]) (by simp [Module.finrank_fintype_fun_eq_card])
      (dotLin eta).ker (by rw [normal_perp_dim_two eta heta0]; decide)
      (h.normalBfamily_perp eta) (by omega)
      (fun z u=>h.normalBfamily_nz eta h1 hnz z u)
    have hker:=normal_factor_left_kernel_general h eta L f hfact
    obtain ⟨z,hz⟩:=exists_ne (0:T.normalConductorZ N eta)
    apply hz
    apply hf
    rw [map_zero]
    apply Subtype.ext
    apply hleft (f z).val (hker z)
    have hh:dotProduct eta (f z).val=0:=LinearMap.mem_ker.mp (f z).property
    rwa [dotProduct_comm] at hh
  obtain ⟨D,r,theta,_,hη,hη',hdual⟩:=normal_triple_choose_complement N hN eta heta0 heta
  have hresp:=h.normal_triple_physical_bound hγ D eta r theta heta0 heta hη' hη hdual
  change 2*e≤Fintype.card I at hresp
  change Fintype.card I=15∧t=0∧6≤d∧d≤e∧e≤7
  omega

#print axioms normal_triple_conductor_dimensions
end M3Foundation
