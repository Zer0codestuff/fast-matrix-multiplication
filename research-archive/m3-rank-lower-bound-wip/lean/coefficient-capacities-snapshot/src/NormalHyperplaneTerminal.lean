import NormalSymmetry
import NormalPhysicalBudgetWrapper
import NormalChooseComplement
import NormalGenericGeometry
/-! Final codimension-one normal proof with all ranks, using the
normalized restricted masks and universal exact three-point capacity. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_perp_dim_two (eta:Fin 3→K) (heta:eta≠0) :
    Module.finrank K (dotLin eta).ker=2 := by
  have he:=nonzeroForm_ker_finrank (dotLin eta) (fun hz=>heta (dotLin_injective (by simpa using hz)))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  omega

theorem MatrixTape.RestrictedExact.normal_hopf_product_budget
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h : T.RestrictedExact (normalTests N)) (eta:Fin 3→K)
    (hM : Module.finrank K (T.maskSpace eta)=3) (h1 : 1∈T.maskSpace eta)
    (hnz : ∀ u:Fin 3→K,u≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hZ : T.normalConductorZ N eta≠⊥) :
    Module.finrank K (T.normalConductorZ N eta)+2≤
      Module.finrank K (productSpan (T.maskSpace eta) (T.normalConductorZ N eta)) := by
  let M := T.maskSpace eta
  let Z := T.normalConductorZ N eta
  have hM0 : M≠⊥ := by
    intro he
    change Module.finrank K M=3 at hM
    rw [he,finrank_bot] at hM
    omega
  have hzero : ∀ a∈M,∀ b∈Z,a≠0→b≠0→a*b≠0 := by
    intro a ha b hb ha0 hb0 he
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨B,hB,rfl⟩ := Submodule.mem_map.mp (conductor_le_of_one h1 hb)
    have hu : u≠0 := by intro he; exact ha0 (he ▸ (T.maskLin eta).map_zero)
    have hz := hnz u hu B hB.1 (fun i=>congrFun he i)
    apply hb0
    rw [hz,map_zero]
  have hhopf := productSpan_finrank_hopf M Z hM0 hZ hzero
  change Module.finrank K M=3 at hM
  change Module.finrank K Z+2≤Module.finrank K (productSpan M Z)
  omega

theorem normal_large_t_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h : T.RestrictedExact (normalTests N)) (hN:7≤Module.finrank K (normalTests N))
    (eta:Fin 3→K) (heta:eta∉normalRankOneColumns N)
    (hM:Module.finrank K (T.maskSpace eta)=3) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hZ:3≤Module.finrank K (T.normalConductorZ N eta)) :
    Module.finrank K (T.physicalE eta)≤1 := by
  have heta0:eta≠0:=fun he=>heta (he.symm ▸ (normalRankOneColumns N).zero_mem)
  have hF:=normal_perp_dim_two eta heta0
  have hZ0:T.normalConductorZ N eta≠⊥:=by
    intro he; rw [he,finrank_bot] at hZ; omega
  have hB:=h.normal_hopf_product_budget eta hM h1 hnz hZ0
  have hSpan:=h.normalBperp_span_budget eta
  have hh:=MMRank.finrank_jointSymmetrizer_le_one_of_nz_capacity
    (h.normalBperp eta) (by simp) (by simp)
    (fun z u=>h.normalBperp_nz eta h1 hnz z u) (by simp only [Fintype.card_fin,hF]; omega)
    (by simp only [Fintype.card_fin,hF]; omega)
  rw [h.normalBperp_joint] at hh
  exact (h.normal_physicalE_finrank_sym (by simp) (by simp) hN eta heta).trans hh

def normalPerpAction (N:Matrix (Fin 3) (Fin 3) K) (eta:Fin 3→K) :
    (dotLin eta).ker→ₗ[K](Fin 3→K) :=
  N.transpose.mulVecLin.comp (dotLin eta).ker.subtype

theorem normalPerpAction_apply (N:Matrix (Fin 3) (Fin 3) K) (eta:Fin 3→K) (s:(dotLin eta).ker) :
    normalPerpAction N eta s=Matrix.vecMul s.val N := by
  funext k
  change (∑ i:Fin 3,N i k*s.val i)=∑ i:Fin 3,s.val i*N i k
  exact Finset.sum_congr rfl (fun i hi=>mul_comm _ _)

theorem normal_factor_t_le_one
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N : Matrix (Fin 3) (Fin 3) K) (eta s:Fin 3→K)
    (heta:eta≠0) (hs:dotProduct s eta=0) (hNs:Matrix.vecMul s N≠0)
    (f:T.normalConductorZ (K∙N) eta→ₗ[K](dotLin eta).ker)
    (hf:Function.Injective f) (hker:∀ z,Matrix.vecMul (f z).val N=0) :
    Module.finrank K (T.normalConductorZ (K∙N) eta)≤1 := by
  let A:=normalPerpAction N eta
  have hA0:A≠0:=by
    intro he
    have hh:=LinearMap.congr_fun he (⟨s,LinearMap.mem_ker.mpr (by change dotProduct eta s=0; rwa [dotProduct_comm])⟩:(dotLin eta).ker)
    change normalPerpAction N eta _=0 at hh
    rw [normalPerpAction_apply] at hh
    exact hNs hh
  have hR : 1≤Module.finrank K A.range := by
    by_contra! h
    have hz:Module.finrank K A.range=0:=by omega
    exact hA0 (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
  have hd:=LinearMap.finrank_range_add_finrank_ker A
  change _+_=Module.finrank K (dotLin eta).ker at hd
  rw [normal_perp_dim_two eta heta] at hd
  have hle : f.range≤A.ker:=by
    rintro _ ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (normalPerpAction_apply N eta _).trans (hker z)
  have hdim:Module.finrank K f.range=Module.finrank K (T.normalConductorZ (K∙N) eta):=
    (LinearEquiv.ofInjective f hf).finrank_eq.symm
  have hh:=Submodule.finrank_mono hle
  rw [hdim] at hh
  omega

theorem normal_full_rowbank_not_joint
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h : T.RestrictedExact (normalTests N)) (eta r:Fin 3→K) (hr:r≠0)
    (L:(Fin 3→K)≃ₗ[K]Module.Dual K (Fin 3→K))
    (f:T.normalConductorZ N eta→ₗ[K](dotLin eta).ker)
    (hfact:∀ z u s,h.normalBfamily eta z u s=(L u s) • (f z).val)
    (z:T.normalConductorZ N eta) (hz:(f z).val≠0)
    (hbank:∀ a:Fin 3→K,matrixRowFamilyLin (Matrix.vecMulVec a r)∈MMRank.jointSymmetrizer (h.normalBfamily eta)) : False := by
  classical
  obtain ⟨i,hi⟩:=exists_nonzero_coord hr
  let a0:Fin 3→K:=Pi.single i 1
  let u:=L.symm (dotLin a0)
  have hu : L u r≠0:=by
    rw [show L u=dotLin a0 from L.apply_symm_apply _]
    change dotProduct a0 r≠0
    rw [show a0=Pi.single i 1 from rfl,single_dotProduct,one_mul]
    exact hi
  have hu0:u≠0:=by intro he; apply hu; simp [he]
  have hlt : K∙u < (⊤:Submodule K (Fin 3→K)) := by
    apply lt_of_le_of_ne le_top
    intro he
    have hh:=finrank_span_singleton (K:=K) hu0
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  obtain ⟨v,hv,hvu⟩:=exists_mem_notMem_of_lt hlt
  obtain ⟨a,ha,hann⟩:=Submodule.exists_le_ker_of_notMem hvu
  obtain ⟨b,hb⟩:=dotLin_surjective a
  have hvb:dotProduct b v≠0:=by rwa [← hb] at ha
  have hub:dotProduct b u=0:=by
    have hh:=LinearMap.mem_ker.mp (hann (Submodule.subset_span (Set.mem_singleton_self u)))
    rwa [← hb] at hh
  have hh:=hbank b z u v
  change h.normalBfamily eta z u (matrixRowFamilyLin (Matrix.vecMulVec b r) v)=
    h.normalBfamily eta z v (matrixRowFamilyLin (Matrix.vecMulVec b r) u) at hh
  rw [matrixRowFamilyLin_apply,matrixRowFamilyLin_apply] at hh
  rw [Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,dotProduct_comm v b,dotProduct_comm u b,hub,zero_smul] at hh
  rw [map_zero,hfact,map_smul] at hh
  exact hz ((smul_eq_zero.mp hh).resolve_left (mul_ne_zero hvb hu))

#print axioms normal_large_t_impossible
#print axioms normal_factor_t_le_one
#print axioms normal_full_rowbank_not_joint
end M3Foundation
