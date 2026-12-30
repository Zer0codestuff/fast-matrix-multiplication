import NormalDoubleResponseBound
import NormalDoubleComplement
/-! Full ordinary and refined response bounds in the same actual
restricted tape, not a projected approximate identity. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.RestrictedExact.normal_double_physical_bounds
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:7≤Module.finrank K (normalTests N))
    (D:NormalComplement (J:=Fin 2) N) (eta:Fin 3→K) (theta:Fin 2→Fin 3→K)
    (heta:eta∉normalRankOneColumns N) (hη:∀ j,dotProduct (D.s j) eta=0)
    (hdual:∀ j k,dotProduct (D.s j) (theta k)=if j=k then 1 else 0) :
    (9+2*Module.finrank K (T.conductorE eta)≤Fintype.card I+6) ∧
    (∀ b:Fin 3→K,
      (∀ a:Fin 3→K,Matrix.vecMulVec a (Matrix.vecMul (D.s 0) (D.basis 0).val)∈T.physicalE eta→a∈K∙b)→
      9+2*Module.finrank K (T.conductorE eta)≤Fintype.card I+4) := by
  classical
  let R:=T.liftNormal D
  let L : Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)) :=
    Submodule.span K (Set.range (R.physicalQ eta))
  have hEta : ∀ C,physicalRankMap C eta∈L := by
    intro C
    rw [← h.normal_physicalQ_sum_gamma D eta hη C]
    exact L.sum_mem (fun i hi=>L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
  have hE : ∀ C∈T.physicalE eta,∀ ξ,D.adjustedTwo ξ C∈L := by
    intro C hC ξ
    let F:=L.comap (D.adjustedTwo ξ)
    have hle:T.conductorE eta≤F.map T.gammaLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,hm,d,hd,rfl⟩
      obtain ⟨u,rfl⟩:=hm
      obtain ⟨C',hrep⟩:=T.exists_conductor_rep eta d hd
      have hmem : D.adjustedTwo ξ (C' u)∈L := by
        rw [D.adjustedTwo_apply,← h.normal_physicalQ_sum_conductor D eta heta d C' hrep ξ u]
        exact L.sum_mem (fun i hi=>L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
      exact ⟨C' u,hmem,funext (hrep u)⟩
    obtain ⟨C',hmem,he⟩:=hle hC
    have hh := h.gamma_injective_codim2 (by simp) (by simp) hN he
    subst C'
    exact hmem
  have heta0:eta≠0:=fun he=>heta (he.symm ▸ (normalRankOneColumns N).zero_mem)
  have hL:Module.finrank K L≤Fintype.card I:=finrank_range_le_card (R.physicalQ eta)
  have hdim:=h.normal_finrank_physicalE hN eta
  constructor
  · have hh:=normal_pair_response_dimension D eta theta heta0 hη hdual (T.physicalE eta) L hEta hE
    rw [hdim] at hh
    exact hh.trans (Nat.add_le_add_right hL _)
  · intro b hb
    have hh:=normal_pair_response_dimension_refined D eta theta heta0 hη hdual (T.physicalE eta) L hEta hE b hb
    rw [hdim] at hh
    exact hh.trans (Nat.add_le_add_right hL _)

theorem normal_factor_left_kernel_general
    {N : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.RestrictedExact (normalTests N)) (eta : Fin 3→K)
    (L:(Fin 3→K)≃ₗ[K]Module.Dual K (Fin 3→K))
    (f:T.normalConductorZ N eta→ₗ[K](dotLin eta).ker)
    (hf:∀ z u s,h.normalBfamily eta z u s=(L u s) • (f z).val) :
    ∀ z,∀ C∈N,Matrix.vecMul (f z).val C=0 := by
  classical
  intro z C hC
  funext k
  let x:Fin 3→K:=Pi.single k 1
  let u:=L.symm (dotLin x)
  have hmat : h.normalBmat eta z u=Matrix.vecMulVec x (f z).val := by
    ext s q
    have he:=hf z u (Pi.single s 1)
    rw [show L u=dotLin x from L.apply_symm_apply _,h.normalBfamily_apply] at he
    have hh:=congrFun he q
    change (Matrix.vecMul (Pi.single s 1) (h.normalBmat eta z u)) q=
      (dotLin x (Pi.single s 1))*((f z).val q) at hh
    rw [Matrix.single_one_vecMul] at hh
    rw [show dotLin x (Pi.single s 1)=x s from by change dotProduct x (Pi.single s 1)=_; rw [dotProduct_single,mul_one]] at hh
    exact hh
  have ht:traceLinearMap (h.normalBmat eta z u) C=0 :=
    (mem_normalTests N _).mp (h.normalBmat_mem eta z u).1 C hC
  rw [hmat,traceNormal_outer_eval,Matrix.dotProduct_mulVec] at ht
  change dotProduct (Matrix.vecMul (f z).val C) (Pi.single k 1)=0 at ht
  rw [dotProduct_single,mul_one] at ht
  exact ht

theorem normal_factor_action_le_one
    {Z:Type*} [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (N : Matrix (Fin 3) (Fin 3) K) (eta s:Fin 3→K)
    (heta:eta≠0) (hs:dotProduct s eta=0) (hNs:Matrix.vecMul s N≠0)
    (f:Z→ₗ[K](dotLin eta).ker)
    (hf:Function.Injective f) (hker:∀ z,Matrix.vecMul (f z).val N=0) :
    Module.finrank K Z≤1 := by
  let A:=normalPerpAction N eta
  have hA0:A≠0:=by
    intro he
    have hh:=LinearMap.congr_fun he (⟨s,LinearMap.mem_ker.mpr (by change dotProduct eta s=0; rwa [dotProduct_comm])⟩:(dotLin eta).ker)
    change normalPerpAction N eta _=0 at hh
    rw [normalPerpAction_apply] at hh
    exact hNs hh
  have hR : 1≤Module.finrank K A.range := by
    by_contra! h
    exact hA0 (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)))
  have hd:=LinearMap.finrank_range_add_finrank_ker A
  change _+_=Module.finrank K (dotLin eta).ker at hd
  rw [normal_perp_dim_two eta heta] at hd
  have hle : f.range≤A.ker:=by
    rintro _ ⟨z,rfl⟩
    exact LinearMap.mem_ker.mpr ((normalPerpAction_apply N eta _).trans (hker z))
  have hdim:Module.finrank K f.range=Module.finrank K Z:=(LinearEquiv.ofInjective f hf).finrank_eq.symm
  have hh:=Submodule.finrank_mono hle
  rw [hdim] at hh
  omega

theorem normal_factor_joint_rowline
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:7≤Module.finrank K (normalTests N))
    (eta r:Fin 3→K) (heta:eta∉normalRankOneColumns N) (hr:r≠0)
    (L:(Fin 3→K)≃ₗ[K]Module.Dual K (Fin 3→K))
    (f:T.normalConductorZ N eta→ₗ[K](dotLin eta).ker)
    (hfact:∀ z u s,h.normalBfamily eta z u s=(L u s) • (f z).val)
    (z:T.normalConductorZ N eta) (hz:(f z).val≠0)
    (a:Fin 3→K) (ha:Matrix.vecMulVec a r∈T.physicalE eta) :
    a∈K∙(fun j=>L (Pi.single j 1) r) := by
  apply joint_rankone_rowline r hr L a
  intro u v
  have hM:=h.normal_physicalE_joint_le (by simp) (by simp) hN eta heta
    (show matrixRowFamilyLin (Matrix.vecMulVec a r)∈_ from Submodule.mem_map.mpr ⟨_,ha,rfl⟩)
  have hh:=hM z u v
  change h.normalBfamily eta z u (matrixRowFamilyLin (Matrix.vecMulVec a r) v)=
    h.normalBfamily eta z v (matrixRowFamilyLin (Matrix.vecMulVec a r) u) at hh
  rw [matrixRowFamilyLin_apply,matrixRowFamilyLin_apply] at hh
  simp only [Matrix.vecMul_vecMulVec,map_smul,hfact,smul_smul] at hh
  obtain ⟨i,hi⟩:=exists_nonzero_coord hz
  have he:=congrFun hh i
  exact mul_right_cancel₀ hi he

#print axioms MatrixTape.RestrictedExact.normal_double_physical_bounds
#print axioms normal_factor_action_le_one
#print axioms normal_factor_joint_rowline
end M3Foundation
