import NormalDoubleResponse
/-! Six-dimensional kernel bound and the five-symmetrizer refinement. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K : Type*} [Field K]

theorem physicalRankMap_zero_of_nonzero_eta
    (eta:Fin 3→K) (heta:eta≠0) (C:Matrix (Fin 3) (Fin 3) K)
    (h:physicalRankMap C eta=0) : C=0 := by
  obtain ⟨i,hi⟩:=exists_nonzero_coord heta
  apply tracePairLin_injective
  apply LinearMap.ext
  intro X
  have hh:=congrFun (LinearMap.congr_fun h X) i
  change tracePairLin C X*eta i=0 at hh
  have hz:tracePairLin C X=0:=(mul_eq_zero.mp hh).resolve_right hi
  simpa [tracePairLin] using hz

def normalPairKernelMap
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=Fin 2) N)
    (eta:Fin 3→K) (theta:Fin 2→Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    (normalPairCombined D eta theta E).ker→ₗ[K]((Fin 3→K)×(Fin 3→K)) where
  toFun x:=(x.val.2.1.val.mulVec (D.a 0),x.val.2.2.val.mulVec (D.a 1))
  map_add' x y:=by apply Prod.ext <;> simp [Matrix.add_mulVec]
  map_smul' c x:=by apply Prod.ext <;> simp [Matrix.smul_mulVec]

set_option backward.isDefEq.respectTransparency false in
theorem normalPairKernelMap_injective
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=Fin 2) N)
    (eta:Fin 3→K) (theta:Fin 2→Fin 3→K)
    (heta:eta≠0) (hη:∀ j,dotProduct (D.s j) eta=0)
    (hdual:∀ j k,dotProduct (D.s j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    Function.Injective (normalPairKernelMap D eta theta E) := by
  intro x y he
  have h0:x.val.2.1.val.mulVec (D.a 0)=y.val.2.1.val.mulVec (D.a 0):=congrArg Prod.fst he
  have h1:x.val.2.2.val.mulVec (D.a 1)=y.val.2.2.val.mulVec (D.a 1):=congrArg Prod.snd he
  have hx:=normal_pair_kernel_equations D eta theta hη hdual E x
  have hy:=normal_pair_kernel_equations D eta theta hη hdual E y
  have hC0:x.val.2.1.val=y.val.2.1.val:=by
    have hl:=hx 0
    have hr:=hy 0
    rw [if_pos rfl,h0,h1] at hl
    rw [if_pos rfl] at hr
    exact hl.trans hr.symm
  have hC1:x.val.2.2.val=y.val.2.2.val:=by
    have hl:=hx 1
    have hr:=hy 1
    rw [if_neg (by decide : (1:Fin 2)≠0),h0,h1] at hl
    rw [if_neg (by decide : (1:Fin 2)≠0)] at hr
    exact hl.trans hr.symm
  have hx0:=LinearMap.mem_ker.mp x.property
  have hy0:=LinearMap.mem_ker.mp y.property
  change physicalRankMap x.val.1 eta+D.adjustedTwo (theta 0) x.val.2.1.val+
    D.adjustedTwo (theta 1) x.val.2.2.val=0 at hx0
  change physicalRankMap y.val.1 eta+D.adjustedTwo (theta 0) y.val.2.1.val+
    D.adjustedTwo (theta 1) y.val.2.2.val=0 at hy0
  rw [hC0,hC1] at hx0
  have hf:physicalRankMap x.val.1 eta=physicalRankMap y.val.1 eta:=
    add_right_cancel (add_right_cancel (hx0.trans hy0.symm))
  have hz:physicalRankMap (x.val.1-y.val.1) eta=0:=by
    change physicalRankMapLin eta (x.val.1-y.val.1)=0
    rw [map_sub]
    exact sub_eq_zero.mpr hf
  have hC2:=sub_eq_zero.mp (physicalRankMap_zero_of_nonzero_eta eta heta _ hz)
  apply Subtype.ext
  exact Prod.ext hC2 (Prod.ext (Subtype.ext hC0) (Subtype.ext hC1))

theorem normal_pair_response_dimension
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=Fin 2) N)
    (eta:Fin 3→K) (theta:Fin 2→Fin 3→K)
    (heta:eta≠0) (hη:∀ j,dotProduct (D.s j) eta=0)
    (hdual:∀ j k,dotProduct (D.s j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)))
    (hEta:∀ C,physicalRankMap C eta∈L)
    (hE:∀ C∈E,∀ ξ,D.adjustedTwo ξ C∈L) :
    9+2*Module.finrank K E≤Module.finrank K L+6 := by
  let F:=normalPairCombined D eta theta E
  have hF:F.range≤L:=by
    rintro y ⟨x,rfl⟩
    exact L.add_mem (L.add_mem (hEta x.1) (hE x.2.1.val x.2.1.property (theta 0)))
      (hE x.2.2.val x.2.2.property (theta 1))
  have hk:=LinearMap.finrank_le_finrank_of_injective (normalPairKernelMap_injective D eta theta heta hη hdual E)
  change Module.finrank K F.ker≤_ at hk
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hk
  have hr:=Submodule.finrank_mono hF
  have hd:=LinearMap.finrank_range_add_finrank_ker F
  simp only [Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin] at hd
  omega

theorem joint_rankone_rowline
    (r:Fin 3→K) (hr:r≠0)
    (L:(Fin 3→K)≃ₗ[K]Module.Dual K (Fin 3→K))
    (a:Fin 3→K)
    (h:∀ u v:Fin 3→K,dotProduct v a*L u r=dotProduct u a*L v r) :
    a∈K∙(fun j=>L (Pi.single j 1) r) := by
  classical
  obtain ⟨i,hi⟩:=exists_nonzero_coord hr
  let u:=L.symm (dotLin (Pi.single i 1))
  have hu : L u r≠0:=by
    rw [show L u=dotLin (Pi.single i 1) from L.apply_symm_apply _]
    change dotProduct (Pi.single i 1) r≠0
    rw [single_dotProduct,one_mul]
    exact hi
  refine Submodule.mem_span_singleton.mpr ⟨dotProduct u a/L u r,?_⟩
  funext j
  have hh:=h u (Pi.single j 1)
  rw [single_dotProduct,one_mul] at hh
  change (dotProduct u a/L u r)*(L (Pi.single j 1) r)=a j
  field_simp [hu] <;> simpa only [mul_comm (a j)] using hh.symm

theorem normal_pair_response_dimension_refined
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=Fin 2) N)
    (eta:Fin 3→K) (theta:Fin 2→Fin 3→K)
    (heta:eta≠0) (hη:∀ j,dotProduct (D.s j) eta=0)
    (hdual:∀ j k,dotProduct (D.s j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)))
    (hEta:∀ C,physicalRankMap C eta∈L)
    (hE:∀ C∈E,∀ ξ,D.adjustedTwo ξ C∈L)
    (b:Fin 3→K)
    (hLine:∀ a:Fin 3→K,Matrix.vecMulVec a (Matrix.vecMul (D.s 0) (D.basis 0).val)∈E→a∈K∙b) :
    9+2*Module.finrank K E≤Module.finrank K L+4 := by
  let F:=normalPairCombined D eta theta E
  let P:=normalPairKernelMap D eta theta E
  let Y:=P.range
  let I0: (Fin 3→K)→ₗ[K]((Fin 3→K)×(Fin 3→K)):=LinearMap.inl K _ _
  let W:=I0.range
  have hI0:Function.Injective I0:=fun x y he=>congrArg Prod.fst he
  have hW:Module.finrank K W=3:=by
    change Module.finrank K I0.range=3
    rw [← (LinearEquiv.ofInjective I0 hI0).finrank_eq]
    simp
  have hb:Module.finrank K (K∙b)≤1:=by
    by_cases hz:b=0
    · rw [hz,Submodule.span_zero_singleton,finrank_bot]; decide
    · rw [finrank_span_singleton hz]
  have hIntersect:Y⊓W≤(K∙b).map I0:=by
    intro y hy
    obtain ⟨x,hx⟩:=hy.1
    obtain ⟨z,hz⟩:=hy.2
    have h2:x.val.2.2.val.mulVec (D.a 1)=0:=by
      have hh:=congrArg Prod.snd (hx.trans hz.symm)
      exact hh
    have h1:x.val.2.1.val.mulVec (D.a 0)∈K∙b:=by
      apply hLine
      have hh:=normal_pair_kernel_equations D eta theta hη hdual E x 0
      rw [if_pos rfl,h2] at hh
      simp only [Matrix.zero_vecMulVec,add_zero] at hh
      rw [← hh]
      exact x.val.2.1.property
    have hz' : z=x.val.2.1.val.mulVec (D.a 0):=congrArg Prod.fst (hz.trans hx.symm)
    exact ⟨z,hz'.symm ▸ h1,hz⟩
  have hInt:Module.finrank K ↥(Y⊓W)≤1:=
    (Submodule.finrank_mono hIntersect).trans ((Submodule.finrank_map_le _ _).trans hb)
  have hSum:=Submodule.finrank_sup_add_finrank_inf_eq Y W
  have hTop:=Submodule.finrank_le (Y⊔W)
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hTop
  have hY:Module.finrank K Y=Module.finrank K F.ker:=
    (LinearEquiv.ofInjective P (normalPairKernelMap_injective D eta theta heta hη hdual E)).finrank_eq.symm
  have hk:Module.finrank K F.ker≤4:=by omega
  have hF:F.range≤L:=by
    rintro y ⟨x,rfl⟩
    exact L.add_mem (L.add_mem (hEta x.1) (hE x.2.1.val x.2.1.property (theta 0)))
      (hE x.2.2.val x.2.2.property (theta 1))
  have hr:=Submodule.finrank_mono hF
  have hd:=LinearMap.finrank_range_add_finrank_ker F
  simp only [Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin] at hd
  omega

#print axioms normal_pair_response_dimension
#print axioms joint_rankone_rowline
#print axioms normal_pair_response_dimension_refined
end M3Foundation
