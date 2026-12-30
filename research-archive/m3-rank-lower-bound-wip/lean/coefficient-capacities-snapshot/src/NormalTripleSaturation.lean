import NormalTriplePhi
import NormalTripleMatchingEquality
/-! Projected-response saturation and the matching-coordinate equality
shape. The nine-dimensional baseline is counted independently. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

set_option backward.isDefEq.respectTransparency false in
theorem normalPhi_kernel_and_saturation
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (eta:Fin 3→K) (heta:eta≠0) (theta r:Fin 2→Fin 3→K)
    (hη:∀ j,dotProduct (r j) eta=0)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (he:Module.finrank K E=7)
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)))
    (hL:Module.finrank K L≤15)
    (hEta:∀ C,physicalRankMap C eta∈L)
    (hE:∀ C∈E,∀ ξ,D.adjustedTwo ξ C∈L) :
    (8≤Module.finrank K (normalPhi D theta r E).ker)∧
    (Module.finrank K (normalPhi D theta r E).ker≤8→
      ((normalPhi D theta r E).range).map tracePairVector=L.map (responseProject r)) := by
  let F:=normalPhi D theta r E
  let A:=F.range.map tracePairVector
  let B:=L.map (responseProject r)
  have hAB:A≤B:=normalPhi_projected_budget D theta r hdual E L hE
  have hA:Module.finrank K A=Module.finrank K F.range:=
    (Submodule.equivMapOfInjective _ tracePairVector_injective F.range).finrank_eq.symm
  have hB:=responseProject_baseline_budget eta heta r hη L hEta
  change 9+Module.finrank K B≤Module.finrank K L at hB
  have hr:=Submodule.finrank_mono hAB
  rw [hA] at hr
  have hd:=LinearMap.finrank_range_add_finrank_ker F
  simp only [Module.finrank_prod,he] at hd
  constructor
  · change 8≤Module.finrank K F.ker
    omega
  · intro hk
    change Module.finrank K F.ker≤8 at hk
    apply Submodule.eq_of_le_of_finrank_le hAB
    rw [hA]
    omega

theorem normalPhi_saturated_annihilator
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta r:Fin 2→Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)))
    (hEq:((normalPhi D theta r E).range).map tracePairVector=L.map (responseProject r))
    (X:Matrix (Fin 3) (Fin 3) K)
    (hX:∀ x:E×E,∀ j,tracePairLin ((normalPhi D theta r E x) j) X=0)
    (Q:Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)) (hQ:Q∈L) :
    responseProject r Q X=0 := by
  have hmem:responseProject r Q∈L.map (responseProject r):=⟨Q,hQ,rfl⟩
  rw [← hEq] at hmem
  obtain ⟨Y,⟨x,rfl⟩,he⟩:=hmem
  rw [← he]
  funext j
  change tracePairLin ((normalPhi D theta r E x) j) X=0
  exact hX x j

set_option backward.isDefEq.respectTransparency false in
theorem normalPhi_matching_shape
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta r:Fin 2→Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (he:Module.finrank K E=7) (hk:8≤Module.finrank K (normalPhi D theta r E).ker)
    (M:Matrix (Fin 3) (Fin 3) K≃ₗ[K]RowTriple (Fin 3→K))
    (G:(normalPhi D theta r E).ker→ₗ[K]RowTriple (Fin 3→K))
    (hG:Function.Injective G)
    (h1:∀ x,M x.val.1.val=rowFirst (K:=K) (G x))
    (h2:∀ x,M x.val.2.val=rowSecond (K:=K) (G x)) :
    Module.finrank K (normalPhi D theta r E).ker≤8∧
    ∃ F:Submodule K (Fin 3→K),Module.finrank K F≤2∧
      ∀ C∈E,(M C).2.1∈F∧(M C).2.2∈F := by
  let E':=E.map M.toLinearMap
  have he':Module.finrank K E'=7:=by
    rw [← he]
    exact (Submodule.equivMapOfInjective _ M.injective E).finrank_eq.symm
  let Z:=rowMatchKernel E'
  have hZ(x:(normalPhi D theta r E).ker):G x∈Z:=by
    constructor
    · change rowFirst (K:=K) (G x)∈E'
      rw [← h1]
      exact ⟨x.val.1.val,x.val.1.property,rfl⟩
    · change rowSecond (K:=K) (G x)∈E'
      rw [← h2]
      exact ⟨x.val.2.val,x.val.2.property,rfl⟩
  let G':(normalPhi D theta r E).ker→ₗ[K]Z:=G.codRestrict Z hZ
  have hi:Function.Injective G':=fun x y heq=>hG (congrArg (fun z:Z=>z.val) heq)
  have hbound:=LinearMap.finrank_le_finrank_of_injective hi
  change Module.finrank K (normalPhi D theta r E).ker≤Module.finrank K (rowMatchKernel E') at hbound
  have hX:Module.finrank K (Fin 3→K)=3:=by simp
  have hC:=Submodule.finrank_mono (show E'⊓rowLine≤rowLine from inf_le_right)
  rw [rowLine_dim,hX] at hC
  have htwice:=row_match_kernel_twice E'
  rw [he'] at htwice
  obtain ⟨F,hF,hFM⟩:=row_match_kernel_shape E' hX he' (by omega)
  refine ⟨by omega,F,hF,?_⟩
  intro C hC'
  exact hFM (M C) ⟨C,hC',rfl⟩

#print axioms normalPhi_kernel_and_saturation
#print axioms normalPhi_saturated_annihilator
#print axioms normalPhi_matching_shape
end M3Foundation
