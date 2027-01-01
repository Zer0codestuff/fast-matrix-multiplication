import ResponseFibreProjection
/-! Coordinate-free response restriction, then a basis evaluation to
apply the elementary ≤3-dimensional dyad bank capacity theorem. -/
namespace M3Foundation
open Module
variable {K Z J : Type*} [Field K] [AddCommGroup Z] [Module K Z] [Module.Finite K Z] [Fintype J]

noncomputable def responseBasisMatrix (e:Module.Basis J K Z) :
    (Z→ₗ[K](Fin 3→K))→ₗ[K]Matrix (Fin 3) J K where
  toFun f:=fun p j=>f (e j) p
  map_add' f g:=rfl
  map_smul' c f:=rfl

noncomputable def dualBasisEval (e:Module.Basis J K Z) : Module.Dual K Z→ₗ[K](J→K) where
  toFun f:=fun j=>f (e j)
  map_add' f g:=rfl
  map_smul' c f:=rfl

theorem dualBasisEval_injective (e:Module.Basis J K Z) : Function.Injective (dualBasisEval e) := by
  intro f g he
  apply e.ext
  intro j
  exact congrFun he j

theorem responseBasisMatrix_word (e:Module.Basis J K Z) (b:Z→ₗ[K]K) (a:Fin 3→K) :
    responseBasisMatrix e (responseWordEmbed b a)=Matrix.vecMulVec a (dualBasisEval e b) := by
  ext p j
  change b (e j)*a p=a p*b (e j)
  ring

theorem responseFibre_matrix_rank_le
    (R:Submodule K (Z→ₗ[K](Fin 3→K))) (b:Z→ₗ[K]K) (W:Matrix (Fin 3) (Fin 3) K)
    (hcol:∀ p, (fun s=>W s p)∈responseFibre R b) : W.rank≤Module.finrank K (responseFibre R b) := by
  have hle:W.mulVecLin.range≤responseFibre R b := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.span_le.mpr (by rintro x ⟨p,rfl⟩;exact hcol p)
  rw [←Matrix.finrank_range_mulVecLin]
  exact Submodule.finrank_mono hle

theorem responseFibre_scale
    (R:Submodule K (Z→ₗ[K](Fin 3→K))) (b:Z→ₗ[K]K) (c:K) (hc:c≠0) :
    responseFibre R (c•b)=responseFibre R b := by
  ext a
  change responseWordEmbed (c•b) a∈R↔responseWordEmbed b a∈R
  have he:responseWordEmbed (c•b) a=c•responseWordEmbed b a:=by ext z s;change (c*b z)*a s=c*(b z*a s);ring
  rw [he]
  constructor
  · intro hm
    have hh:=R.smul_mem c⁻¹ hm
    rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at hh
  · exact R.smul_mem c

theorem dualRestrict_ker (H:Submodule K (Module.Dual K Z)) :
    (show Module.Dual K Z→ₗ[K]Module.Dual K H.dualCoannihilator from {
      toFun f:=f.comp H.dualCoannihilator.subtype
      map_add' f g:=rfl
      map_smul' c f:=rfl }).ker=H := by
  let X:=H.dualCoannihilator
  have hEq:X.dualAnnihilator=H:=Subspace.dualCoannihilator_dualAnnihilator_eq
  apply Eq.trans ?_ hEq
  ext f
  change f.comp X.subtype=0↔f∈X.dualAnnihilator
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hf z hz
    exact LinearMap.congr_fun hf ⟨z,hz⟩
  · intro hf
    apply LinearMap.ext
    intro z
    exact hf z.val z.property

#print axioms responseFibre_matrix_rank_le
#print axioms responseFibre_scale
#print axioms dualRestrict_ker
end M3Foundation
