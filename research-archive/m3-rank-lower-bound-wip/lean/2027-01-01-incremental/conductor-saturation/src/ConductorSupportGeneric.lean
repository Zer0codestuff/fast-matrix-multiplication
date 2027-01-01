import FirstRepConciseGuard
import MMRank.GenericMatrixDirections
/-! A finite-dimensional code over an infinite field has a word
supported on its entire active coordinate set. -/
open scoped BigOperators
namespace M3Foundation
open MvPolynomial
variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

theorem exists_full_support_word (D : Submodule K (I→K)) :
    ∃ d:D,∀ w:D,∀ i:I,w.val i≠0→d.val i≠0 := by
  classical
  let e := Module.finBasis K D
  let P := Fin (Module.finrank K D)
  let J := {i:I // ∃ w:D,w.val i≠0}
  let f : J→MvPolynomial P K := fun i=>∑ j,C ((e j).val i.val)*X j
  have hEval (x:P→K) (i:J) : MvPolynomial.eval x (f i) = (∑ j,x j•e j:D).val i.val := by
    simp [f,map_sum,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  have hf (i:J) : f i≠0 := by
    obtain ⟨w,hw⟩:=i.property
    intro hz
    have he := hEval (e.repr w) i
    rw [hz,map_zero,e.sum_repr] at he
    exact hw he.symm
  obtain ⟨x,hx⟩ := MMRank.exists_eval_all_ne_zero f hf
  refine ⟨∑ j,x j•e j,fun w i hw=>?_⟩
  exact hEval x ⟨i,⟨w,hw⟩⟩ ▸ hx ⟨i,⟨w,hw⟩⟩

#print axioms exists_full_support_word
end M3Foundation
