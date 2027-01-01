import GenericMaskOpen
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
/-! Avoid the literal image of every singular coefficient simultaneously
on a nonempty polynomial-open set. -/
open scoped BigOperators
namespace M3Foundation
variable {K P Q I : Type*} [Field K] [Infinite K]
variable [Fintype P] [Fintype Q] [Fintype I]

noncomputable def linearFormPolynomial (f : Module.Dual K (Q → K)) : MvPolynomial Q K := by
  classical
  exact ∑ q, MvPolynomial.C (f (Pi.single q (1 : K))) * MvPolynomial.X q

theorem linearFormPolynomial_eval (f : Module.Dual K (Q → K)) (x : Q → K) :
    MvPolynomial.eval x (linearFormPolynomial f) = f x := by
  classical
  have hx : ∑ q, x q • Pi.single q (1 : K) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  calc
    MvPolynomial.eval x (linearFormPolynomial f) =
        ∑ q, f (Pi.single q (1 : K)) * x q := by
      simp [linearFormPolynomial]
    _ = f (∑ q, x q • Pi.single q (1 : K)) := by
      simp [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = f x := by rw [hx]

theorem linearFormPolynomial_ne_zero (f : Module.Dual K (Q → K)) (hf : f ≠ 0) :
    linearFormPolynomial f ≠ 0 := by
  intro h
  apply hf
  apply LinearMap.ext
  intro x
  have hh := linearFormPolynomial_eval f x
  rw [h,map_zero] at hh
  exact hh.symm

theorem singular_image_open (A : I → Matrix Q P K) :
    ∃ g : MvPolynomial Q K, g ≠ 0 ∧ ∀ eta, MvPolynomial.eval eta g ≠ 0 →
      ∀ i, (A i).rank < Fintype.card Q → eta ∉ (A i).mulVecLin.range := by
  classical
  let J := {i : I // (A i).rank < Fintype.card Q}
  have hproper (j : J) : (A j.val).mulVecLin.range ≠ ⊤ := by
    intro he
    have hr : Module.finrank K (A j.val).mulVecLin.range = Fintype.card Q := by
      rw [he,finrank_top,Module.finrank_fintype_fun_eq_card]
    rw [Matrix.finrank_range_mulVecLin] at hr
    exact (ne_of_lt j.property) hr
  have hf (j : J) : ∃ f : Module.Dual K (Q → K),
      f ∈ (A j.val).mulVecLin.range.dualAnnihilator ∧ f ≠ 0 := by
    apply (Submodule.ne_bot_iff _).mp
    intro he
    exact hproper j (Submodule.dualAnnihilator_eq_bot_iff.mp he)
  choose f hf using hf
  obtain ⟨g,hg,hgood⟩ := MMRank.polynomial_open_finset
    (fun j : J => linearFormPolynomial (f j)) (fun j => linearFormPolynomial_ne_zero _ (hf j).2)
  refine ⟨g,hg,fun eta heta i hi he => ?_⟩
  let j : J := ⟨i,hi⟩
  have hne := hgood eta heta j
  rw [linearFormPolynomial_eval] at hne
  exact hne ((Submodule.mem_dualAnnihilator (f j)).mp (hf j).1 _ he)

#print axioms singular_image_open
end M3Foundation
