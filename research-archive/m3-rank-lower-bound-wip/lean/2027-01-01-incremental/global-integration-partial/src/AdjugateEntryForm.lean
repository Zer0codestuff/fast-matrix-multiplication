import AdjugateThreeMinors

/-! A signed two-by-two minor represents each adjugate entry.
We prove the nine finite cases once over a generic commutative
ring so polynomial natDegree checks do not reduce large matrices. -/
open scoped Matrix BigOperators
namespace M3Integration
variable {R:Type*} [CommRing R]

theorem adjugate_entry_difference (M:Matrix (Fin 3) (Fin 3) R) (i j:Fin 3) :
    ∃ a b c d e f g h:Fin 3,M.adjugate i j=M a b*M c d-M e f*M g h := by
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j
  · exact ⟨1,1,2,2,1,2,2,1,rfl⟩
  · exact ⟨0,2,2,1,0,1,2,2,neg_add_eq_sub _ _⟩
  · exact ⟨0,1,1,2,0,2,1,1,rfl⟩
  · exact ⟨1,2,2,0,1,0,2,2,neg_add_eq_sub _ _⟩
  · exact ⟨0,0,2,2,0,2,2,0,rfl⟩
  · exact ⟨0,2,1,0,0,0,1,2,neg_add_eq_sub _ _⟩
  · exact ⟨1,0,2,1,1,1,2,0,rfl⟩
  · exact ⟨0,1,2,0,0,0,2,1,neg_add_eq_sub _ _⟩
  · exact ⟨0,0,1,1,0,1,1,0,rfl⟩

theorem adjugate_all_minors_zero (M:Matrix (Fin 3) (Fin 3) R)
    (h:∀ p q i j,M p i*M q j=M p j*M q i) : M.adjugate=0 := by
  ext i j
  rw [Matrix.adjugate_fin_three,Matrix.zero_apply]
  have hneg {a b:R}(he:a=b):-a+b=0:=by rw [he,neg_add_cancel]
  fin_cases i <;> fin_cases j
  · exact sub_eq_zero.mpr (h 1 2 1 2)
  · exact hneg (h 0 2 1 2)
  · exact sub_eq_zero.mpr (h 0 1 1 2)
  · exact hneg (h 1 2 0 2)
  · exact sub_eq_zero.mpr (h 0 2 0 2)
  · exact hneg (h 0 1 0 2)
  · exact sub_eq_zero.mpr (h 1 2 0 1)
  · exact hneg (h 0 2 0 1)
  · exact sub_eq_zero.mpr (h 0 1 0 1)

set_option pp.fullNames true
#print axioms adjugate_entry_difference
#print axioms adjugate_all_minors_zero
end M3Integration
