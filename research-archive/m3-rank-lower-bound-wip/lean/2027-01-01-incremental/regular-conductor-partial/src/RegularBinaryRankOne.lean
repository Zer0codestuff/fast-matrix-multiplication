import RegularRulingWord
import RegularRankOneFamilyAlternative
/-! A singular binary matrix family has a common left line or
nonzero common input kernel. Direct two-coordinate determinants,
therefore valid in characteristic two as well. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem binary_det_zero_rank_le_one (A:Matrix (Fin 2) (Fin 2) K) (hA:A.det=0) :
    Module.finrank K A.mulVecLin.range≤1:=by
  have hex:∃ x:Fin 2→K,x≠0∧A.mulVec x=0:=by
    by_cases h0:A 0 0=0∧A 0 1=0
    · by_cases h1:A 1 0=0∧A 1 1=0
      · refine ⟨![1,0],by intro he;have hh:=congrFun he 0;simpa using hh,?_⟩
        funext q;fin_cases q <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,h0.1,h0.2,h1.1,h1.2]
      · let x:Fin 2→K:=![-A 1 1,A 1 0]
        refine ⟨x,?_ ,?_⟩
        · intro hz;apply h1;constructor
          · have hh:=congrFun hz 1;simpa [x] using hh
          · have hh:=congrFun hz 0;simpa [x] using hh
        · funext q;fin_cases q <;> simp [x,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h0.1,h0.2] <;> ring
    · let x:Fin 2→K:=![-A 0 1,A 0 0]
      refine ⟨x,?_,?_⟩
      · intro hz;apply h0;constructor
        · have hh:=congrFun hz 1;simpa [x] using hh
        · have hh:=congrFun hz 0;simpa [x] using hh
      · funext q
        fin_cases q
        · simp [x,Matrix.mulVec,dotProduct,Fin.sum_univ_two];ring
        · simp [x,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
          rw [Matrix.det_fin_two] at hA
          linear_combination hA
  obtain ⟨x,hx,hx0⟩:=hex
  have hn:A.mulVecLin.ker≠⊥:=(Submodule.ne_bot_iff _).mpr ⟨x,hx0,hx⟩
  have hd0:0<Module.finrank K A.mulVecLin.ker:=Nat.pos_of_ne_zero (fun he=>hn (Submodule.finrank_eq_zero.mp he))
  have hdim:=A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  omega

def binaryPencilLinear (F:V→ₗ[K]Matrix (Fin 2) (Fin 2) K) : V→ₗ[K]((Fin 2→K)→ₗ[K](Fin 2→K)) where
  toFun v:=(F v).mulVecLin
  map_add' x y:=by ext u j;simp [map_add,Matrix.mulVecLin_apply,Matrix.add_mulVec]
  map_smul' t x:=by ext u j;simp [map_smul,Matrix.mulVecLin_apply,Matrix.smul_mulVec]

theorem binary_singular_pencil_alternative (F:V→ₗ[K]Matrix (Fin 2) (Fin 2) K)
    (hF:∀ v,(F v).det=0):
    (∃ H:Submodule K (Fin 2→K),Module.finrank K H≤1 ∧ ∀ v,(F v).mulVecLin.range≤H) ∨
    ∃ x:Fin 2→K,x≠0∧∀ v,(F v).mulVec x=0 := by
  rcases rankOne_family_line_or_nonzero_kernel (binaryPencilLinear F)
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) (fun v=>binary_det_zero_rank_le_one (F v) (hF v)) with h|h
  · exact Or.inl h
  · obtain ⟨E,hE,hker⟩:=h
    obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hE
    exact Or.inr ⟨x,hx0,fun v=>hker v hx⟩

#print axioms binary_singular_pencil_alternative
end M3Atoms
