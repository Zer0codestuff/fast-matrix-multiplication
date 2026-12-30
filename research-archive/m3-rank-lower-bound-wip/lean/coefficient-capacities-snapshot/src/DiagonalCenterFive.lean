import NativeFour
/-! The centralizer of a nonscalar diagonal 3-by-3 operator has dimension
at most five. Equality in the two-equal/one-distinct chart contains the
entire physical 2-by-2 block. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K:Type*} [Field K]

def diagonalCenter (a:Fin 3→K) : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {C | ∀ i j,a i≠a j→C i j=0}
  zero_mem' := by simp
  add_mem' := by intro A B hA hB i j hij; simp [hA i j hij,hB i j hij]
  smul_mem' := by intro c A hA i j hij; simp [hA i j hij]

theorem commute_diagonal_mem_center (a:Fin 3→K) (C:Matrix (Fin 3) (Fin 3) K)
    (h:Commute (Matrix.diagonal a) C) : C∈diagonalCenter a := by
  intro i j hij
  have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M i j) h.eq
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  by_contra hn
  exact hij (mul_right_cancel₀ hn (by simpa [mul_comm (C i j)] using he))

theorem diagonalCenter_distinct (a:Fin 3→K) (ha : Function.Injective a) :
    Module.finrank K (diagonalCenter a)≤3 := by
  let F : diagonalCenter a→ₗ[K](Fin 3→K) := {
    toFun C i:=C.val i i
    map_add' C D:=by funext i; rfl
    map_smul' c C:=by funext i; rfl }
  have hi : Function.Injective F := by
    intro C D he
    apply Subtype.ext
    ext i j
    by_cases h : i=j
    · subst j
      exact congrFun he i
    · have h' : a i≠a j := fun e=>h (ha e)
      exact (C.property i j h').trans (D.property i j h').symm
  have hh:=LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh

def centerFiveCoords (C:Matrix (Fin 3) (Fin 3) K) : Fin 5→K :=
  ![C 0 0,C 0 1,C 1 0,C 1 1,C 2 2]

theorem diagonalCenter_01_dim_le_five (a:Fin 3→K) (h01:a 0=a 1) (h12:a 1≠a 2) :
    Module.finrank K (diagonalCenter a)≤5 := by
  let F : diagonalCenter a→ₗ[K](Fin 5→K) := {
    toFun C:=centerFiveCoords C.val
    map_add' C D:=by funext i; fin_cases i <;> rfl
    map_smul' c C:=by funext i; fin_cases i <;> rfl }
  have h02 : a 0≠a 2:=fun he=>h12 (h01.symm.trans he)
  have hi : Function.Injective F := by
    intro C D he
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrFun he 0
    · exact congrFun he 1
    · exact (C.property 0 2 h02).trans (D.property 0 2 h02).symm
    · exact congrFun he 2
    · exact congrFun he 3
    · exact (C.property 1 2 h12).trans (D.property 1 2 h12).symm
    · exact (C.property 2 0 (Ne.symm h02)).trans (D.property 2 0 (Ne.symm h02)).symm
    · exact (C.property 2 1 (Ne.symm h12)).trans (D.property 2 1 (Ne.symm h12)).symm
    · exact congrFun he 4
  have hh:=LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh

def coordinatePlane01 : Submodule K (Fin 3→K) :=
  (LinearMap.proj 2).ker

theorem coordinatePlane01_dim : Module.finrank K (coordinatePlane01 (K:=K))=2 := by
  have he:=nonzeroForm_ker_finrank (LinearMap.proj 2 : (Fin 3→K)→ₗ[K]K)
    (by intro h; have hz:=LinearMap.congr_fun h (fun _=>1); simp at hz)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  exact Nat.eq_sub_of_add_eq he

theorem diagonalCenter_01_full_doubleBank (a:Fin 3→K) (h01:a 0=a 1) (h12:a 1≠a 2)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE: E≤diagonalCenter a) (h5:Module.finrank K E=5) :
    doubleBank (coordinatePlane01 (K:=K)) coordinatePlane01≤E := by
  have hc:=diagonalCenter_01_dim_le_five a h01 h12
  have he : E=diagonalCenter a := Submodule.eq_of_le_of_finrank_le hE (by omega)
  rw [he]
  intro C hC i j hij
  have hcol : ∀ j,C 2 j=0 := by
    intro j
    exact LinearMap.mem_ker.mp (hC.1 j)
  have hrow : ∀ i,C i 2=0 := by
    intro i
    exact LinearMap.mem_ker.mp (hC.2 i)
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact False.elim (hij h01)
  · exact hrow 0
  · exact False.elim (hij h01.symm)
  · exact False.elim (hij rfl)
  · exact hrow 1
  · exact hcol 0
  · exact hcol 1
  · exact hcol 2

#print axioms diagonalCenter_distinct
#print axioms diagonalCenter_01_full_doubleBank
end M3Native
