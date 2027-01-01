import PhysicalBound
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
/-! Trace annihilators: their exact dimension and exclusion of rank-one
matrices in the saturated conductor setting. -/
open scoped BigOperators
namespace M3Foundation
variable {K P S Q I : Type*} [Field K]
variable [Fintype P] [Fintype S] [Fintype Q] [Fintype I]

theorem tracePairLin_symm (C : Matrix P S K) (X : Matrix S P K) :
    tracePairLin C X = tracePairLin X C := by
  change (∑ p, ∑ s, C p s * X s p) = _
  rw [Finset.sum_comm]
  simp [tracePairLin,mul_comm]

def traceDualMap : Matrix S P K →ₗ[K] Module.Dual K (Matrix P S K) where
  toFun := tracePairLin
  map_add' X Y := by
    apply LinearMap.ext
    intro C
    simp [← tracePairLin_symm C, map_add]
  map_smul' a X := by
    apply LinearMap.ext
    intro C
    simp [← tracePairLin_symm C, map_smul]

theorem traceDualMap_injective :
    Function.Injective (traceDualMap : Matrix S P K →ₗ[K] Module.Dual K (Matrix P S K)) :=
  tracePairLin_injective

theorem traceDualMap_surjective :
    Function.Surjective (traceDualMap : Matrix S P K →ₗ[K] Module.Dual K (Matrix P S K)) := by
  classical
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (traceDualMap : Matrix S P K →ₗ[K] Module.Dual K (Matrix P S K))) ?_).mp
    traceDualMap_injective
  rw [Subspace.dual_finrank_eq, Module.finrank_matrix, Module.finrank_matrix]
  simp [mul_comm]

def traceAnnihilator (E : Submodule K (Matrix P S K)) : Submodule K (Matrix S P K) :=
  E.dualAnnihilator.comap traceDualMap

theorem mem_traceAnnihilator_iff (E : Submodule K (Matrix P S K)) (X : Matrix S P K) :
    X ∈ traceAnnihilator E ↔ ∀ C ∈ E, tracePairLin C X = 0 := by
  change traceDualMap X ∈ E.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  change (∀ C ∈ E, tracePairLin X C = 0) ↔ _
  simp only [tracePairLin_symm (P := S) (S := P) X]

theorem finrank_traceAnnihilator (E : Submodule K (Matrix P S K)) :
    Module.finrank K E + Module.finrank K (traceAnnihilator E) =
      Fintype.card P * Fintype.card S := by
  have he := (Submodule.equivMapOfInjective traceDualMap traceDualMap_injective
      (traceAnnihilator E)).finrank_eq
  have hm : (traceAnnihilator E).map traceDualMap = E.dualAnnihilator := by
    apply Submodule.map_comap_eq_self
    rw [LinearMap.range_eq_top.mpr traceDualMap_surjective]
    exact le_top
  rw [hm] at he
  rw [he, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_matrix]
  simp

/-- A nonzero matrix of rank at most one factors as a nonzero outer product. -/
theorem exists_nonzero_outer_of_rank_le_one
    (X : Matrix S P K) (hX : X ≠ 0) (hr : X.rank ≤ 1) :
    ∃ a : S → K, ∃ b : P → K, a ≠ 0 ∧ b ≠ 0 ∧ X = Matrix.vecMulVec a b := by
  classical
  have hcoord : ∃ s p, X s p ≠ 0 := by
    by_contra! hz
    apply hX
    ext s p
    exact hz s p
  obtain ⟨s,p,hp⟩ := hcoord
  let a : S → K := fun t => X t p
  have ha : a ≠ 0 := fun he => hp (congrFun he s)
  have ham : a ∈ X.mulVecLin.range := by
    refine ⟨Pi.single p 1, ?_⟩
    funext t
    simp [a, Matrix.mulVecLin, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  have he : K ∙ a = X.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ham)
    rw [finrank_span_singleton ha, Matrix.finrank_range_mulVecLin]
    exact hr
  have hb (j : P) : ∃ z : K, z • a = fun t => X t j := by
    have hv : (fun t => X t j) ∈ X.mulVecLin.range := by
      refine ⟨Pi.single j 1, ?_⟩
      funext t
      simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    rw [← he, Submodule.mem_span_singleton] at hv
    exact hv
  choose b hb using hb
  have hfac : X = Matrix.vecMulVec a b := by
    ext t j
    have h := congrFun (hb j) t
    simpa [Matrix.vecMulVec_apply, mul_comm] using h.symm
  refine ⟨a,b,ha,?_,hfac⟩
  intro hz
  apply hX
  rw [hfac,hz]
  simp

#print axioms traceDualMap_surjective
#print axioms finrank_traceAnnihilator
#print axioms exists_nonzero_outer_of_rank_le_one
end M3Foundation
