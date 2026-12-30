import ConductorIdentities
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
/-! Physical map dimension bound for the conductor proof. The subspace
inclusion hypotheses are exactly those supplied by the native identities. -/
open scoped BigOperators
namespace M3Foundation
variable {K P Q S : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S]

/-- The trace pairing is nondegenerate, proved by outer matrix units. -/
theorem tracePairLin_injective :
    Function.Injective (tracePairLin : Matrix P S K → (Matrix S P K →ₗ[K] K)) := by
  classical
  intro C D h
  ext p s
  have he := LinearMap.congr_fun h (Matrix.vecMulVec
    (Pi.single s (1 : K)) (Pi.single p (1 : K)))
  change (∑ a, ∑ b, C a b * Matrix.vecMulVec (Pi.single s (1 : K))
      (Pi.single p (1 : K)) b a) =
    ∑ a, ∑ b, D a b * Matrix.vecMulVec (Pi.single s (1 : K))
      (Pi.single p (1 : K)) b a at he
  simpa [Matrix.vecMulVec_apply,Pi.single_apply,mul_ite,ite_mul] using he

/-- The rank-one physical map is linear also in its test coefficient. -/
def physicalRankMapLin (theta : Q → K) :
    Matrix P S K →ₗ[K] (Matrix S P K →ₗ[K] (Q → K)) where
  toFun C := physicalRankMap C theta
  map_add' C D := by
    apply LinearMap.ext
    intro T
    change tracePairLin (C+D) T • theta =
      tracePairLin C T • theta + tracePairLin D T • theta
    have he : tracePairLin (C+D) T = tracePairLin C T + tracePairLin D T := by
      simp [tracePairLin,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    rw [he,add_smul]
  map_smul' a C := by
    apply LinearMap.ext
    intro T
    change tracePairLin (a • C) T • theta = a • (tracePairLin C T • theta)
    have he : tracePairLin (a • C) T = a * tracePairLin C T := by
      simp [tracePairLin,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [he,smul_smul]

@[simp] theorem physicalRankMapLin_apply (theta : Q → K) (C : Matrix P S K) :
    physicalRankMapLin theta C = physicalRankMap C theta := rfl

/-- Let the eta-output coordinate carry all physical tests; all other
standard output coordinates carry a test from E. -/
noncomputable def physicalCombined [DecidableEq Q]
    (E : Submodule K (Matrix P S K)) (eta : Q → K) (q₀ : Q) :
    ((Matrix P S K) × ({q : Q // q ≠ q₀} → E)) →ₗ[K]
      (Matrix S P K →ₗ[K] (Q → K)) where
  toFun X := physicalRankMap X.1 eta +
    ∑ j : {q : Q // q ≠ q₀}, physicalRankMap (X.2 j : Matrix P S K)
      (Pi.single j.val (1 : K))
  map_add' X Y := by
    change physicalRankMap (X.1+Y.1) eta +
      ∑ j : {q : Q // q ≠ q₀}, physicalRankMap
        ((X.2 j : Matrix P S K) + (Y.2 j : Matrix P S K)) (Pi.single j.val (1 : K)) =
      (physicalRankMap X.1 eta + ∑ j : {q : Q // q ≠ q₀},
        physicalRankMap (X.2 j : Matrix P S K) (Pi.single j.val (1 : K))) +
      (physicalRankMap Y.1 eta + ∑ j : {q : Q // q ≠ q₀},
        physicalRankMap (Y.2 j : Matrix P S K) (Pi.single j.val (1 : K)))
    simp_rw [← physicalRankMapLin_apply,map_add,Finset.sum_add_distrib]
    abel
  map_smul' a X := by
    change physicalRankMap (a • X.1) eta +
      ∑ j : {q : Q // q ≠ q₀}, physicalRankMap
        (a • (X.2 j : Matrix P S K)) (Pi.single j.val (1 : K)) =
      a • (physicalRankMap X.1 eta + ∑ j : {q : Q // q ≠ q₀},
        physicalRankMap (X.2 j : Matrix P S K) (Pi.single j.val (1 : K)))
    simp only [← physicalRankMapLin_apply,map_smul]
    rw [smul_add, Finset.smul_sum]

theorem physicalCombined_apply_main [DecidableEq Q]
    (E : Submodule K (Matrix P S K)) (eta : Q → K) (q₀ : Q)
    (X : Matrix P S K × ({q : Q // q ≠ q₀} → E))
    (T : Matrix S P K) :
    physicalCombined E eta q₀ X T q₀ = tracePairLin X.1 T * eta q₀ := by
  change (physicalRankMap X.1 eta T +
    (∑ j : {q : Q // q ≠ q₀}, physicalRankMap (X.2 j : Matrix P S K)
      (Pi.single j.val (1 : K))) T) q₀ = _
  simp only [Pi.add_apply,LinearMap.sum_apply,Finset.sum_apply]
  change tracePairLin X.1 T * eta q₀ +
    ∑ j : {q : Q // q ≠ q₀}, tracePairLin (X.2 j : Matrix P S K) T *
      (Pi.single j.val (1 : K) : Q → K) q₀ = _
  have hz : ∀ j : {q : Q // q ≠ q₀}, q₀ ≠ j.val := fun j h => j.property h.symm
  simp [Pi.single_apply,hz]

theorem physicalCombined_apply_other [DecidableEq Q]
    (E : Submodule K (Matrix P S K)) (eta : Q → K) (q₀ : Q)
    (X : Matrix P S K × ({q : Q // q ≠ q₀} → E))
    (T : Matrix S P K) (j : {q : Q // q ≠ q₀}) :
    physicalCombined E eta q₀ X T j.val =
      tracePairLin X.1 T * eta j.val + tracePairLin (X.2 j : Matrix P S K) T := by
  change (physicalRankMap X.1 eta T +
    (∑ k : {q : Q // q ≠ q₀}, physicalRankMap (X.2 k : Matrix P S K)
      (Pi.single k.val (1 : K))) T) j.val = _
  simp only [Pi.add_apply,LinearMap.sum_apply,Finset.sum_apply]
  change tracePairLin X.1 T * eta j.val +
    ∑ k : {q : Q // q ≠ q₀}, tracePairLin (X.2 k : Matrix P S K) T *
      (Pi.single k.val (1 : K) : Q → K) j.val = _
  congr 1
  calc
    (∑ k : {q : Q // q ≠ q₀}, tracePairLin (X.2 k : Matrix P S K) T *
      (Pi.single k.val (1 : K) : Q → K) j.val) =
      ∑ k : {q : Q // q ≠ q₀}, if j = k then tracePairLin (X.2 k : Matrix P S K) T else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases he : j = k
      · subst k; simp [Pi.single_apply]
      · have hv : j.val ≠ k.val := fun hh => he (Subtype.ext hh)
        simp [Pi.single_apply,he,hv]
    _ = _ := by simp

theorem physicalCombined_injective [DecidableEq Q]
    (E : Submodule K (Matrix P S K)) (eta : Q → K) (q₀ : Q)
    (heta : eta q₀ ≠ 0) : Function.Injective (physicalCombined E eta q₀) := by
  intro X Y h
  have hC : X.1 = Y.1 := by
    apply tracePairLin_injective
    apply LinearMap.ext
    intro T
    have he := congrArg (fun f : Matrix S P K →ₗ[K] (Q → K) => f T q₀) h
    rw [physicalCombined_apply_main,physicalCombined_apply_main] at he
    exact mul_right_cancel₀ heta he
  apply Prod.ext hC
  funext j
  apply Subtype.ext
  apply tracePairLin_injective
  apply LinearMap.ext
  intro T
  have he := congrArg (fun f : Matrix S P K →ₗ[K] (Q → K) => f T j.val) h
  rw [physicalCombined_apply_other,physicalCombined_apply_other,hC] at he
  exact add_left_cancel he

/-- Dimension lower bound of the native physical maps, without computing
an intersection of two tensor-product map spaces. -/
theorem physical_span_finrank_lower
    (E : Submodule K (Matrix P S K))
    (L : Submodule K (Matrix S P K →ₗ[K] (Q → K)))
    (eta : Q → K) (heta : eta ≠ 0)
    (hEta : ∀ C, physicalRankMap C eta ∈ L)
    (hE : ∀ C ∈ E, ∀ theta, physicalRankMap C theta ∈ L) :
    Fintype.card P * Fintype.card S + (Fintype.card Q - 1) * Module.finrank K E ≤
      Module.finrank K L := by
  classical
  obtain ⟨q₀,hq₀⟩ := M3Pointcap.exists_nonzero_coord heta
  let f := physicalCombined E eta q₀
  have hf : ∀ X, f X ∈ L := fun X =>
    L.add_mem (hEta X.1) (L.sum_mem (fun j hj => hE _ (X.2 j).property _))
  let g := f.codRestrict L hf
  have hg : Function.Injective g := fun X Y he =>
    physicalCombined_injective E eta q₀ hq₀ (congrArg Subtype.val he)
  have hd := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_prod,Module.finrank_matrix,Module.finrank_pi_fintype] at hd
  simp only [Module.finrank_self,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hd
  have hc : Fintype.card {q : Q // q ≠ q₀} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype_compl (fun q : Q => q = q₀), Fintype.card_subtype_eq]
  rw [hc] at hd
  exact hd

#print axioms tracePairLin_injective
#print axioms physicalCombined_injective
#print axioms physical_span_finrank_lower
end M3Foundation
