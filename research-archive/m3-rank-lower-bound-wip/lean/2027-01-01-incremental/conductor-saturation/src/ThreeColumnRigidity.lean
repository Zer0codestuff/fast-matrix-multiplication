import ExceptionalDirection
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
/-! Three-column evaluation-plane rigidity. A space of 3×3 matrices of
dimension at least five whose every vector evaluation has dimension at most
two has a common physical column plane. Elementary finite-dimensional
proof, avoiding a polynomial syzygy classification. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] [Infinite K]

abbrev V3 (K : Type*) := Fin 3 → K

def coordinateSum (H : Fin 3 → Submodule K (V3 K)) (t : V3 K) :
    (∀ i, H i) →ₗ[K] V3 K where
  toFun x := ∑ i, t i • (x i : V3 K)
  map_add' x y := by
    change (∑ i, t i • ((x i : V3 K)+(y i : V3 K))) = _
    simp only [smul_add,Finset.sum_add_distrib] <;> rfl
  map_smul' c x := by
    change (∑ i, t i • (c • (x i : V3 K))) = _
    simp [Finset.smul_sum,smul_smul,mul_comm]

theorem coordinateSum_single (H : Fin 3 → Submodule K (V3 K))
    (t : V3 K) (i : Fin 3) (v : H i) :
    coordinateSum H t (Pi.single i v) = t i • (v : V3 K) := by
  classical
  let x : ∀ j, H j := Pi.single i v
  change (∑ j, t j • (x j : V3 K)) = _
  rw [Finset.sum_eq_single i]
  · simp [x]
  · intro j hj hji
    simp [x,Pi.single_apply,hji]
  · simp

theorem coordinateSum_range (H : Fin 3 → Submodule K (V3 K))
    (t : V3 K) (ht : ∀ i, t i ≠ 0) :
    (coordinateSum H t).range = H 0 ⊔ H 1 ⊔ H 2 := by
  classical
  let S := H 0 ⊔ H 1 ⊔ H 2
  have h0 : H 0 ≤ S := le_sup_left.trans le_sup_left
  have h1 : H 1 ≤ S := le_sup_right.trans le_sup_left
  have h2 : H 2 ≤ S := le_sup_right
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    change (∑ i, t i • (x i : V3 K)) ∈ S
    apply S.sum_mem
    intro i hi
    apply S.smul_mem
    have hx : (x i : V3 K) ∈ H i := (x i).property
    fin_cases i
    · exact h0 hx
    · exact h1 hx
    · exact h2 hx
  · have hs (i : Fin 3) : H i ≤ (coordinateSum H t).range := by
      intro x hx
      refine ⟨Pi.single i ⟨(t i)⁻¹ • x,(H i).smul_mem _ hx⟩,?_⟩
      rw [coordinateSum_single]
      change t i • ((t i)⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ (ht i),one_smul]
    exact sup_le (sup_le (hs 0) (hs 1)) (hs 2)

/-- A common kernel condition for all nonzero weights isolates each
coordinate of any unweighted zero-sum tuple. -/
theorem annihilates_single_of_zeroSum
    (H : Fin 3 → Submodule K (V3 K))
    (l : Module.Dual K (∀ i, H i))
    (hker : ∀ t : V3 K, (∀ i,t i≠0) → ∀ x,
      coordinateSum H t x = 0 → l x = 0)
    (x : ∀ i, H i)
    (hx : coordinateSum H (1 : V3 K) x = 0) (j : Fin 3) :
    l (Pi.single j (x j)) = 0 := by
  classical
  obtain ⟨c,hc0,hc1⟩ : ∃ c : K, c≠0 ∧ c≠1 := by
    obtain ⟨c,_,hc⟩ := Set.infinite_univ.exists_notMem_finset ({0,1} : Finset K)
    exact ⟨c,by simpa using hc⟩
  let t : V3 K := fun i => if i=j then c else 1
  have ht (i : Fin 3) : t i ≠ 0 := by
    by_cases hi : i=j <;> simp [t,hi,hc0]
  let y : ∀ i, H i := fun i => (t i)⁻¹ • x i
  have hy : coordinateSum H t y = 0 := by
    change (∑ i, t i • ((t i)⁻¹ • (x i : V3 K))) = 0
    simp only [smul_smul,mul_inv_cancel₀ (ht _),one_smul]
    simpa [coordinateSum] using hx
  have hlx := hker 1 (fun _ => one_ne_zero) x hx
  have hly := hker t ht y hy
  let v : ∀ i, H i := Pi.single j (x j)
  have he : y = x + (c⁻¹-1) • v := by
    funext i
    by_cases hi : i=j
    · subst i
      have hv : v j = x j := by simp [v]
      have htj : t j = c := by simp [t]
      change (t j)⁻¹ • x j = x j + (c⁻¹-1) • v j
      rw [htj,hv]
      calc
        c⁻¹ • x j = (1 + (c⁻¹-1)) • x j := by rw [add_comm,sub_add_cancel]
        _ = x j + (c⁻¹-1) • x j := by rw [add_smul,one_smul]
    · simp [y,t,v,hi,Pi.single_apply]
  rw [he,map_add,map_smul,hlx,zero_add] at hly
  have hc : c⁻¹-1 ≠ 0 := by
    intro hz
    apply hc1
    exact inv_eq_one.mp (sub_eq_zero.mp hz)
  exact (smul_eq_zero.mp hly).resolve_left hc

#print axioms coordinateSum_range
#print axioms annihilates_single_of_zeroSum
end M3Foundation
