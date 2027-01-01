import ThreeColumnRigidity
/-! Pure finite-dimensional core of the evaluation-plane rigidity. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] [Infinite K]

theorem sum_single_coordinates (H : Fin 3 → Submodule K (V3 K))
    (x : ∀ i, H i) : (∑ i, Pi.single i (x i)) = x := by
  classical
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem annihilates_one_from_other_two
    (H : Fin 3 → Submodule K (V3 K)) (l : Module.Dual K (∀ i, H i))
    (hker : ∀ t : V3 K, (∀ i,t i≠0) → ∀ x,
      coordinateSum H t x = 0 → l x = 0)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hs : H j ⊔ H k = ⊤) (v : H i) :
    l (Pi.single i v) = 0 := by
  have hm : -(v : V3 K) ∈ H j ⊔ H k := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hm
  let y : ∀ n, H n := Pi.single i v + Pi.single j (⟨b,hb⟩ : H j) + Pi.single k (⟨c,hc⟩ : H k)
  have hy : coordinateSum H (1 : V3 K) y = 0 := by
    simp only [y,map_add,coordinateSum_single,Pi.one_apply,one_smul]
    rw [add_assoc,he,add_neg_cancel]
  have hh := annihilates_single_of_zeroSum H l hker y hy i
  simpa [y,Pi.single_apply,hij,hik] using hh

theorem distinct_column_planes_sup_top
    (A B : Submodule K (V3 K)) (hA : Module.finrank K A = 2)
    (hB : Module.finrank K B = 2) (hne : A≠B) : A ⊔ B = ⊤ := by
  have ht := Submodule.finrank_mono (show A ⊔ B ≤ ⊤ from le_top)
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at ht
  have hn : 3 ≤ Module.finrank K (A ⊔ B : Submodule K (V3 K)) := by
    by_contra! hh
    have h1 : A = A ⊔ B := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have h2 : B = A ⊔ B := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    exact hne (h1.trans h2.symm)
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  omega

theorem annihilator_zero_of_two_dead_coordinates
    (H : Fin 3 → Submodule K (V3 K))
    (M : Submodule K (∀ i,H i))
    (hproj : ∀ i, ∀ v : H i, ∃ x ∈ M, x i=v)
    (l : Module.Dual K (∀ i,H i)) (hl : l ∈ M.dualAnnihilator)
    (i : Fin 3) (hzero : ∀ j≠i, ∀ v : H j, l (Pi.single j v)=0) : l=0 := by
  classical
  have hi (v : H i) : l (Pi.single i v)=0 := by
    obtain ⟨x,hx,hxi⟩ := hproj i v
    have hsum : (∑ j, l (Pi.single j (x j)))=0 := by
      rw [← map_sum,sum_single_coordinates]
      exact (Submodule.mem_dualAnnihilator l).mp hl x hx
    rw [Finset.sum_eq_single i] at hsum
    · rwa [hxi] at hsum
    · intro j hj hji
      exact hzero j hji _
    · simp
  apply LinearMap.ext
  intro x
  rw [← sum_single_coordinates H x,map_sum]
  exact Finset.sum_eq_zero (fun j hj => by
    by_cases hji : j=i
    · subst j
      exact hi _
    · exact hzero j hji _)

#print axioms annihilates_one_from_other_two
#print axioms distinct_column_planes_sup_top
#print axioms annihilator_zero_of_two_dead_coordinates
end M3Foundation
