import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
/-! Finite generic choice over an infinite field using affine lines,
without multivariate polynomial geometry. -/
namespace M3Conductor
variable {K V I : Type*} [Field K] [Infinite K]
  [AddCommGroup V] [Module K V]

private theorem mem_of_nonzero_smul_mem (M : Submodule K V) {a : K} {v : V}
    (ha : a ≠ 0) (h : a • v ∈ M) : v ∈ M := by
  have hh := M.smul_mem a⁻¹ h
  simpa [smul_smul,inv_mul_cancel₀ ha] using hh

/-- Finitely many proper submodules cannot cover a vector space over an
infinite field. No finite-dimensionality hypothesis is needed. -/
theorem exists_avoid_finset (G : Finset I) (M : I → Submodule K V)
    (hp : ∀ i ∈ G, M i ≠ ⊤) :
    ∃ x : V, ∀ i ∈ G, x ∉ M i := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert i H hi ih =>
    obtain ⟨x,hx⟩ := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    by_cases hxi : x ∈ M i
    · have hy' : ∃ y : V, y ∉ M i := by
        by_contra! hn
        exact hp i (Finset.mem_insert_self i H) (Submodule.eq_top_iff'.mpr hn)
      obtain ⟨y,hy⟩ := hy'
      let bad : I → Set K := fun j => {t | x + t • y ∈ M j}
      have hbad (j : I) (hj : j ∈ insert i H) : (bad j).Finite := by
        apply Set.Subsingleton.finite
        intro t ht u hu
        change x + t • y ∈ M j at ht
        change x + u • y ∈ M j at hu
        by_contra htu
        have hd : (t-u) • y ∈ M j := by
          have hh := (M j).sub_mem ht hu
          convert hh using 1
          rw [sub_smul]
          abel
        have hym : y ∈ M j := mem_of_nonzero_smul_mem (M j) (sub_ne_zero.mpr htu) hd
        by_cases hji : j = i
        · subst j
          exact hy hym
        · have hjH := Finset.mem_of_mem_insert_of_ne hj hji
          have hxm : x ∈ M j := by
            have hh := (M j).sub_mem ht ((M j).smul_mem t hym)
            simpa using hh
          exact hx j hjH hxm
      let allBad : Set K := ⋃ j ∈ (↑(insert i H) : Set I), bad j
      have hf : allBad.Finite :=
        (insert i H).finite_toSet.biUnion (fun j hj => hbad j hj)
      have ht' : ∃ t : K, t ∉ allBad := by
        by_contra! hn
        have he : allBad = Set.univ := Set.eq_univ_of_forall hn
        exact Set.infinite_univ (he ▸ hf)
      obtain ⟨t,ht⟩ := ht'
      refine ⟨x+t • y, fun j hj hmem => ht ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨j,hj,hmem⟩
    · refine ⟨x, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hxi
      · exact hx j hj

theorem exists_avoid_fintype [Fintype I] (M : I → Submodule K V)
    (hp : ∀ i, M i ≠ ⊤) : ∃ x : V, ∀ i, x ∉ M i := by
  classical
  obtain ⟨x,hx⟩ := exists_avoid_finset Finset.univ M (fun i _ => hp i)
  exact ⟨x,fun i => hx i (Finset.mem_univ i)⟩

#print axioms exists_avoid_finset
#print axioms exists_avoid_fintype
end M3Conductor
