import Kreiss.Strictness

/-! Statements that do not go through `iSup`, so its junk value for unbounded sets cannot matter,
and Theorem 2 with a loss that visibly depends on the dimension only. -/

noncomputable section
namespace Kreiss
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem theorem_1a_pointwise {n : ℕ} (hn : 1 ≤ n) (dim : Module.finrank ℂ E = n)
    (A : E →L[ℂ] E) (h : FiniteK A) :
    (∀ k : ℕ, ‖A^k‖ ≤ Cstar n * K A) ∧ BddAbove (Set.range fun k : ℕ => ‖A^k‖) := by
  let := FiniteDimensional.completeSpace ℂ E
  have hh := pointwise_bound hn (dim ▸ finite_annihilated A) h
  exact ⟨hh, ⟨_, Set.forall_mem_range.mpr hh⟩⟩

theorem theorem_1d_pointwise {n : ℕ} (hn : 2 ≤ n) (dim : Module.finrank ℂ E = n)
    (smooth : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y : E => ‖y‖) x)
    (A : E →L[ℂ] E) (h : FiniteK A) :
    ∃ c : ℝ, c < Cstar n * K A ∧ ∀ k : ℕ, ‖A^k‖ ≤ c :=
  ⟨_, theorem_1d hn dim smooth A h,
    le_ciSup (theorem_1a_pointwise (by omega) dim A h).2⟩

theorem delta_eq {n : ℕ} (hn : 2 ≤ n) :
    delta n = (6*(n:ℝ)-11) / (66*n*(2*n-1)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < 2*(n:ℝ)-1 := by linarith
  have h2 : (0:ℝ) < n := by linarith
  unfold delta
  rw [div_sub_div _ _ (by positivity) (by positivity), div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The loss is chosen before the space, the norm, the operator and the power. -/
theorem theorem_2_uniform {n : ℕ} (hn : 2 ≤ n) (dim : Module.finrank ℂ E = n)
    (A : E →L[ℂ] E) {k : ℕ} (hk : 1 ≤ k)
    (hs : spectralRadius ℂ A < ENNReal.ofReal (outerRadius k)) :
    0 < (6*(n:ℝ)-11) / (66*n*(2*n-1)) ∧
    ‖A^k‖ ≤ Cstar (k+1) * kappa A k ∧
    (n ≤ k → ‖A^k‖ ≤ (Cstar n - (6*(n:ℝ)-11) / (66*n*(2*n-1))) * kappa A k) := by
  let := FiniteDimensional.completeSpace ℂ E
  rw [← delta_eq hn]
  exact ⟨delta_pos hn, theorem_2_short A hk hs,
    fun h => long_circle (dim ▸ finite_annihilated A) hn h hs⟩
end Kreiss
