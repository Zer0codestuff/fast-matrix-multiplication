import SecantEndpoint.LimitPrinciple
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace SecantEndpoint
open Matrix Finset Module SecantDegree SecantThreshold Filter Topology
open scoped Classical ComplexOrder MatrixOrder

section ProductVectorVanishing

/-- Unnormalized Pfaffian alternating sum on a `2 * m` by `2 * m` matrix `A`:
`sum_{sigma in S_{2m}} sgn(sigma) * prod_{k < m} A_{sigma(2k), sigma(2k+1)}`. -/
def pfaffianSum {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℂ) *
    ∏ k : Fin m, A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)

/-- Product-vector / exterior `(a + 1)`-power vanishing (Section 6.2):
for any skew matrix `A` of size `2 * m` with `A.rank < 2 * m` (in particular, any
submatrix of a skew pencil of max rank `<= 2 * a` at block size `m = a + 1`),
the alternating Pfaffian sum vanishes identically. -/
theorem pfaffianSum_eq_zero_of_rank_lt {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hskew : Aᵀ = -A) (hrk : A.rank < 2 * m) :
    pfaffianSum A = 0 := by
  have hdiag : ∀ i, A i i = 0 := by
    intro i
    have h := congrArg (fun M : Matrix _ _ ℂ => M i i) hskew
    simp only [transpose_apply, Matrix.neg_apply] at h
    linear_combination h / 2
  -- Since rank A < 2 * m, ker Aᵀ is nontrivial, so there exists c ≠ 0 with sum_j c_j • A.row j = 0!
  have hker_pos : 0 < finrank ℂ (LinearMap.ker Aᵀ.mulVecLin) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [finrank_range_mulVecLin, rank_transpose, Module.finrank_pi, Fintype.card_fin] at hnull
    omega
  have hker_ne : LinearMap.ker Aᵀ.mulVecLin ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 * m), c i₀ ≠ 0 := by
    by_contra! h; exact hc_ne (funext h)
  have hrow_comb : ∀ y : Fin (2 * m), ∑ j : Fin (2 * m), c j * A j y = 0 := by
    intro y
    have hy := congrFun hc_ker y
    change ∑ j : Fin (2 * m), A j y * c j = 0 at hy
    simpa only [mul_comm] using hy
  -- Replace row i₀ by w and column i₀ by -w (with 0 at (i₀, i₀)).
  let rep (w : Fin (2 * m) → ℂ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    Matrix.of fun a b =>
      if a = i₀ ∧ b = i₀ then 0
      else if a = i₀ then w b
      else if b = i₀ then -w a
      else A a b
  have hrep_self : rep (A.row i₀) = A := by
    ext a b
    simp only [rep, Matrix.of_apply, Matrix.row]
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · subst ha hb; simp [hdiag]
    · subst ha; simp [hb]
    · subst b
      have h := congrArg (fun M : Matrix _ _ ℂ => M a i₀) hskew
      simp only [transpose_apply, Matrix.neg_apply] at h
      simp [ha, h]
    · simp [ha, hb]
  -- Linearity of w ↦ pfaffianSum (rep w): in each permutation σ, i₀ appears in a UNIQUE pair k₀!
  have hrep_linear : ∀ (w₁ w₂ : Fin (2 * m) → ℂ) (α β : ℂ),
      pfaffianSum (rep (α • w₁ + β • w₂)) = α * pfaffianSum (rep w₁) + β * pfaffianSum (rep w₂) := by
    intro w₁ w₂ α β
    unfold pfaffianSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let pos := σ.symm i₀
    let k₀ : Fin m := ⟨pos.val / 2, by omega⟩
    have hother : ∀ k : Fin m, k ≠ k₀ →
        ∀ w : Fin (2 * m) → ℂ,
          rep w (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
          A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) := by
      intro k hk w
      have hne1 : σ ⟨2 * k.val, by omega⟩ ≠ i₀ := by
        intro h
        have hpos : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = pos := by
          unfold pos
          rw [← h, Equiv.symm_apply_apply]
        have hv := congrArg Fin.val hpos
        dsimp only at hv
        apply hk
        exact Fin.ext (by dsimp only [k₀]; omega)
      have hne2 : σ ⟨2 * k.val + 1, by omega⟩ ≠ i₀ := by
        intro h
        have hpos : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = pos := by
          unfold pos
          rw [← h, Equiv.symm_apply_apply]
        have hv := congrArg Fin.val hpos
        dsimp only at hv
        apply hk
        exact Fin.ext (by dsimp only [k₀]; omega)
      simp [rep, hne1, hne2]
    have hprod_split (w : Fin (2 * m) → ℂ) :
        ∏ k : Fin m, rep w (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
        rep w (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) *
        ∏ k ∈ Finset.univ.erase k₀, A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
      congr 1
      exact Finset.prod_congr rfl fun k hk => hother k (Finset.mem_erase.mp hk).1 w
    rw [hprod_split, hprod_split, hprod_split]
    have hpair_ne : σ ⟨2 * k₀.val, by omega⟩ ≠ σ ⟨2 * k₀.val + 1, by omega⟩ :=
      fun h => by have := congrArg Fin.val (σ.injective h); simp at this
    have hpair_lin :
        rep (α • w₁ + β • w₂) (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) =
        α * rep w₁ (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) +
        β * rep w₂ (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) := by
      have hor : σ ⟨2 * k₀.val, by omega⟩ = i₀ ∨ σ ⟨2 * k₀.val + 1, by omega⟩ = i₀ := by
        by_cases heven : pos.val % 2 = 0
        · left
          have hfin : (⟨2 * k₀.val, by omega⟩ : Fin (2 * m)) = pos := Fin.ext (by dsimp [k₀]; omega)
          rw [hfin]; exact σ.apply_symm_apply i₀
        · right
          have hfin : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * m)) = pos := Fin.ext (by dsimp [k₀]; omega)
          rw [hfin]; exact σ.apply_symm_apply i₀
      rcases hor with h1 | h2
      · have h2' : σ ⟨2 * k₀.val + 1, by omega⟩ ≠ i₀ := fun h => hpair_ne (h1.trans h.symm)
        simp [rep, h1, h2']
      · have h1' : σ ⟨2 * k₀.val, by omega⟩ ≠ i₀ := fun h => hpair_ne (h.trans h2.symm)
        simp [rep, h1', h2]; ring
    rw [hpair_lin]
    ring
  have hrep_zero : pfaffianSum (rep 0) = 0 := by
    have h := hrep_linear 0 0 0 0
    simp at h
    exact h
  have hrep_sum : ∀ s : Finset (Fin (2 * m)),
      pfaffianSum (rep (∑ j ∈ s, c j • A.row j)) = ∑ j ∈ s, c j * pfaffianSum (rep (A.row j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hrep_zero]
    | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
      have h := hrep_linear (A.row j) (∑ k ∈ s, c k • A.row k) (c j) 1
      rw [one_smul, one_mul, ih] at h
      exact h
  -- For every j ≠ i₀, pfaffianSum (rep (A.row j)) = 0 by involution σ ↦ swap i₀ j * σ!
  have hrep_dup : ∀ j : Fin (2 * m), j ≠ i₀ → pfaffianSum (rep (A.row j)) = 0 := by
    intro j hj
    let τ : Equiv.Perm (Fin (2 * m)) := Equiv.swap i₀ j
    have hsign_τ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hj.symm
    let ρ (x : Fin (2 * m)) := if x = i₀ then j else x
    have hr (a b) : rep (A.row j) a b = A (ρ a) (ρ b) := by
      have h := congrArg (fun M : Matrix _ _ ℂ => M a j) hskew
      simp only [transpose_apply, Matrix.neg_apply] at h
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;>
        simp [rep, ρ, Matrix.row, ha, hb, hdiag, h]
    have hρ (a) : ρ (τ a) = ρ a := by
      by_cases ha : a = i₀
      · subst a
        simp [τ, ρ]
      by_cases haj : a = j
      · subst a
        simp [τ, ρ]
      rw [show τ a = a from Equiv.swap_apply_of_ne_of_ne ha haj]
    have hinv (a b) : rep (A.row j) (τ a) (τ b) = rep (A.row j) a b := by
      rw [hr, hr, hρ, hρ]
    have hself_neg : pfaffianSum (rep (A.row j)) = -pfaffianSum (rep (A.row j)) := by
      unfold pfaffianSum
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
      have hprod : ∏ k : Fin m, rep (A.row j) ((τ * σ) ⟨2 * k.val, by omega⟩) ((τ * σ) ⟨2 * k.val + 1, by omega⟩) =
          ∏ k : Fin m, rep (A.row j) (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) :=
        Finset.prod_congr rfl fun k _ => hinv _ _
      simp only [Equiv.coe_mulLeft, hprod, map_mul, hsign_τ, Units.val_neg,
        one_mul, Int.cast_neg, neg_mul, neg_neg]
    linear_combination hself_neg / 2
  have hsum0 : ∑ j : Fin (2 * m), c j • A.row j = 0 := by
    ext y
    simpa [Finset.sum_apply, Matrix.row] using hrow_comb y
  have htotal := hrep_sum Finset.univ
  rw [hsum0, hrep_zero] at htotal
  rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [hrep_dup j hj, mul_zero])
    (fun h => (h (Finset.mem_univ _)).elim), hrep_self] at htotal
  exact (mul_eq_zero.mp htotal.symm).resolve_left hi₀

/-- Specialization to three-set skew spaces of max ordinary rank `<= 2 * a`:
every `(2 * (a + 1))`-element principal specialization of the pencil has vanishing Pfaffian. -/
theorem skew_pencil_pfaffian_vanish {I E : Type} [Fintype I] [Fintype E] {a : ℕ}
    (S : E → Matrix I I ℂ) (hskew : ∀ e, (S e)ᵀ = -S e)
    (hrk : maxRank (spanSpace S) ≤ 2 * a) (z : E → ℂ) (f : Fin (2 * (a + 1)) → I) :
    pfaffianSum ((pencil S z).submatrix f f) = 0 := by
  have hsk : ((pencil S z).submatrix f f)ᵀ = -(pencil S z).submatrix f f := by
    ext i j
    have h1 : (pencil S z)ᵀ = -pencil S z := by
      simp [pencil, transpose_sum, hskew, sum_neg_distrib]
    exact congrArg (fun M : Matrix I I ℂ => M (f i) (f j)) h1
  have hmem : pencil S z ∈ spanSpace S :=
    Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  have hr : ((pencil S z).submatrix f f).rank < 2 * (a + 1) := by
    have h1 := (rank_submatrix_le_of_finite_width (pencil S z) f f).trans (rank_le_maxRank hmem)
    omega
  exact pfaffianSum_eq_zero_of_rank_lt _ hsk hr

end ProductVectorVanishing

end SecantEndpoint
