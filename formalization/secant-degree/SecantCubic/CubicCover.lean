import SecantCubic.CubicCertificate

noncomputable section

namespace SecantCubic

open Finset Equiv MvPolynomial SecantDegree
open scoped Classical ComplexConjugate

section WordsAndForms

variable {κ : CubicFormat} {D : κ.Color → ℕ} {T : Type}

private theorem evalVanishing [Fintype T] {r : ℕ} (f : CubicForm κ D T) (hf : CubicInv f)
    (b : T → Fin r) (v : Fin r → SymFactors κ D)
    (h : ∀ z, cubicDiag f (secantSum r z v) = 0) :
    cubicEval f (fun t => pureTensor (v (b t))) = 0 := by
  let V : Fin r → SymTensor κ D := fun j => pureTensor (v j)
  have he (z : Fin r → ℂ) : secantSum r z v = (fun idx => ∑ i, z i * V i idx) := rfl
  have H := cubicEval_span hf V (fun z => (congrArg (cubicDiag f) (he z).symm).trans (h z)) b
  exact (congrArg (cubicEval f) (show (fun t => pureTensor (v (b t))) = V ∘ b from rfl)).trans H

private theorem transportDot {X : Type} {i j : Fintype X} {g f : X → ℂ}
    (h : @dot X i g f = 0) : @dot X j g f = 0 := by
  rwa [Subsingleton.elim j i]

/-- A surviving cover of `T` by at most `r` blocks produces a witness in `secantSums` where
`cubicDiag f` is nonzero! -/
theorem cubic_partition_witness [Fintype T] [DecidableEq T] {r : ℕ}
    {f : CubicForm κ D T} {L : List (Finset T)}
    (hL : CubicCover univ L) (hf : CubicInv f) (hne : cubicProjections L f ≠ 0)
    (hlen : L.length ≤ r) :
    ∃ (z : Fin r → ℂ) (v : Fin r → SymFactors κ D), cubicDiag f (secantSum r z v) ≠ 0 := by
  obtain ⟨l, hl, g, hg, hne_dot⟩ := hL.certificate hne
  let b : T → Fin r := fun t => ⟨l t, lt_of_lt_of_le (hl t (mem_univ t)) hlen⟩
  apply Classical.byContradiction
  intro h
  apply hne_dot
  refine transportDot (cubic_pure_test b f g ?_ ?_)
  · intro π hπ
    exact hg π (fun _ _ _ h' => (h' (mem_univ _)).elim) (fun c t j => congrArg Fin.val (hπ c t j))
  · intro v
    exact evalVanishing f hf b v (fun z => Classical.byContradiction fun hne => h ⟨z, v, hne⟩)

/-- Singletons cover of any finset `A` by `|A|` blocks of size 1. -/
theorem singletons_cover [DecidableEq T] (A : Finset T) :
    ∃ L : List (Finset T), CubicCover A L ∧ L.length = A.card ∧ ∀ S ∈ L, S.card = 1 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨[], .nil, rfl, fun _ h => (List.not_mem_nil h).elim⟩
    · obtain ⟨L, hL, hlen, hcard⟩ := ih (A.erase a) (erase_ssubset ha)
      have hdiff : A \ {a} = A.erase a := by ext x; simp [and_comm]
      refine ⟨{a} :: L, .cons (singleton_subset_iff.mpr ha) (singleton_nonempty a) (hdiff ▸ hL),
        ?_, fun S hS => ?_⟩
      · rw [List.length_cons, hlen, card_erase_of_mem ha]
        have := card_pos.mpr ⟨a, ha⟩
        omega
      · rcases List.mem_cons.mp hS with rfl | hmem
        · exact card_singleton a
        · exact hcard S hmem

/-- Projecting by a singleton block `{t}` fixes any internally-invariant `CubicForm`. -/
theorem cubicProject_singleton [DecidableEq T] {f : CubicForm κ D T}
    (hf : CubicInv f) (t : T) : cubicProject {t} f = f := by
  funext w
  let G := (c : κ.Color) → Perm (↥({t} : Finset T) × Fin (κ.mult c))
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold cubicProject
  have hterm : ∀ π : G, f (moveCubicWord (blockPerm {t} π) w) = f w := by
    intro π
    let τ : T → (c : κ.Color) → Perm (Fin (κ.mult c)) := fun s c =>
      if s = t then
        { toFun := fun j => (π c (⟨t, mem_singleton_self t⟩, j)).2
          invFun := fun j => ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).2
          left_inv := fun j => by
            have h1 : (π c (⟨t, mem_singleton_self t⟩, j)).1 = ⟨t, mem_singleton_self t⟩ :=
              Subtype.ext (mem_singleton.mp (π c (⟨t, mem_singleton_self t⟩, j)).1.property)
            have hpair : (⟨t, mem_singleton_self t⟩, (π c (⟨t, mem_singleton_self t⟩, j)).2) =
                π c (⟨t, mem_singleton_self t⟩, j) := Prod.ext h1.symm rfl
            change ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, (π c (⟨t, mem_singleton_self t⟩, j)).2)).2 = j
            rw [hpair]; simp
          right_inv := fun j => by
            have h1 : ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).1 = ⟨t, mem_singleton_self t⟩ :=
              Subtype.ext (mem_singleton.mp ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).1.property)
            have hpair : (⟨t, mem_singleton_self t⟩, ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).2) =
                (π c)⁻¹ (⟨t, mem_singleton_self t⟩, j) := Prod.ext h1.symm rfl
            change (π c (⟨t, mem_singleton_self t⟩, ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).2)).2 = j
            rw [hpair]; simp }
      else 1
    have heq : moveCubicWord (blockPerm {t} π) w = moveCubicWord (internalPerm τ) w := by
      funext c ⟨s, j⟩
      by_cases hs : s = t
      · subst hs
        have h1 : (π c (⟨s, mem_singleton_self s⟩, j)).1 = ⟨s, mem_singleton_self s⟩ :=
          Subtype.ext (mem_singleton.mp (π c (⟨s, mem_singleton_self s⟩, j)).1.property)
        simp [moveCubicWord, blockPerm, internalPerm, τ, h1]
      · simp [moveCubicWord, blockPerm, internalPerm, τ, hs]
    rw [heq, hf.2 τ w]
  rw [sum_congr rfl fun π _ => hterm π, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

/-- Every nonzero `CubicInv` form of degree `p` survives with `p` singletons. -/
theorem cubicSurvives_self {p : ℕ} {f : CubicForm κ D (Fin p)} (hf : CubicInv f) (hne : f ≠ 0) :
    CubicSurvives f p := by
  obtain ⟨L, hL, hlen, hcards⟩ := singletons_cover (univ : Finset (Fin p))
  have hid : ∀ M : List (Finset (Fin p)), (∀ S ∈ M, S.card = 1) → cubicProjections M f = f := by
    intro M hM
    induction M with
    | nil => rfl
    | cons S M ih =>
      obtain ⟨t, rfl⟩ := card_eq_one.mp (hM S (List.mem_cons_self ..))
      change cubicProjections M (cubicProject {t} f) = f
      rw [cubicProject_singleton hf t]
      exact ih fun U hU => hM U (List.mem_cons_of_mem _ hU)
  refine ⟨L, hL, ?_, by rw [hid L hcards]; exact hne⟩
  rw [hlen, card_univ, Fintype.card_fin]

/-- Covering predicate for worst block count `W_cubic kappa p d`. -/
def CubicCovers (κ : CubicFormat) (p d r : ℕ) : Prop :=
  ∀ (D : κ.Color → ℕ), (∀ c, D c ≤ d) →
    ∀ f : CubicForm κ D (Fin p), CubicInv f → f ≠ 0 → CubicSurvives f r

private theorem cubicCovers_exist (κ : CubicFormat) (p d : ℕ) : ∃ r, CubicCovers κ p d r :=
  ⟨p, fun _ _ _ hf hn => cubicSurvives_self hf hn⟩

/-- Worst least number of blocks `W_kappa(p, d)` over all dimensions `<= d` and nonzero degree-`p`
forms in format `kappa` (Section 1). -/
def W_cubic (κ : CubicFormat) (p d : ℕ) : ℕ :=
  Nat.find (cubicCovers_exist κ p d)

theorem W_cubic_spec (κ : CubicFormat) (p d : ℕ) : CubicCovers κ p d (W_cubic κ p d) :=
  Nat.find_spec (cubicCovers_exist κ p d)

theorem W_cubic_le {κ : CubicFormat} {p d r : ℕ} (h : CubicCovers κ p d r) :
    W_cubic κ p d ≤ r :=
  Nat.find_min' (cubicCovers_exist κ p d) h

theorem W_cubic_zero (κ : CubicFormat) (d : ℕ) : W_cubic κ 0 d = 0 :=
  Nat.eq_zero_of_le_zero (W_cubic_le fun _ _ _ hf hn => cubicSurvives_self hf hn)

theorem W_cubic_le_p (κ : CubicFormat) (p d : ℕ) : W_cubic κ p d ≤ p :=
  W_cubic_le fun _ _ _ hf hn => cubicSurvives_self hf hn

/-- `W_cubic kappa p d <= r` implies no nonzero degree-`p` equation vanishes on `sigma_r`. -/
theorem W_cubic_no_equation {κ : CubicFormat} {D : κ.Color → ℕ} {d r p : ℕ}
    (hD : ∀ c, D c ≤ d) (hr : W_cubic κ p d ≤ r) :
    CubicNoEquation κ D r p := by
  intro P hP
  obtain ⟨f, hf, he⟩ := cubic_polarization P hP.1
  by_cases hn : f = 0
  · apply MvPolynomial.funext
    intro x
    rw [← he, hn]
    simp [cubicDiag]
  obtain ⟨L, hL, hc, hne⟩ := W_cubic_spec κ p d D hD f hf hn
  obtain ⟨z, v, hv⟩ := cubic_partition_witness hL hf hne (hc.trans hr)
  exact (hv ((he _).trans ((cubicEquation_closure_iff P).mp hP.2 z v))).elim

/-- Singletons bound: `alpha_r >= r + 1` in all three cubic formats (`NoEquation` for `p <= r`). -/
theorem cubic_elementary (κ : CubicFormat) (D : κ.Color → ℕ) {r p : ℕ} (hp : p ≤ r) :
    CubicNoEquation κ D r p := by
  let d := ∑ c : κ.Color, D c
  have hD : ∀ c, D c ≤ d := fun c => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
  exact W_cubic_no_equation hD ((W_cubic_le_p κ p d).trans hp)

end WordsAndForms

end SecantCubic
