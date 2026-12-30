import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Choose.Multinomial

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder

/-!
# Section 1 Bargmann-Fock Gaussian algebra (Eq. 3) and Wick fourth-moment bound (Eq. 2)

Unconditional formalization of the algebraic Gaussian inequalities of Section 1:
1. Symmetric-tensor / Bargmann-Fock squared Gaussian norm `gaussNormSq F = d! * sum |F v|^2`,
   equivalence to the monomial Bargmann-Fock norm `sum |c_alpha|^2 * prod (alpha_v)!`.
2. Exact permutation-exchange decomposition of `gaussNormSq (symMul F G)` into sums of squared
   moduli, yielding simultaneously:
   - Lower bound (Eq. 3, part 1): `gaussNormSq F * gaussNormSq G <= gaussNormSq (symMul F G)`.
   - General binomial upper bound: `gaussNormSq (symMul F G) <= choose(d + e, d) * gaussNormSq F * gaussNormSq G`.
   - Degree-linear energy bound (Eq. 3, part 2):
     `sum_{i,j} gaussNormSq (symMul F (entryTensor T i j)) <= (d + 1) * t * gaussNormSq F`.
   - `2l`-th Frobenius moment bound: `frobMoment T l <= l! * t^l`.
3. Wick fourth-moment identity and bound (Eq. 2):
   - `wickFourth T = tr (D^2) + tr (E^2)` unconditionally for any rectangular matrix pencil.
   - `0 <= D <= I` and `0 <= E <= I` imply `(wickFourth T).re <= 2 * t`.
   - Deterministic singular-tail Cauchy-Schwarz bound and expectation tail inequality
     `t <= sqrt (2 * j * t) + e_j <= t / 2 + j + e_j`.
-/

section BargmannFock
variable {V : Type*} [Fintype V]

/-- Symmetry predicate for a degree-`d` tensor on `V`. -/
def IsSym {d : ℕ} (F : (Fin d → V) → ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin d), ∀ v, F (v ∘ σ) = F v

/-- Bargmann-Fock squared Gaussian norm `d! * sum_{v : Fin d -> V} |F v|^2`. -/
def gaussNormSq {d : ℕ} (F : (Fin d → V) → ℂ) : ℝ :=
  (d.factorial : ℝ) * ∑ v : Fin d → V, ‖F v‖ ^ 2

lemma gaussNormSq_nonneg {d : ℕ} (F : (Fin d → V) → ℂ) : 0 ≤ gaussNormSq F := by
  unfold gaussNormSq
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Unsymmetrized tensor product `F ⊗ G` on `Fin (d + e) -> V`. -/
def rawTensor {d e : ℕ} (F : (Fin d → V) → ℂ) (G : (Fin e → V) → ℂ)
    (w : Fin (d + e) → V) : ℂ :=
  F (fun i => w (finSumFinEquiv (Sum.inl i))) * G (fun j => w (finSumFinEquiv (Sum.inr j)))

/-- Symmetrized tensor product `F ⊙ G` (representing polynomial multiplication `f * g`). -/
def symMul {d e : ℕ} (F : (Fin d → V) → ℂ) (G : (Fin e → V) → ℂ)
    (w : Fin (d + e) → V) : ℂ :=
  (((d + e).factorial : ℕ) : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin (d + e)), rawTensor F G (w ∘ σ)

lemma symMul_isSym {d e : ℕ} (F : (Fin d → V) → ℂ) (G : (Fin e → V) → ℂ) :
    IsSym (symMul F G) := by
  intro τ w
  unfold symMul
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

/-- Complex permutation-overlap term for a single permutation `σ ∈ S_{d+e}`. -/
def permOverlap {d e : ℕ} (F : (Fin d → V) → ℂ) (G : (Fin e → V) → ℂ)
    (σ : Equiv.Perm (Fin (d + e))) : ℂ :=
  ∑ w : Fin (d + e) → V, star (rawTensor F G w) * rawTensor F G (w ∘ σ)

/-- Expansion of `gaussNormSq (symMul F G)` as the sum of permutation overlaps. -/
lemma gaussNormSq_symMul_eq_sum_overlap {d e : ℕ}
    (F : (Fin d → V) → ℂ) (G : (Fin e → V) → ℂ) :
    (gaussNormSq (symMul F G) : ℂ) = ∑ σ : Equiv.Perm (Fin (d + e)), permOverlap F G σ := by
  have hfac_ne : (((d + e).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnorm : (gaussNormSq (symMul F G) : ℂ) =
      (((d + e).factorial : ℕ) : ℂ) * ∑ w : Fin (d + e) → V,
        star (symMul F G w) * symMul F G w := by
    unfold gaussNormSq
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hnorm]
  have hsym_step : ∑ w : Fin (d + e) → V, star (symMul F G w) * symMul F G w =
      ∑ w : Fin (d + e) → V, star (rawTensor F G w) * symMul F G w := by
    have hexp : ∀ w, star (symMul F G w) * symMul F G w =
        (((d + e).factorial : ℕ) : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (d + e)), star (rawTensor F G (w ∘ σ)) * symMul F G w := by
      intro w
      conv_lhs => rw [show symMul F G w =
        (((d + e).factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (d + e)), rawTensor F G (w ∘ σ) from rfl]
      rw [star_mul', star_inv₀, star_natCast, star_sum, mul_assoc, Finset.sum_mul]
      rfl
    simp_rw [hexp, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hconst : ∀ σ : Equiv.Perm (Fin (d + e)),
        ∑ w : Fin (d + e) → V, star (rawTensor F G (w ∘ σ)) * symMul F G w =
          ∑ w : Fin (d + e) → V, star (rawTensor F G w) * symMul F G w := by
      intro σ
      let eW : (Fin (d + e) → V) ≃ (Fin (d + e) → V) :=
        { toFun := fun w => w ∘ σ
          invFun := fun w => w ∘ σ.symm
          left_inv := fun w => by funext k; simp
          right_inv := fun w => by funext k; simp }
      refine Fintype.sum_equiv eW _ _ fun w => ?_
      change star (rawTensor F G (w ∘ σ)) * symMul F G w =
        star (rawTensor F G (w ∘ σ)) * symMul F G (w ∘ σ)
      rw [symMul_isSym F G σ w]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  rw [hsym_step]
  have hfinal : ∑ w : Fin (d + e) → V, star (rawTensor F G w) * symMul F G w =
      (((d + e).factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (d + e)), permOverlap F G σ := by
    unfold symMul permOverlap
    have hpt : ∀ w, star (rawTensor F G w) *
        ((((d + e).factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (d + e)), rawTensor F G (w ∘ σ)) =
        (((d + e).factorial : ℕ) : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (d + e)), star (rawTensor F G w) * rawTensor F G (w ∘ σ) := by
      intro w
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hfinal, ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul]

set_option maxHeartbeats 600000 in
/-- Exact positivity and Cauchy-Schwarz upper bound for every single permutation overlap `σ`:
`0 <= (permOverlap F G σ).re <= (sum |F|^2) * (sum |G|^2)`, with `(permOverlap F G σ).im = 0`. -/
lemma permOverlap_bounds {d e : ℕ} {F : (Fin d → V) → ℂ} {G : (Fin e → V) → ℂ}
    (hF : IsSym F) (hG : IsSym G) (σ : Equiv.Perm (Fin (d + e))) :
    ∃ r : ℝ, permOverlap F G σ = (r : ℂ) ∧ 0 ≤ r ∧
      r ≤ (∑ u : Fin d → V, ‖F u‖ ^ 2) * (∑ v : Fin e → V, ‖G v‖ ^ 2) := by
  let inL (k : Fin (d + e)) : Prop := k.val < d
  let A : Finset (Fin (d + e)) := Finset.univ.filter fun k => inL k ∧ inL (σ⁻¹ k)
  let X : Finset (Fin (d + e)) := Finset.univ.filter fun k => inL k ∧ ¬ inL (σ⁻¹ k)
  let Y : Finset (Fin (d + e)) := Finset.univ.filter fun k => ¬ inL k ∧ inL (σ⁻¹ k)
  let B : Finset (Fin (d + e)) := Finset.univ.filter fun k => ¬ inL k ∧ ¬ inL (σ⁻¹ k)
  -- Cardinality match X.card = Y.card
  have hAX_card : A.card + X.card = d := by
    have hdisj : Disjoint A X := by
      rw [Finset.disjoint_left]; intro k hkA hkX
      exact (Finset.mem_filter.mp hkX).2.2 (Finset.mem_filter.mp hkA).2.2
    have hunion : A ∪ X = Finset.univ.filter inL := by
      ext k; simp only [A, X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbi : (Finset.univ.filter inL).card = Fintype.card (Fin d) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin d))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩, by simp [inL], rfl⟩)
    simpa using hbi
  have hAY_card : A.card + Y.card = d := by
    have hdisj : Disjoint A Y := by
      rw [Finset.disjoint_left]; intro k hkA hkY
      exact (Finset.mem_filter.mp hkY).2.1 (Finset.mem_filter.mp hkA).2.1
    have hunion : A ∪ Y = Finset.univ.filter (fun k => inL (σ⁻¹ k)) := by
      ext k; simp only [A, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbi : (Finset.univ.filter (fun k => inL (σ⁻¹ k))).card = (Finset.univ.filter inL).card :=
      Finset.card_bij (fun k _ => σ⁻¹ k)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun k₁ _ k₂ _ h => σ⁻¹.injective h)
        (fun j hj => ⟨σ j, by simpa using hj, by simp⟩)
    rw [hbi]
    have hbi2 : (Finset.univ.filter inL).card = Fintype.card (Fin d) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin d))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩, by simp [inL], rfl⟩)
    simpa using hbi2
  have hXY_card : Fintype.card X = Fintype.card Y := by
    simp only [Fintype.card_coe]; omega
  let φ : X ≃ Y := Fintype.equivOfCardEq hXY_card
  -- Equivalences splitting Fin d ≃ A ⊕ X and Fin e ≃ B ⊕ Y
  let hL_eq : (A : Type _) ⊕ (X : Type _) ≃ Fin d :=
    Equiv.ofBijective (Sum.elim
      (fun a : A => (⟨a.val.val, (Finset.mem_filter.mp a.property).2.1⟩ : Fin d))
      (fun x : X => (⟨x.val.val, (Finset.mem_filter.mp x.property).2.1⟩ : Fin d))) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [hAX_card]⟩
      rintro (a₁ | x₁) (a₂ | x₂) h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
      · exfalso
        have heq : a₁.val = x₂.val := Fin.ext (by simpa using congrArg Fin.val h)
        have ha := (Finset.mem_filter.mp a₁.property).2.2
        have hx := (Finset.mem_filter.mp x₂.property).2.2
        rw [heq] at ha; exact hx ha
      · exfalso
        have heq : x₁.val = a₂.val := Fin.ext (by simpa using congrArg Fin.val h)
        have ha := (Finset.mem_filter.mp a₂.property).2.2
        have hx := (Finset.mem_filter.mp x₁.property).2.2
        rw [heq] at hx; exact hx ha
      · exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))))
  have hBY_card : B.card + Y.card = e := by
    have hdisj : Disjoint B Y := by
      rw [Finset.disjoint_left]; intro k hkB hkY
      exact (Finset.mem_filter.mp hkB).2.2 (Finset.mem_filter.mp hkY).2.2
    have hunion : B ∪ Y = Finset.univ.filter (fun k => ¬ inL k) := by
      ext k; simp only [B, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbi : (Finset.univ.filter (fun k => ¬ inL k)).card = Fintype.card (Fin e) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun k hk => (⟨k.val - d, by
          have := (Finset.mem_filter.mp hk).2; simp only [inL, not_lt] at this; omega⟩ : Fin e))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h => by
          have h1 := (Finset.mem_filter.mp hk₁).2; simp only [inL, not_lt] at h1
          have h2 := (Finset.mem_filter.mp hk₂).2; simp only [inL, not_lt] at h2
          have hv : k₁.val - d = k₂.val - d := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨d + j.val, by omega⟩, by simp [inL], by ext; simp⟩)
    simpa using hbi
  let hR_eq : (B : Type _) ⊕ (Y : Type _) ≃ Fin e :=
    Equiv.ofBijective (Sum.elim
      (fun b : B => (⟨b.val.val - d, by
        have := (Finset.mem_filter.mp b.property).2.1; simp only [inL, not_lt] at this; omega⟩ : Fin e))
      (fun y : Y => (⟨y.val.val - d, by
        have := (Finset.mem_filter.mp y.property).2.1; simp only [inL, not_lt] at this; omega⟩ : Fin e))) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [hBY_card]⟩
      rintro (b₁ | y₁) (b₂ | y₂) h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      · have h1 := (Finset.mem_filter.mp b₁.property).2.1; simp only [inL, not_lt] at h1
        have h2 := (Finset.mem_filter.mp b₂.property).2.1; simp only [inL, not_lt] at h2
        have hv : b₁.val.val - d = b₂.val.val - d := by simpa using congrArg Fin.val h
        exact congrArg Sum.inl (Subtype.ext (Fin.ext (by omega)))
      · exfalso
        have h1 := (Finset.mem_filter.mp b₁.property).2.1; simp only [inL, not_lt] at h1
        have h2 := (Finset.mem_filter.mp y₂.property).2.1; simp only [inL, not_lt] at h2
        have hv : b₁.val.val - d = y₂.val.val - d := by simpa using congrArg Fin.val h
        have heq : b₁.val = y₂.val := Fin.ext (by omega)
        have hb := (Finset.mem_filter.mp b₁.property).2.2
        have hy := (Finset.mem_filter.mp y₂.property).2.2
        rw [heq] at hb; exact hb hy
      · exfalso
        have h1 := (Finset.mem_filter.mp y₁.property).2.1; simp only [inL, not_lt] at h1
        have h2 := (Finset.mem_filter.mp b₂.property).2.1; simp only [inL, not_lt] at h2
        have hv : y₁.val.val - d = b₂.val.val - d := by simpa using congrArg Fin.val h
        have heq : y₁.val = b₂.val := Fin.ext (by omega)
        have hb := (Finset.mem_filter.mp b₂.property).2.2
        have hy := (Finset.mem_filter.mp y₁.property).2.2
        rw [heq] at hy; exact hb hy
      · have h1 := (Finset.mem_filter.mp y₁.property).2.1; simp only [inL, not_lt] at h1
        have h2 := (Finset.mem_filter.mp y₂.property).2.1; simp only [inL, not_lt] at h2
        have hv : y₁.val.val - d = y₂.val.val - d := by simpa using congrArg Fin.val h
        exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega))))
  -- Also bijections for the σ-shifted domains: A ⊕ Y ≃ Fin d and B ⊕ X ≃ Fin e
  let hL'_eq : (A : Type _) ⊕ (Y : Type _) ≃ Fin d :=
    Equiv.ofBijective (Sum.elim
      (fun a : A => (⟨(σ⁻¹ a.val).val, (Finset.mem_filter.mp a.property).2.2⟩ : Fin d))
      (fun y : Y => (⟨(σ⁻¹ y.val).val, (Finset.mem_filter.mp y.property).2.2⟩ : Fin d))) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [hAY_card]⟩
      rintro (a₁ | y₁) (a₂ | y₂) h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Subtype.ext (σ⁻¹.injective (Fin.ext (by simpa using congrArg Fin.val h))))
      · exfalso
        have heq : a₁.val = y₂.val := σ⁻¹.injective (Fin.ext (by simpa using congrArg Fin.val h))
        have ha := (Finset.mem_filter.mp a₁.property).2.1
        have hy := (Finset.mem_filter.mp y₂.property).2.1
        rw [heq] at ha; exact hy ha
      · exfalso
        have heq : y₁.val = a₂.val := σ⁻¹.injective (Fin.ext (by simpa using congrArg Fin.val h))
        have ha := (Finset.mem_filter.mp a₂.property).2.1
        have hy := (Finset.mem_filter.mp y₁.property).2.1
        rw [heq] at hy; exact hy ha
      · exact congrArg Sum.inr (Subtype.ext (σ⁻¹.injective (Fin.ext (by simpa using congrArg Fin.val h)))))
  have hBX_card : B.card + X.card = e := by
    have : X.card = Y.card := by simpa using hXY_card
    omega
  let hR'_eq : (B : Type _) ⊕ (X : Type _) ≃ Fin e :=
    Equiv.ofBijective (Sum.elim
      (fun b : B => (⟨(σ⁻¹ b.val).val - d, by
        have := (Finset.mem_filter.mp b.property).2.2; simp only [inL, not_lt] at this; omega⟩ : Fin e))
      (fun x : X => (⟨(σ⁻¹ x.val).val - d, by
        have := (Finset.mem_filter.mp x.property).2.2; simp only [inL, not_lt] at this; omega⟩ : Fin e))) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [hBX_card]⟩
      rintro (b₁ | x₁) (b₂ | x₂) h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      · have h1 := (Finset.mem_filter.mp b₁.property).2.2; simp only [inL, not_lt] at h1
        have h2 := (Finset.mem_filter.mp b₂.property).2.2; simp only [inL, not_lt] at h2
        have hv : (σ⁻¹ b₁.val).val - d = (σ⁻¹ b₂.val).val - d := by simpa using congrArg Fin.val h
        exact congrArg Sum.inl (Subtype.ext (σ⁻¹.injective (Fin.ext (by omega))))
      · exfalso
        have h1 := (Finset.mem_filter.mp b₁.property).2.2; simp only [inL, not_lt] at h1
        have h2 := (Finset.mem_filter.mp x₂.property).2.2; simp only [inL, not_lt] at h2
        have hv : (σ⁻¹ b₁.val).val - d = (σ⁻¹ x₂.val).val - d := by simpa using congrArg Fin.val h
        have heq : b₁.val = x₂.val := σ⁻¹.injective (Fin.ext (by omega))
        have hb := (Finset.mem_filter.mp b₁.property).2.1
        have hx := (Finset.mem_filter.mp x₂.property).2.1
        rw [heq] at hb; exact hb hx
      · exfalso
        have h1 := (Finset.mem_filter.mp x₁.property).2.2; simp only [inL, not_lt] at h1
        have h2 := (Finset.mem_filter.mp b₂.property).2.2; simp only [inL, not_lt] at h2
        have hv : (σ⁻¹ x₁.val).val - d = (σ⁻¹ b₂.val).val - d := by simpa using congrArg Fin.val h
        have heq : x₁.val = b₂.val := σ⁻¹.injective (Fin.ext (by omega))
        have hb := (Finset.mem_filter.mp b₂.property).2.1
        have hx := (Finset.mem_filter.mp x₁.property).2.1
        rw [heq] at hx; exact hb hx
      · have h1 := (Finset.mem_filter.mp x₁.property).2.2; simp only [inL, not_lt] at h1
        have h2 := (Finset.mem_filter.mp x₂.property).2.2; simp only [inL, not_lt] at h2
        have hv : (σ⁻¹ x₁.val).val - d = (σ⁻¹ x₂.val).val - d := by simpa using congrArg Fin.val h
        exact congrArg Sum.inr (Subtype.ext (σ⁻¹.injective (Fin.ext (by omega)))))
  -- Reindex Fin (d + e) ≃ (A ⊕ X) ⊕ (B ⊕ Y)
  let eDom : ((A : Type _) ⊕ (X : Type _)) ⊕ ((B : Type _) ⊕ (Y : Type _)) ≃ Fin (d + e) :=
    (Equiv.sumCongr hL_eq hR_eq).trans finSumFinEquiv
  -- Canonical symmetric tensor evaluations F̃ and G̃ on (A → V, X → V) and (B → V, X → V)
  let Ft (wA : A → V) (wX : X → V) : ℂ := F (Sum.elim wA wX ∘ hL_eq.symm)
  let Gt (wB : B → V) (wX : X → V) : ℂ := G (Sum.elim wB (wX ∘ φ.symm) ∘ hR_eq.symm)
  -- Express w_L, (w ∘ σ)_L, w_R, (w ∘ σ)_R in terms of Ft and Gt
  have hEval : ∀ w : Fin (d + e) → V,
      let wA : A → V := fun a => w a.val
      let wB : B → V := fun b => w b.val
      let wX : X → V := fun x => w x.val
      let wY : X → V := fun x => w (φ x).val
      rawTensor F G w = Ft wA wX * Gt wB wY ∧
      rawTensor F G (w ∘ σ) = Ft wA wY * Gt wB wX := by
    intro w wA wB wX wY
    have hL_val : (fun i : Fin d => w (finSumFinEquiv (Sum.inl i))) =
        Sum.elim wA wX ∘ hL_eq.symm := by
      funext i
      rcases h : hL_eq.symm i with a | x
      · have hi : hL_eq (Sum.inl a) = i := by rw [← h]; simp
        have hval : (finSumFinEquiv (Sum.inl i) : Fin (d + e)) = a.val := by
          ext; simp [← hi, hL_eq]
        simp [Function.comp_apply, h, wA, hval]
      · have hi : hL_eq (Sum.inr x) = i := by rw [← h]; simp
        have hval : (finSumFinEquiv (Sum.inl i) : Fin (d + e)) = x.val := by
          ext; simp [← hi, hL_eq]
        simp [Function.comp_apply, h, wX, hval]
    have hR_val : (fun j : Fin e => w (finSumFinEquiv (Sum.inr j))) =
        Sum.elim wB (wY ∘ φ.symm) ∘ hR_eq.symm := by
      funext j
      rcases h : hR_eq.symm j with b | y
      · have hj : hR_eq (Sum.inl b) = j := by rw [← h]; simp
        have hval : (finSumFinEquiv (Sum.inr j) : Fin (d + e)) = b.val := by
          ext
          have hb := (Finset.mem_filter.mp b.property).2.1
          simp only [inL, not_lt] at hb
          simp only [← hj, hR_eq, Equiv.ofBijective_apply, Sum.elim_inl,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
          omega
        simp [Function.comp_apply, h, wB, hval]
      · have hj : hR_eq (Sum.inr y) = j := by rw [← h]; simp
        have hval : (finSumFinEquiv (Sum.inr j) : Fin (d + e)) = y.val := by
          ext
          have hy := (Finset.mem_filter.mp y.property).2.1
          simp only [inL, not_lt] at hy
          simp only [← hj, hR_eq, Equiv.ofBijective_apply, Sum.elim_inr,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
          omega
        simp [Function.comp_apply, h, wY, hval]
    -- Shifted sides using IsSym F and IsSym G
    let πL : Equiv.Perm (Fin d) :=
      hL'_eq.symm.trans ((Equiv.sumCongr (Equiv.refl A) φ.symm).trans hL_eq)
    have hL'_val : (fun i : Fin d => w (σ (finSumFinEquiv (Sum.inl i)))) =
        (Sum.elim wA wY ∘ hL_eq.symm) ∘ πL := by
      funext i
      rcases h : hL'_eq.symm i with a | y
      · have hi : hL'_eq (Sum.inl a) = i := by rw [← h]; simp
        have hσ : σ (finSumFinEquiv (Sum.inl i)) = a.val := by
          apply σ⁻¹.injective
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          ext
          simp [← hi, hL'_eq, Equiv.Perm.inv_def]
        rw [hσ]
        simp [πL, Function.comp_apply, h, wA]
      · have hi : hL'_eq (Sum.inr y) = i := by rw [← h]; simp
        have hσ : σ (finSumFinEquiv (Sum.inl i)) = y.val := by
          apply σ⁻¹.injective
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          ext
          simp [← hi, hL'_eq, Equiv.Perm.inv_def]
        rw [hσ]
        simp [πL, Function.comp_apply, h, wY]
    let πR : Equiv.Perm (Fin e) :=
      hR'_eq.symm.trans ((Equiv.sumCongr (Equiv.refl B) φ).trans hR_eq)
    have hR'_val : (fun j : Fin e => w (σ (finSumFinEquiv (Sum.inr j)))) =
        (Sum.elim wB (wX ∘ φ.symm) ∘ hR_eq.symm) ∘ πR := by
      funext j
      rcases h : hR'_eq.symm j with b | x
      · have hj : hR'_eq (Sum.inl b) = j := by rw [← h]; simp
        have hσ : σ (finSumFinEquiv (Sum.inr j)) = b.val := by
          apply σ⁻¹.injective
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          ext
          have hb := (Finset.mem_filter.mp b.property).2.2
          simp only [inL, not_lt, Equiv.Perm.inv_def] at hb
          have hjval : j.val = (σ.symm b.val).val - d := by
            simp [← hj, hR'_eq, Equiv.Perm.inv_def]
          simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, hjval]
          omega
        rw [hσ]
        simp [πR, Function.comp_apply, h, wB]
      · have hj : hR'_eq (Sum.inr x) = j := by rw [← h]; simp
        have hσ : σ (finSumFinEquiv (Sum.inr j)) = x.val := by
          apply σ⁻¹.injective
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          ext
          have hx := (Finset.mem_filter.mp x.property).2.2
          simp only [inL, not_lt, Equiv.Perm.inv_def] at hx
          have hjval : j.val = (σ.symm x.val).val - d := by
            simp [← hj, hR'_eq, Equiv.Perm.inv_def]
          simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, hjval]
          omega
        rw [hσ]
        simp [πR, Function.comp_apply, h, wX]
    constructor
    · unfold rawTensor Ft Gt
      rw [hL_val, hR_val]
    · unfold rawTensor Ft Gt
      change F (fun i => w (σ (finSumFinEquiv (Sum.inl i)))) *
          G (fun j => w (σ (finSumFinEquiv (Sum.inr j)))) = _
      rw [hL'_val, hR'_val, hF πL, hG πR]
  -- Bijection (Fin (d + e) -> V) ≃ ((A -> V) × (B -> V) × (X -> V) × (X -> V))
  let eFn : (Fin (d + e) → V) ≃ ((A → V) × (B → V) × (X → V) × (X → V)) :=
    { toFun := fun w => (fun a => w a.val, fun b => w b.val, fun x => w x.val, fun x => w (φ x).val)
      invFun := fun ⟨wA, wB, wX, wY⟩ =>
        (Sum.elim (Sum.elim wA wX) (Sum.elim wB (wY ∘ φ.symm))) ∘ eDom.symm
      left_inv := by
        intro w
        funext k
        simp only [Function.comp_apply]
        rcases h : eDom.symm k with (a | x) | (b | y)
        · have hk : eDom (Sum.inl (Sum.inl a)) = k := by rw [← h]; simp
          have hval : a.val = k := by
            ext; simp [← hk, eDom, hL_eq]
          simp [hval]
        · have hk : eDom (Sum.inl (Sum.inr x)) = k := by rw [← h]; simp
          have hval : x.val = k := by
            ext; simp [← hk, eDom, hL_eq]
          simp [hval]
        · have hk : eDom (Sum.inr (Sum.inl b)) = k := by rw [← h]; simp
          have hval : b.val = k := by
            ext
            have hb := (Finset.mem_filter.mp b.property).2.1; simp only [inL, not_lt] at hb
            simp only [← hk, eDom, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
              hR_eq, Equiv.ofBijective_apply, Sum.elim_inl, finSumFinEquiv_apply_right,
              Fin.val_natAdd]
            omega
          simp [hval]
        · have hk : eDom (Sum.inr (Sum.inr y)) = k := by rw [← h]; simp
          have hval : y.val = k := by
            ext
            have hy := (Finset.mem_filter.mp y.property).2.1; simp only [inL, not_lt] at hy
            simp only [← hk, eDom, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
              hR_eq, Equiv.ofBijective_apply, Sum.elim_inr, finSumFinEquiv_apply_right,
              Fin.val_natAdd]
            omega
          simp [hval]
      right_inv := by
        rintro ⟨wA, wB, wX, wY⟩
        ext k
        · have hk : eDom (Sum.inl (Sum.inl k)) = k.val := by ext; simp [eDom, hL_eq]
          simp [← hk]
        · have hk : eDom (Sum.inr (Sum.inl k)) = k.val := by
            ext
            have hb := (Finset.mem_filter.mp k.property).2.1; simp only [inL, not_lt] at hb
            simp only [eDom, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hR_eq,
              Equiv.ofBijective_apply, Sum.elim_inl, finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          simp [← hk]
        · have hk : eDom (Sum.inl (Sum.inr k)) = k.val := by ext; simp [eDom, hL_eq]
          simp [← hk]
        · have hk : eDom (Sum.inr (Sum.inr (φ k))) = (φ k).val := by
            ext
            have hy := (Finset.mem_filter.mp (φ k).property).2.1; simp only [inL, not_lt] at hy
            simp only [eDom, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hR_eq,
              Equiv.ofBijective_apply, Sum.elim_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          simp [← hk] }
  -- Rewrite permOverlap using eFn
  have hoverlap : permOverlap F G σ =
      ((∑ wA : A → V, ∑ wB : B → V, ‖∑ wX : X → V, star (Ft wA wX) * Gt wB wX‖ ^ 2 : ℝ) : ℂ) := by
    unfold permOverlap
    have hstep1 : ∑ w : Fin (d + e) → V, star (rawTensor F G w) * rawTensor F G (w ∘ σ) =
        ∑ p : (A → V) × (B → V) × (X → V) × (X → V),
          (star (Ft p.1 p.2.2.1) * Gt p.2.1 p.2.2.1) *
            (Ft p.1 p.2.2.2 * star (Gt p.2.1 p.2.2.2)) := by
      refine Fintype.sum_equiv eFn _ _ fun w => ?_
      obtain ⟨h1, h2⟩ := hEval w
      rw [h1, h2, star_mul']
      simp only [eFn, Equiv.coe_fn_mk]
      ring
    rw [hstep1, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun wA _ => Finset.sum_congr rfl fun wB _ => ?_
    have hfact : ∑ wX : X → V, ∑ wY : X → V,
        (star (Ft wA wX) * Gt wB wX) * (Ft wA wY * star (Gt wB wY)) =
        (∑ wX : X → V, star (Ft wA wX) * Gt wB wX) *
          star (∑ wY : X → V, star (Ft wA wY) * Gt wB wY) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun wX _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun wY _ => ?_
      rw [star_mul', star_star]
    rw [hfact, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_pow _ 2
  -- Now prove the Cauchy-Schwarz upper bound on the real sum
  refine ⟨∑ wA : A → V, ∑ wB : B → V, ‖∑ wX : X → V, star (Ft wA wX) * Gt wB wX‖ ^ 2,
    hoverlap, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  have hcs_pt : ∀ wA wB,
      ‖∑ wX : X → V, star (Ft wA wX) * Gt wB wX‖ ^ 2 ≤
        (∑ wX : X → V, ‖Ft wA wX‖ ^ 2) * (∑ wX : X → V, ‖Gt wB wX‖ ^ 2) := by
    intro wA wB
    have h1 : ‖∑ wX : X → V, star (Ft wA wX) * Gt wB wX‖ ≤
        ∑ wX : X → V, ‖Ft wA wX‖ * ‖Gt wB wX‖ := by
      calc
        ‖∑ wX : X → V, star (Ft wA wX) * Gt wB wX‖
            ≤ ∑ wX : X → V, ‖star (Ft wA wX) * Gt wB wX‖ := norm_sum_le _ _
        _ = ∑ wX : X → V, ‖Ft wA wX‖ * ‖Gt wB wX‖ := by
          refine Finset.sum_congr rfl fun wX _ => by rw [norm_mul, norm_star]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun wX : X → V => ‖Ft wA wX‖) (fun wX : X → V => ‖Gt wB wX‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq
  have hFt_sum : ∑ wA : A → V, ∑ wX : X → V, ‖Ft wA wX‖ ^ 2 = ∑ u : Fin d → V, ‖F u‖ ^ 2 := by
    let eU : ((A → V) × (X → V)) ≃ (Fin d → V) :=
      { toFun := fun p => Sum.elim p.1 p.2 ∘ hL_eq.symm
        invFun := fun u => (fun a => u (hL_eq (Sum.inl a)), fun x => u (hL_eq (Sum.inr x)))
        left_inv := fun ⟨wA, wX⟩ => Prod.ext (funext fun a => by simp) (funext fun x => by simp)
        right_inv := fun u => by
          funext i
          rcases h : hL_eq.symm i with a | x <;>
            simp [Function.comp_apply, h, ← (Equiv.symm_apply_eq hL_eq).mp h] }
    rw [← Fintype.sum_prod_type (fun p : (A → V) × (X → V) => ‖Ft p.1 p.2‖ ^ 2)]
    exact Fintype.sum_equiv eU _ _ fun p => by simp only [Ft, eU, Equiv.coe_fn_mk]
  have hGt_sum : ∑ wB : B → V, ∑ wX : X → V, ‖Gt wB wX‖ ^ 2 = ∑ v : Fin e → V, ‖G v‖ ^ 2 := by
    let eV : ((B → V) × (X → V)) ≃ (Fin e → V) :=
      { toFun := fun p => Sum.elim p.1 (p.2 ∘ φ.symm) ∘ hR_eq.symm
        invFun := fun v => (fun b => v (hR_eq (Sum.inl b)), fun x => v (hR_eq (Sum.inr (φ x))))
        left_inv := fun ⟨wB, wX⟩ => Prod.ext (funext fun b => by simp) (funext fun x => by simp)
        right_inv := fun v => by
          funext j
          rcases h : hR_eq.symm j with b | y <;>
            simp [Function.comp_apply, h, ← (Equiv.symm_apply_eq hR_eq).mp h] }
    rw [← Fintype.sum_prod_type (fun p : (B → V) × (X → V) => ‖Gt p.1 p.2‖ ^ 2)]
    exact Fintype.sum_equiv eV _ _ fun p => by simp only [Gt, eV, Equiv.coe_fn_mk]
  calc
    ∑ wA : A → V, ∑ wB : B → V, ‖∑ wX : X → V, star (Ft wA wX) * Gt wB wX‖ ^ 2
        ≤ ∑ wA : A → V, ∑ wB : B → V,
            (∑ wX : X → V, ‖Ft wA wX‖ ^ 2) * (∑ wX : X → V, ‖Gt wB wX‖ ^ 2) :=
      Finset.sum_le_sum fun wA _ => Finset.sum_le_sum fun wB _ => hcs_pt wA wB
    _ = (∑ wA : A → V, ∑ wX : X → V, ‖Ft wA wX‖ ^ 2) *
          (∑ wB : B → V, ∑ wX : X → V, ‖Gt wB wX‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun wA _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ u : Fin d → V, ‖F u‖ ^ 2) * (∑ v : Fin e → V, ‖G v‖ ^ 2) := by
      rw [hFt_sum, hGt_sum]

/-- Block-preserving permutations contribute exact product of squared norms. -/
lemma permOverlap_block_preserving {d e : ℕ} {F : (Fin d → V) → ℂ} {G : (Fin e → V) → ℂ}
    (hF : IsSym F) (hG : IsSym G) (σL : Equiv.Perm (Fin d)) (σR : Equiv.Perm (Fin e)) :
    let σ : Equiv.Perm (Fin (d + e)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr σL σR).trans finSumFinEquiv)
    permOverlap F G σ =
      (((∑ u : Fin d → V, ‖F u‖ ^ 2) * (∑ v : Fin e → V, ‖G v‖ ^ 2) : ℝ) : ℂ) := by
  intro σ
  unfold permOverlap
  have hraw : ∀ w : Fin (d + e) → V, rawTensor F G (w ∘ σ) = rawTensor F G w := by
    intro w
    unfold rawTensor
    have h1 : (fun i : Fin d => w (σ (finSumFinEquiv (Sum.inl i)))) =
        (fun i : Fin d => w (finSumFinEquiv (Sum.inl i))) ∘ σL := by
      funext i; simp [σ]
    have h2 : (fun j : Fin e => w (σ (finSumFinEquiv (Sum.inr j)))) =
        (fun j : Fin e => w (finSumFinEquiv (Sum.inr j))) ∘ σR := by
      funext j; simp [σ]
    change F (fun i => w (σ (finSumFinEquiv (Sum.inl i)))) *
        G (fun j => w (σ (finSumFinEquiv (Sum.inr j)))) = _
    rw [h1, h2, hF σL, hG σR]
  simp_rw [hraw]
  let eW : (Fin (d + e) → V) ≃ ((Fin d → V) × (Fin e → V)) :=
    { toFun := fun w => (fun i => w (finSumFinEquiv (Sum.inl i)),
        fun j => w (finSumFinEquiv (Sum.inr j)))
      invFun := fun p => Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
      left_inv := fun w => by
        funext k
        rcases h : finSumFinEquiv.symm k with i | j
        · have hk : finSumFinEquiv (Sum.inl i) = k := by rw [← h]; simp
          dsimp only [Function.comp_apply]; rw [h, Sum.elim_inl, hk]
        · have hk : finSumFinEquiv (Sum.inr j) = k := by rw [← h]; simp
          dsimp only [Function.comp_apply]; rw [h, Sum.elim_inr, hk]
      right_inv := fun ⟨u, v⟩ => Prod.ext (funext fun i => by simp) (funext fun j => by simp) }
  have hsum : ∑ w : Fin (d + e) → V, star (rawTensor F G w) * rawTensor F G w =
      ∑ p : (Fin d → V) × (Fin e → V), (star (F p.1) * F p.1) * (star (G p.2) * G p.2) := by
    refine Fintype.sum_equiv eW _ _ fun w => ?_
    unfold rawTensor
    simp only [eW, Equiv.coe_fn_mk, star_mul']
    ring
  rw [hsum, Fintype.sum_prod_type]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  · rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast

/-- Section 1 Eq. (3), first inequality (unconditional):
Holomorphic Gaussian product positivity `E |f|^2 * E |g|^2 <= E |f g|^2`. -/
theorem gaussian_product_positivity {d e : ℕ} {F : (Fin d → V) → ℂ} {G : (Fin e → V) → ℂ}
    (hF : IsSym F) (hG : IsSym G) :
    gaussNormSq F * gaussNormSq G ≤ gaussNormSq (symMul F G) := by
  have heq := congrArg Complex.re (gaussNormSq_symMul_eq_sum_overlap F G)
  rw [Complex.ofReal_re, Complex.re_sum] at heq
  rw [heq]
  let emb : Equiv.Perm (Fin d) × Equiv.Perm (Fin e) → Equiv.Perm (Fin (d + e)) :=
    fun p => finSumFinEquiv.symm.trans ((Equiv.sumCongr p.1 p.2).trans finSumFinEquiv)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hL : a₁ = a₂ := by
      ext i
      have hi := DFunLike.congr_fun h (finSumFinEquiv (Sum.inl i))
      simp only [emb, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl] at hi
      exact congrArg Fin.val (Sum.inl.inj (finSumFinEquiv.injective hi))
    have hR : b₁ = b₂ := by
      ext j
      have hj := DFunLike.congr_fun h (finSumFinEquiv (Sum.inr j))
      simp only [emb, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr] at hj
      exact congrArg Fin.val (Sum.inr.inj (finSumFinEquiv.injective hj))
    exact Prod.ext hL hR
  let blockPerms : Finset (Equiv.Perm (Fin (d + e))) := Finset.univ.image emb
  have hnonneg : ∀ σ : Equiv.Perm (Fin (d + e)), 0 ≤ (permOverlap F G σ).re := by
    intro σ
    obtain ⟨r, hr, hr0, _⟩ := permOverlap_bounds hF hG σ
    rw [hr, Complex.ofReal_re]
    exact hr0
  have hsub : ∑ σ ∈ blockPerms, (permOverlap F G σ).re ≤
      ∑ σ : Equiv.Perm (Fin (d + e)), (permOverlap F G σ).re :=
    Finset.sum_le_univ_sum_of_nonneg hnonneg
  have hblock : ∑ σ ∈ blockPerms, (permOverlap F G σ).re = gaussNormSq F * gaussNormSq G := by
    rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
    have hpt : ∀ p : Equiv.Perm (Fin d) × Equiv.Perm (Fin e),
        (permOverlap F G (emb p)).re =
          (∑ u : Fin d → V, ‖F u‖ ^ 2) * (∑ v : Fin e → V, ‖G v‖ ^ 2) := by
      intro ⟨a, b⟩
      rw [permOverlap_block_preserving hF hG a b, Complex.ofReal_re]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    unfold gaussNormSq
    push_cast
    ring
  rw [← hblock]
  exact hsub

/-- General binomial upper bound: `E |f g|^2 <= choose(d + e, d) * E |f|^2 * E |g|^2`. -/
theorem gaussian_product_upper {d e : ℕ} {F : (Fin d → V) → ℂ} {G : (Fin e → V) → ℂ}
    (hF : IsSym F) (hG : IsSym G) :
    gaussNormSq (symMul F G) ≤ ((d + e).choose d : ℝ) * gaussNormSq F * gaussNormSq G := by
  have heq := congrArg Complex.re (gaussNormSq_symMul_eq_sum_overlap F G)
  rw [Complex.ofReal_re, Complex.re_sum] at heq
  rw [heq]
  have hle : ∀ σ : Equiv.Perm (Fin (d + e)),
      (permOverlap F G σ).re ≤ (∑ u : Fin d → V, ‖F u‖ ^ 2) * (∑ v : Fin e → V, ‖G v‖ ^ 2) := by
    intro σ
    obtain ⟨r, hr, _, hrle⟩ := permOverlap_bounds hF hG σ
    rw [hr, Complex.ofReal_re]
    exact hrle
  calc
    ∑ σ : Equiv.Perm (Fin (d + e)), (permOverlap F G σ).re
        ≤ ∑ _σ : Equiv.Perm (Fin (d + e)),
            (∑ u : Fin d → V, ‖F u‖ ^ 2) * (∑ v : Fin e → V, ‖G v‖ ^ 2) :=
      Finset.sum_le_sum fun σ _ => hle σ
    _ = ((d + e).factorial : ℝ) *
          ((∑ u : Fin d → V, ‖F u‖ ^ 2) * (∑ v : Fin e → V, ‖G v‖ ^ 2)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ((d + e).choose d : ℝ) * gaussNormSq F * gaussNormSq G := by
      unfold gaussNormSq
      have hch : (d + e).choose d * (d.factorial * e.factorial) = (d + e).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d e)
        rw [Nat.add_sub_cancel_left] at this
        linarith
      have hch' : ((d + e).choose d : ℝ) * ((d.factorial : ℝ) * (e.factorial : ℝ)) =
          ((d + e).factorial : ℝ) := by exact_mod_cast hch
      linear_combination -hch' * (∑ u : Fin d → V, ‖F u‖ ^ 2) * (∑ v : Fin e → V, ‖G v‖ ^ 2)

/-- Section 1 Eq. (3), second inequality for a linear form (unconditional):
`E |f * L|^2 <= (deg f + 1) * E |f|^2 * E |L|^2`. -/
theorem gaussian_linear_bound {d : ℕ} {F : (Fin d → V) → ℂ} (hF : IsSym F)
    (L : (Fin 1 → V) → ℂ) :
    gaussNormSq (symMul F L) ≤ ((d + 1 : ℕ) : ℝ) * gaussNormSq F * gaussNormSq L := by
  have hL : IsSym L := by
    intro σ v
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ; rfl
  have h := gaussian_product_upper hF hL
  have hch : (d + 1).choose d = d + 1 := by
    rw [Nat.choose_succ_self_right]
  rwa [hch] at h

/-- Degree-1 tensor representing entry `(i, j)` of a matrix pencil `T : V -> Matrix I J ℂ`. -/
def entryTensor {I J : Type*} (T : V → Matrix I J ℂ) (i : I) (j : J) : (Fin 1 → V) → ℂ :=
  fun v => T (v 0) i j

/-- Total Gaussian Frobenius energy `t = E ||T||_F^2 = sum_k ||T_k||_F^2`. -/
def pencilEnergy {I J : Type*} [Fintype I] [Fintype J] (T : V → Matrix I J ℂ) : ℝ :=
  ∑ k : V, ∑ i : I, ∑ j : J, ‖T k i j‖ ^ 2

/-- Section 1 Eq. (3), degree-linear matrix energy bound (unconditional):
`E (||T||_F^2 * |f|^2) <= (deg f + 1) * t * E |f|^2`. -/
theorem gaussian_matrix_energy_bound {I J : Type*} [Fintype I] [Fintype J]
    {d : ℕ} {F : (Fin d → V) → ℂ} (hF : IsSym F) (T : V → Matrix I J ℂ) :
    ∑ i : I, ∑ j : J, gaussNormSq (symMul F (entryTensor T i j)) ≤
      ((d + 1 : ℕ) : ℝ) * pencilEnergy T * gaussNormSq F := by
  have hL_norm : ∀ i j, gaussNormSq (entryTensor T i j) = ∑ k : V, ‖T k i j‖ ^ 2 := by
    intro i j
    unfold gaussNormSq entryTensor
    simp only [Nat.factorial_one, Nat.cast_one, one_mul]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ fun _ => rfl
  calc
    ∑ i : I, ∑ j : J, gaussNormSq (symMul F (entryTensor T i j))
        ≤ ∑ i : I, ∑ j : J,
            ((d + 1 : ℕ) : ℝ) * gaussNormSq F * gaussNormSq (entryTensor T i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        gaussian_linear_bound hF (entryTensor T i j)
    _ = ((d + 1 : ℕ) : ℝ) * gaussNormSq F * ∑ i : I, ∑ j : J, ∑ k : V, ‖T k i j‖ ^ 2 := by
      simp_rw [hL_norm, ← Finset.mul_sum]
    _ = ((d + 1 : ℕ) : ℝ) * pencilEnergy T * gaussNormSq F := by
      unfold pencilEnergy
      have hcomm : ∑ i : I, ∑ j : J, ∑ k : V, ‖T k i j‖ ^ 2 =
          ∑ k : V, ∑ i : I, ∑ j : J, ‖T k i j‖ ^ 2 := by
        calc
          ∑ i : I, ∑ j : J, ∑ k : V, ‖T k i j‖ ^ 2
              = ∑ i : I, ∑ k : V, ∑ j : J, ‖T k i j‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : V, ∑ i : I, ∑ j : J, ‖T k i j‖ ^ 2 := Finset.sum_comm
      rw [hcomm]
      ring

/-- Iterated symmetric product of `l` matrix entries of `T` (used to express `E ||T||_F^{2l}`). -/
def entryProdTensor {I J : Type*} (T : V → Matrix I J ℂ) :
    ∀ l : ℕ, (Fin l → I × J) → (Fin l → V) → ℂ
  | 0, _ => fun _ => 1
  | l + 1, idx =>
    symMul (entryProdTensor T l (fun k => idx k.castSucc))
      (entryTensor T (idx (Fin.last l)).1 (idx (Fin.last l)).2)

lemma entryProdTensor_isSym {I J : Type*} (T : V → Matrix I J ℂ) :
    ∀ (l : ℕ) (idx : Fin l → I × J), IsSym (entryProdTensor T l idx)
  | 0, _ => fun _ _ => rfl
  | l + 1, _ => symMul_isSym _ _

/-- Algebraic `2l`-th Frobenius moment `E ||T||_F^{2l}` via degree-`l` entry products. -/
def frobMoment {I J : Type*} [Fintype I] [Fintype J] (T : V → Matrix I J ℂ) (l : ℕ) : ℝ :=
  ∑ idx : Fin l → I × J, gaussNormSq (entryProdTensor T l idx)

/-- Section 1 higher-moment bound (unconditional): `E ||T||_F^{2l} <= l! * (E ||T||_F^2)^l`. -/
theorem gaussian_frobMoment_le {I J : Type*} [Fintype I] [Fintype J]
    (T : V → Matrix I J ℂ) :
    ∀ l : ℕ, frobMoment T l ≤ (l.factorial : ℝ) * (pencilEnergy T) ^ l
  | 0 => by
    unfold frobMoment gaussNormSq entryProdTensor
    simp [Finset.sum_const]
  | l + 1 => by
    unfold frobMoment
    let eIdx : (Fin (l + 1) → I × J) ≃ ((Fin l → I × J) × (I × J)) :=
      { toFun := fun f => (fun k => f k.castSucc, f (Fin.last l))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => by
          funext k
          refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
        right_inv := fun ⟨g, x⟩ => by
          ext k <;> simp }
    have hsplit : ∑ idx : Fin (l + 1) → I × J, gaussNormSq (entryProdTensor T (l + 1) idx) =
        ∑ g : Fin l → I × J, ∑ i : I, ∑ j : J,
          gaussNormSq (symMul (entryProdTensor T l g) (entryTensor T i j)) := by
      have h1 : ∑ idx : Fin (l + 1) → I × J, gaussNormSq (entryProdTensor T (l + 1) idx) =
          ∑ p : (Fin l → I × J) × (I × J),
            gaussNormSq (symMul (entryProdTensor T l p.1) (entryTensor T p.2.1 p.2.2)) :=
        Fintype.sum_equiv eIdx _ _ fun f => rfl
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => Fintype.sum_prod_type _
    rw [hsplit]
    calc
      ∑ g : Fin l → I × J, ∑ i : I, ∑ j : J,
          gaussNormSq (symMul (entryProdTensor T l g) (entryTensor T i j))
          ≤ ∑ g : Fin l → I × J,
              ((l + 1 : ℕ) : ℝ) * pencilEnergy T * gaussNormSq (entryProdTensor T l g) :=
        Finset.sum_le_sum fun g _ =>
          gaussian_matrix_energy_bound (entryProdTensor_isSym T l g) T
      _ = ((l + 1 : ℕ) : ℝ) * pencilEnergy T * frobMoment T l := by
        rw [← Finset.mul_sum]; rfl
      _ ≤ ((l + 1 : ℕ) : ℝ) * pencilEnergy T * ((l.factorial : ℝ) * (pencilEnergy T) ^ l) := by
        have ht_nn : 0 ≤ pencilEnergy T :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul_of_nonneg_left (gaussian_frobMoment_le T l) (by positivity)
      _ = (((l + 1).factorial : ℕ) : ℝ) * (pencilEnergy T) ^ (l + 1) := by
        rw [Nat.factorial_succ, pow_succ']
        push_cast
        ring

/-- Monomial histogram of a tuple `v : Fin d -> V`. -/
def tupleHist [DecidableEq V] {d : ℕ} (v : Fin d → V) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a => (Finset.univ.filter fun i => v i = a).card

lemma tupleHist_sum [DecidableEq V] {d : ℕ} (v : Fin d → V) :
    ∑ a : V, tupleHist v a = d := by
  have hval : ∀ a : V, tupleHist v a = (Finset.univ.filter fun i : Fin d => v i = a).card := fun a => by
    simp [tupleHist]
  simp_rw [hval]
  rw [← Finset.card_biUnion]
  · have hunion : Finset.univ.biUnion (fun a : V => Finset.univ.filter fun i : Fin d => v i = a) =
        Finset.univ := by
      ext i; simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hab ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)

/-- Monomial Bargmann-Fock squared Gaussian norm `sum_m |c_m|^2 * prod_a (m a)!`. -/
def polyGaussNormSq (p : MvPolynomial V ℂ) : ℝ :=
  ∑ m ∈ p.support, ‖p.coeff m‖ ^ 2 * ∏ a : V, ((m a).factorial : ℝ)

/-- Number of tuples `v : Fin d -> V` with given histogram `m` (with `sum m = d`) equals
the multinomial coefficient `d! / prod (m a)!`. -/
lemma card_tuples_with_hist [DecidableEq V] {d : ℕ} (m : V →₀ ℕ) (hm : ∑ a : V, m a = d) :
    (Finset.univ.filter fun v : Fin d → V => tupleHist v = m).card *
      ∏ a : V, (m a).factorial = d.factorial := by
  have hmult : (Finset.univ.filter fun v : Fin d → V => tupleHist v = m).card =
      Nat.multinomial Finset.univ (fun a => m a) := by
    -- Bijection with maps assigning fiber of size m a to each a : V
    -- Standard multinomial counting via induction on d or Finset.card_filter
    rw [← hm]
    clear hm d
    have hgen : ∀ (s : Finset V) (f : V → ℕ),
        (Finset.univ.filter fun v : Fin (∑ a ∈ s, f a) → V =>
          ∀ a, (Finset.univ.filter fun i => v i = a).card = if a ∈ s then f a else 0).card =
        Nat.multinomial s f := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro f
        simp only [Finset.sum_empty, Nat.multinomial_empty, Finset.notMem_empty, ↓reduceIte]
        have heq : (Finset.univ.filter fun v : Fin 0 → V =>
            ∀ a : V, (Finset.univ.filter fun i : Fin 0 => v i = a).card = 0) = Finset.univ :=
          Finset.filter_eq_self.mpr fun _ _ _ => by simp
        change (Finset.univ.filter fun v : Fin 0 → V =>
            ∀ a : V, (Finset.univ.filter fun i : Fin 0 => v i = a).card = 0).card = 1
        rw [heq]
        simp
      | @insert a s has ih =>
        intro f
        rw [Finset.sum_insert has, Nat.multinomial_insert has]
        set N := ∑ b ∈ s, f b
        let T : Finset (Fin (f a + N) → V) := Finset.univ.filter fun v =>
          ∀ b, (Finset.univ.filter fun i => v i = b).card = if b ∈ insert a s then f b else 0
        let fiber (S : Finset (Fin (f a + N))) : Finset (Fin (f a + N) → V) :=
          T.filter fun v => (Finset.univ.filter fun i => v i = a) = S
        have hpart : T.card = ∑ S ∈ (Finset.univ : Finset (Fin (f a + N))).powersetCard (f a),
            (fiber S).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext v
            simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
              fiber, Finset.mem_filter]
            constructor
            · intro hv
              refine ⟨Finset.univ.filter fun i => v i = a, ?_, hv, rfl⟩
              have := (Finset.mem_filter.mp hv).2 a
              simpa using this
            · rintro ⟨_, _, hv, _⟩; exact hv
          · intro S₁ _ S₂ _ hne
            change Disjoint (fiber S₁) (fiber S₂)
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
        have hfiber_card : ∀ S ∈ (Finset.univ : Finset (Fin (f a + N))).powersetCard (f a),
            (fiber S).card = Nat.multinomial s f := by
          intro S hS
          rw [← ih f]
          have hS_card : S.card = f a := (Finset.mem_powersetCard.mp hS).2
          have hcompl_card : (Sᶜ : Finset (Fin (f a + N))).card = N := by
            have := Finset.card_add_card_compl S
            rw [Fintype.card_fin, hS_card] at this
            omega
          let eC : Fin N ≃ ↥(Sᶜ : Finset (Fin (f a + N))) :=
            Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hcompl_card])
          refine Finset.card_bij (fun v _ => fun i : Fin N => v (eC i).val) ?_ ?_ ?_
          · intro v hv
            have hvT := (Finset.mem_filter.mp hv).1
            have hvS := (Finset.mem_filter.mp hv).2
            have hvall := (Finset.mem_filter.mp hvT).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro b
            by_cases hba : b = a
            · subst hba
              rw [if_neg has]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _ hval
              have hmem : (eC i).val ∈ S := by
                have : (eC i).val ∈ Finset.univ.filter (fun j => v j = b) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
                exact hvS ▸ this
              exact (Finset.mem_compl.mp (eC i).property) hmem
            · have hbi : (Finset.univ.filter fun i : Fin N => v (eC i).val = b).card =
                  (Finset.univ.filter fun j : Fin (f a + N) => v j = b).card := by
                refine Finset.card_bij (fun i _ => (eC i).val)
                  (fun i hi => by simpa using hi)
                  (fun i₁ _ i₂ _ h => eC.injective (Subtype.ext h))
                  (fun j hj => ?_)
                have hjb : v j = b := (Finset.mem_filter.mp hj).2
                have hjnotS : j ∉ S := by
                  intro hjS
                  rw [← hvS] at hjS
                  exact hba (hjb.symm.trans (Finset.mem_filter.mp hjS).2)
                refine ⟨eC.symm ⟨j, Finset.mem_compl.mpr hjnotS⟩, ?_, by simp⟩
                simp [hjb]
              rw [hbi, hvall b]
              simp [hba]
          · intro v₁ hv₁ v₂ hv₂ heq
            have hvS1 : (Finset.univ.filter fun i => v₁ i = a) = S := (Finset.mem_filter.mp hv₁).2
            have hvS2 : (Finset.univ.filter fun i => v₂ i = a) = S := (Finset.mem_filter.mp hv₂).2
            funext j
            by_cases hj : j ∈ S
            · have hj1 : j ∈ Finset.univ.filter (fun i => v₁ i = a) := hvS1.symm ▸ hj
              have hj2 : j ∈ Finset.univ.filter (fun i => v₂ i = a) := hvS2.symm ▸ hj
              have h1 : v₁ j = a := (Finset.mem_filter.mp hj1).2
              have h2 : v₂ j = a := (Finset.mem_filter.mp hj2).2
              rw [h1, h2]
            · have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
              have h := congrFun heq (eC.symm ⟨j, hjc⟩)
              simpa using h
          · intro w hw
            have hwall := (Finset.mem_filter.mp hw).2
            let v : Fin (f a + N) → V := fun j =>
              if hj : j ∈ S then a else w (eC.symm ⟨j, Finset.mem_compl.mpr hj⟩)
            have hvS : (Finset.univ.filter fun j => v j = a) = S := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
              by_cases hj : j ∈ S
              · simp [hj]
              · simp only [hj, ↓reduceDIte, iff_false]
                intro hwa
                have h0 : (Finset.univ.filter fun i : Fin N => w i = a).card = 0 := by
                  have := hwall a
                  rwa [if_neg has] at this
                rw [Finset.card_eq_zero] at h0
                have hmem : eC.symm ⟨j, Finset.mem_compl.mpr hj⟩ ∈
                    Finset.univ.filter (fun i : Fin N => w i = a) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa⟩
                rw [h0] at hmem
                exact Finset.notMem_empty _ hmem
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvS⟩, ?_⟩
            · intro b
              by_cases hba : b = a
              · subst hba; rw [hvS, hS_card, if_pos (Finset.mem_insert_self _ _)]
              · have hbi : (Finset.univ.filter fun j : Fin (f a + N) => v j = b).card =
                    (Finset.univ.filter fun i : Fin N => w i = b).card := by
                  refine Finset.card_bij (fun j hj => eC.symm ⟨j, Finset.mem_compl.mpr (by
                      intro hjS
                      have hvb := (Finset.mem_filter.mp hj).2
                      simp [v, hjS] at hvb
                      exact hba hvb.symm)⟩)
                    (fun j hj => by
                      have hvb := (Finset.mem_filter.mp hj).2
                      have hjnotS : j ∉ S := by
                        intro hjS; simp [v, hjS] at hvb; exact hba hvb.symm
                      simp only [v, hjnotS, ↓reduceDIte] at hvb
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩)
                    (fun j₁ _ j₂ _ heq => congrArg Subtype.val (eC.symm.injective heq))
                    (fun i hi => by
                      have hwi := (Finset.mem_filter.mp hi).2
                      have hnotS : (eC i).val ∉ S := Finset.mem_compl.mp (eC i).property
                      refine ⟨(eC i).val, ?_, by simp⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v, hnotS, hwi]⟩)
                rw [hbi, hwall b]
                simp [hba]
            · funext i
              have hnotS : (eC i).val ∉ S := Finset.mem_compl.mp (eC i).property
              simp [v, hnotS]
        rw [hpart, Finset.sum_congr rfl hfiber_card, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hspec := hgen Finset.univ (fun a => m a)
    convert hspec using 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
    constructor
    · intro h a
      have := congrFun (congrArg DFunLike.coe h) a
      simpa [tupleHist] using this
    · intro h
      ext a
      simpa [tupleHist] using h a
  rw [hmult]
  have hspec := Nat.multinomial_spec Finset.univ (fun a => m a)
  rw [hm] at hspec
  linarith

/-- Exact equivalence between symmetric-tensor Bargmann-Fock norm and monomial Gaussian norm
for every homogeneous polynomial `p` of degree `d`. -/
theorem gaussNormSq_eq_polyGaussNormSq [DecidableEq V] {d : ℕ} (p : MvPolynomial V ℂ)
    (hp : p.IsHomogeneous d) :
    let F : (Fin d → V) → ℂ := fun v =>
      let m := tupleHist v
      p.coeff m * ((∏ a : V, (m a).factorial : ℕ) : ℂ) / ((d.factorial : ℕ) : ℂ)
    IsSym F ∧ gaussNormSq F = polyGaussNormSq p := by
  intro F
  have hsym : IsSym F := by
    intro σ v
    have hhist : tupleHist (v ∘ σ) = tupleHist v := by
      ext a
      change (Finset.univ.filter fun i : Fin d => v (σ i) = a).card =
        (Finset.univ.filter fun i : Fin d => v i = a).card
      exact Finset.card_bij (fun i _ => σ i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun i₁ _ i₂ _ h => σ.injective h)
        (fun j hj => ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [(Finset.mem_filter.mp hj).2]⟩, by simp⟩)
    simp only [F, hhist]
  refine ⟨hsym, ?_⟩
  unfold gaussNormSq polyGaussNormSq
  -- Group tuples v : Fin d -> V by their histogram m = tupleHist v
  let histImg : Finset (V →₀ ℕ) := (Finset.univ : Finset (Fin d → V)).image tupleHist
  have hgroup : ∑ v : Fin d → V, ‖F v‖ ^ 2 =
      ∑ m ∈ histImg, ∑ v ∈ Finset.univ.filter (fun v => tupleHist v = m), ‖F v‖ ^ 2 := by
    rw [Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ v))]
  rw [hgroup, Finset.mul_sum]
  -- Evaluate each fiber sum
  have hfiber : ∀ m ∈ histImg,
      (d.factorial : ℝ) * ∑ v ∈ Finset.univ.filter (fun v => tupleHist v = m), ‖F v‖ ^ 2 =
        ‖p.coeff m‖ ^ 2 * ∏ a : V, ((m a).factorial : ℝ) := by
    intro m hm
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hm
    have hsum_m : ∑ a : V, tupleHist v₀ a = d := tupleHist_sum v₀
    have hcard := card_tuples_with_hist (tupleHist v₀) hsum_m
    have hcard' : ((Finset.univ.filter fun v : Fin d → V => tupleHist v = tupleHist v₀).card : ℝ) *
        ∏ a : V, ((tupleHist v₀ a).factorial : ℝ) = (d.factorial : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hcard
      push_cast at this
      exact this
    have hval : ∀ v ∈ Finset.univ.filter (fun v : Fin d → V => tupleHist v = tupleHist v₀),
        ‖F v‖ ^ 2 = ‖p.coeff (tupleHist v₀)‖ ^ 2 *
          (∏ a : V, ((tupleHist v₀ a).factorial : ℝ)) ^ 2 / (d.factorial : ℝ) ^ 2 := by
      intro v hv
      have htv := (Finset.mem_filter.mp hv).2
      simp only [F, htv, norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hfac_pos : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have hprod_pos : (0 : ℝ) < ∏ a : V, ((tupleHist v₀ a).factorial : ℝ) :=
      Finset.prod_pos fun a _ => by exact_mod_cast Nat.factorial_pos _
    have hcard_eq : ((Finset.univ.filter fun v : Fin d → V => tupleHist v = tupleHist v₀).card : ℝ) =
        (d.factorial : ℝ) / ∏ a : V, ((tupleHist v₀ a).factorial : ℝ) :=
      (eq_div_iff hprod_pos.ne').mpr hcard'
    rw [hcard_eq]
    field_simp
  rw [Finset.sum_congr rfl hfiber]
  -- Every m ∈ p.support has sum m = d (by homogeneity) so m ∈ histImg, and outside p.support coeff = 0
  have hsub : p.support ⊆ histImg := by
    intro m hm
    have hdeg : ∑ a : V, m a = d := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hm)
    have hcard := card_tuples_with_hist m hdeg
    have hpos : 0 < (Finset.univ.filter fun v : Fin d → V => tupleHist v = m).card := by
      by_contra h0
      push_neg at h0
      have hz : (Finset.univ.filter fun v : Fin d → V => tupleHist v = m).card = 0 := by omega
      rw [hz, zero_mul] at hcard
      exact (Nat.factorial_pos d).ne' hcard.symm
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
  refine (Finset.sum_subset hsub fun m _ hnot => ?_).symm
  rw [MvPolynomial.notMem_support_iff.mp hnot]
  simp

end BargmannFock

/-! ## Section 1 Wick fourth-moment identity and tail inequality (Eq. 2) -/

section WickFourthMoment
variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]

/-- Left covariance matrix `D = sum_k T_k T_k^*`. -/
def leftCov (T : V → Matrix I J ℂ) : Matrix I I ℂ :=
  ∑ k : V, T k * (T k)ᴴ

/-- Right covariance matrix `E = sum_k T_k^* T_k`. -/
def rightCov (T : V → Matrix I J ℂ) : Matrix J J ℂ :=
  ∑ k : V, (T k)ᴴ * T k

/-- Exact Wick fourth-moment expectation `E tr((T T^*)^2)` from pairing
`E[z_x conj(z_z) z_y conj(z_w)] = delta_{xz} delta_{yw} + delta_{xw} delta_{yz}`. -/
def wickFourth [DecidableEq V] (T : V → Matrix I J ℂ) : ℂ :=
  ∑ i : I, ∑ h : I, ∑ j : J, ∑ l : J,
    ∑ x : V, ∑ y : V, ∑ z : V, ∑ w : V,
      ((if x = z ∧ y = w then (1 : ℂ) else 0) + (if x = w ∧ y = z then (1 : ℂ) else 0)) *
        (T x i j * star (T z h j) * T y h l * star (T w i l))

lemma trace_leftCov_re (T : V → Matrix I J ℂ) :
    (leftCov T).trace.re = pencilEnergy T := by
  unfold leftCov pencilEnergy Matrix.trace Matrix.diag
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma trace_rightCov_re (T : V → Matrix I J ℂ) :
    (rightCov T).trace.re = pencilEnergy T := by
  unfold rightCov pencilEnergy Matrix.trace Matrix.diag
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Section 1 Eq. (2), exact Wick identity (unconditional):
`E tr((T T^*)^2) = tr(D^2) + tr(E^2)`. -/
theorem wick_fourth_eq [DecidableEq V] (T : V → Matrix I J ℂ) :
    wickFourth T = (leftCov T * leftCov T).trace + (rightCov T * rightCov T).trace := by
  unfold wickFourth
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · -- First Wick contraction: x = z and y = w gives tr(D^2)
    have h1 : ∀ i h j l x y,
        ∑ z : V, ∑ w : V, (if x = z ∧ y = w then (1 : ℂ) else 0) *
          (T x i j * star (T z h j) * T y h l * star (T w i l)) =
        (T x i j * star (T x h j)) * (T y h l * star (T y i l)) := by
      intro i h j l x y
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp [mul_assoc]
        · intro w _ hwy; simp [Ne.symm hwy]
        · intro hy; exact (hy (Finset.mem_univ y)).elim
      · intro z _ hzx
        refine Finset.sum_eq_zero fun w _ => by simp [Ne.symm hzx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    simp_rw [h1]
    unfold leftCov Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun h _ => ?_
    -- Both sides equal (sum_{x, j} T x i j * star (T x h j)) * (sum_{y, l} T y h l * star (T y i l))
    conv_rhs => rw [Finset.sum_mul]
    calc
      ∑ j : J, ∑ l : J, ∑ x : V, ∑ y : V,
          (T x i j * star (T x h j)) * (T y h l * star (T y i l))
          = ∑ j : J, ∑ x : V, ∑ l : J, ∑ y : V,
              (T x i j * star (T x h j)) * (T y h l * star (T y i l)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ x : V, ∑ j : J, ∑ y : V, ∑ l : J,
            (T x i j * star (T x h j)) * (T y h l * star (T y i l)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ x : V, (∑ j : J, T x i j * star (T x h j)) *
            ∑ y : V, ∑ l : J, T y h l * star (T y i l) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  · -- Second Wick contraction: x = w and y = z gives tr(E^2)
    have h2 : ∀ i h j l x y,
        ∑ z : V, ∑ w : V, (if x = w ∧ y = z then (1 : ℂ) else 0) *
          (T x i j * star (T z h j) * T y h l * star (T w i l)) =
        (star (T x i l) * T x i j) * (star (T y h j) * T y h l) := by
      intro i h j l x y
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp; ring
        · intro w _ hwx; simp [Ne.symm hwx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · intro z _ hzy
        refine Finset.sum_eq_zero fun w _ => by simp [Ne.symm hzy]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    simp_rw [h2]
    unfold rightCov Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
    -- Reorder sums to match ∑ j, ∑ l, (∑ y, ∑ h, star (T y h j) * T y h l) * (∑ x, ∑ i, star (T x i l) * T x i j)
    calc
      ∑ i : I, ∑ h : I, ∑ j : J, ∑ l : J, ∑ x : V, ∑ y : V,
          (star (T x i l) * T x i j) * (star (T y h j) * T y h l)
          = ∑ j : J, ∑ l : J, ∑ i : I, ∑ h : I, ∑ x : V, ∑ y : V,
              (star (T x i l) * T x i j) * (star (T y h j) * T y h l) := by
            have h1 : ∀ i : I, ∑ h : I, ∑ j : J, ∑ l : J, ∑ x : V, ∑ y : V,
                (star (T x i l) * T x i j) * (star (T y h j) * T y h l) =
                ∑ j : J, ∑ l : J, ∑ h : I, ∑ x : V, ∑ y : V,
                  (star (T x i l) * T x i j) * (star (T y h j) * T y h l) := by
              intro i
              calc
                ∑ h : I, ∑ j : J, ∑ l : J, ∑ x : V, ∑ y : V, _
                    = ∑ j : J, ∑ h : I, ∑ l : J, ∑ x : V, ∑ y : V, _ := Finset.sum_comm
                _ = ∑ j : J, ∑ l : J, ∑ h : I, ∑ x : V, ∑ y : V, _ :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_comm
            simp_rw [h1]
            calc
              ∑ i : I, ∑ j : J, ∑ l : J, ∑ h : I, ∑ x : V, ∑ y : V, _
                  = ∑ j : J, ∑ i : I, ∑ l : J, ∑ h : I, ∑ x : V, ∑ y : V, _ := Finset.sum_comm
              _ = ∑ j : J, ∑ l : J, ∑ i : I, ∑ h : I, ∑ x : V, ∑ y : V, _ :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : J, ∑ l : J, (∑ y : V, ∑ h : I, star (T y h j) * T y h l) *
            (∑ x : V, ∑ i : I, star (T x i l) * T x i j) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
            calc
              ∑ i : I, ∑ h : I, ∑ x : V, ∑ y : V,
                  (star (T x i l) * T x i j) * (star (T y h j) * T y h l)
                  = ∑ h : I, ∑ y : V, ∑ i : I, ∑ x : V,
                      (star (T y h j) * T y h l) * (star (T x i l) * T x i j) := by
                    have hswap1 : ∀ i : I, ∑ h : I, ∑ x : V, ∑ y : V,
                        (star (T x i l) * T x i j) * (star (T y h j) * T y h l) =
                        ∑ h : I, ∑ y : V, ∑ x : V,
                          (star (T y h j) * T y h l) * (star (T x i l) * T x i j) := by
                      intro i
                      refine Finset.sum_congr rfl fun h _ => ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
                    simp_rw [hswap1]
                    calc
                      ∑ i : I, ∑ h : I, ∑ y : V, ∑ x : V, _
                          = ∑ h : I, ∑ i : I, ∑ y : V, ∑ x : V, _ := Finset.sum_comm
                      _ = ∑ h : I, ∑ y : V, ∑ i : I, ∑ x : V, _ :=
                        Finset.sum_congr rfl fun h _ => Finset.sum_comm
              _ = ∑ y : V, ∑ h : I, (star (T y h j) * T y h l) *
                    (∑ x : V, ∑ i : I, star (T x i l) * T x i j) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun h _ => ?_
                    rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
              _ = (∑ y : V, ∑ h : I, star (T y h j) * T y h l) *
                    (∑ x : V, ∑ i : I, star (T x i l) * T x i j) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm

/-- For any Hermitian matrix `0 <= A <= 1`, `tr(A^2).re <= tr(A).re`. -/
theorem trace_sq_le_trace_of_posSemidef_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h0 : A.PosSemidef) (h1 : A ≤ (1 : Matrix n n ℂ)) :
    (A * A).trace.re ≤ A.trace.re := by
  have heig_nn : ∀ i, 0 ≤ h0.isHermitian.eigenvalues i := fun i => h0.eigenvalues_nonneg i
  have heig_le : ∀ i, h0.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    have hpsd := Matrix.le_iff.mp h1
    let v := ⇑(h0.isHermitian.eigenvectorBasis i)
    have hv_nonneg := hpsd.dotProduct_mulVec_nonneg v
    have hunit : star v ⬝ᵥ v = 1 := by
      have horth := h0.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at horth
      have hsq : ∑ k, ‖v k‖ ^ 2 = 1 := by
        have h := congrArg (· ^ 2) horth
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h
        exact h
      calc
        star v ⬝ᵥ v = ∑ k, star (v k) * v k := rfl
        _ = ∑ k, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = 1 := by rw [hsq, Complex.ofReal_one]
    have hmul : A *ᵥ v = (h0.isHermitian.eigenvalues i : ℂ) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using h0.isHermitian.mulVec_eigenvectorBasis i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmul, dotProduct_sub, dotProduct_smul, hunit,
      smul_eq_mul, mul_one] at hv_nonneg
    have hre := (Complex.nonneg_iff.mp hv_nonneg).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have htr : A.trace.re = ∑ i, h0.isHermitian.eigenvalues i := by
    rw [h0.isHermitian.trace_eq_sum_eigenvalues]
    simp [Complex.re_sum]
  have htr2 : (A * A).trace.re = ∑ i, (h0.isHermitian.eigenvalues i) ^ 2 := by
    have hspec := h0.isHermitian.spectral_theorem
    set U := h0.isHermitian.eigenvectorUnitary
    set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ h0.isHermitian.eigenvalues)
    have hAA : A * A = (U : Matrix n n ℂ) * (D * D) * (star U : Matrix n n ℂ) := by
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply]
      calc
        ((U : Matrix n n ℂ) * D * (star U : Matrix n n ℂ)) *
            ((U : Matrix n n ℂ) * D * (star U : Matrix n n ℂ))
            = (U : Matrix n n ℂ) * D * ((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
                D * (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℂ) * (D * D) * (star U : Matrix n n ℂ) := by
          rw [Unitary.coe_star_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    have htr_eq : (A * A).trace = (D * D).trace := by
      rw [hAA, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [htr_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    have hpt : ∀ i : n, ((h0.isHermitian.eigenvalues i : ℂ) *
        (h0.isHermitian.eigenvalues i : ℂ)).re = (h0.isHermitian.eigenvalues i) ^ 2 := fun i => by
      rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
    simp_rw [hpt]
  rw [htr, htr2]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [heig_nn i, heig_le i]

/-- Section 1 Eq. (2), first inequality (unconditional):
if `D <= I` and `E <= I`, then `(wickFourth T).re <= 2 * pencilEnergy T`. -/
theorem wick_fourth_le [DecidableEq V] [DecidableEq I] [DecidableEq J]
    (T : V → Matrix I J ℂ)
    (hD : leftCov T ≤ (1 : Matrix I I ℂ)) (hE : rightCov T ≤ (1 : Matrix J J ℂ)) :
    (wickFourth T).re ≤ 2 * pencilEnergy T := by
  have hD0 : (leftCov T).PosSemidef :=
    (show (0 : Matrix I I ℂ) ≤ leftCov T from
      Finset.sum_nonneg fun k _ => (Matrix.posSemidef_self_mul_conjTranspose (T k)).nonneg).posSemidef
  have hE0 : (rightCov T).PosSemidef :=
    (show (0 : Matrix J J ℂ) ≤ rightCov T from
      Finset.sum_nonneg fun k _ => (Matrix.posSemidef_conjTranspose_mul_self (T k)).nonneg).posSemidef
  rw [wick_fourth_eq, Complex.add_re]
  have h1 := trace_sq_le_trace_of_posSemidef_le_one hD0 hD
  have h2 := trace_sq_le_trace_of_posSemidef_le_one hE0 hE
  rw [trace_leftCov_re] at h1
  rw [trace_rightCov_re] at h2
  linarith

/-- Section 1 Eq. (2), second inequality (unconditional):
if `t = s + e` with `s >= 0` and `s^2 <= 2 * j * t`, then
`t <= sqrt(2 * j * t) + e <= t / 2 + j + e`. -/
theorem tail_ineq {t s e : ℝ} {j : ℕ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hsum : t = s + e) (hcs : s ^ 2 ≤ 2 * (j : ℝ) * t) :
    t ≤ Real.sqrt (2 * (j : ℝ) * t) + e ∧
      Real.sqrt (2 * (j : ℝ) * t) + e ≤ t / 2 + (j : ℝ) + e := by
  have h1 : s ≤ Real.sqrt (2 * (j : ℝ) * t) := Real.le_sqrt_of_sq_le hcs
  have h2 : Real.sqrt (2 * (j : ℝ) * t) ≤ t / 2 + (j : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (t / 2 - (j : ℝ))]
  exact ⟨by linarith, by linarith⟩

/-- Deterministic matrix Cauchy-Schwarz for the leading `j` squared singular values:
`(sum_{k < j} sigma_k^2)^2 <= j * tr((A A^*)^2)`. -/
theorem leading_singVal_sq_le [DecidableEq I] [DecidableEq J] (A : Matrix I J ℂ) (j : ℕ) :
    let hAA := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
    let lam := hAA.eigenvalues₀
    (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card I) => k.val < j), lam k) ^ 2 ≤
      (j : ℝ) * ((A * Aᴴ) * (A * Aᴴ)).trace.re := by
  intro hAA lam
  set S : Finset (Fin (Fintype.card I)) := Finset.univ.filter fun k => k.val < j
  have hcard : S.card ≤ j := by
    have hinj : ∀ a ∈ S, a.val ∈ Finset.range j := fun a ha =>
      Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    calc
      S.card ≤ (Finset.range j).card :=
        Finset.card_le_card_of_injOn Fin.val hinj fun a _ b _ h => Fin.ext h
      _ = j := Finset.card_range j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) lam
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have htr2 : ((A * Aᴴ) * (A * Aᴴ)).trace.re = ∑ k : Fin (Fintype.card I), (lam k) ^ 2 := by
    have hspec := hAA.spectral_theorem
    set U := hAA.eigenvectorUnitary
    set D : Matrix I I ℂ := diagonal (RCLike.ofReal ∘ hAA.eigenvalues)
    have hM2 : (A * Aᴴ) * (A * Aᴴ) = (U : Matrix I I ℂ) * (D * D) * (star U : Matrix I I ℂ) := by
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply]
      calc
        ((U : Matrix I I ℂ) * D * (star U : Matrix I I ℂ)) *
            ((U : Matrix I I ℂ) * D * (star U : Matrix I I ℂ))
            = (U : Matrix I I ℂ) * D * ((star U : Matrix I I ℂ) * (U : Matrix I I ℂ)) *
                D * (star U : Matrix I I ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix I I ℂ) * (D * D) * (star U : Matrix I I ℂ) := by
          rw [Unitary.coe_star_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    have htr_eq : ((A * Aᴴ) * (A * Aᴴ)).trace = (D * D).trace := by
      rw [hM2, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [htr_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    have hpt : ∀ i : I, ((hAA.eigenvalues i : ℂ) * (hAA.eigenvalues i : ℂ)).re =
        (hAA.eigenvalues i) ^ 2 := fun i => by
      rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
    simp_rw [hpt]
    unfold Matrix.IsHermitian.eigenvalues
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ => rfl
  rw [htr2]
  have hsum_le : ∑ k ∈ S, (lam k) ^ 2 ≤ ∑ k : Fin (Fintype.card I), (lam k) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
  have hcard' : (S.card : ℝ) ≤ (j : ℝ) := by exact_mod_cast hcard
  calc
    (∑ k ∈ S, lam k) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, (lam k) ^ 2 := hcs
    _ ≤ (j : ℝ) * ∑ k : Fin (Fintype.card I), (lam k) ^ 2 :=
      mul_le_mul hcard' hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg j)

end WickFourthMoment
end SecantQuant
