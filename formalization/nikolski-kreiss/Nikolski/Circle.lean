import Nikolski.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Circle Geometry, Chord Bounds, Arc Selection (Lemma 2), and Harmonic Sum Bound

Angular distance on `Real.Angle`, Lemma 1 (chord bounds + resolvent identity),
Lemma 2 (arc selection partitioning a separated set into near, middle, and far subsets),
and the harmonic-sum estimate over far separated points.
-/

noncomputable section

namespace Nikolski

open Real Finset

/-- Angular distance on `ℝ / 2πℤ`, taking values in `[0, π]`. -/
def angDist (θ φ : Real.Angle) : ℝ := |(θ - φ).toReal|

theorem angDist_nonneg (θ φ : Real.Angle) : 0 ≤ angDist θ φ := abs_nonneg _

theorem angDist_le_pi (θ φ : Real.Angle) : angDist θ φ ≤ π := Real.Angle.abs_toReal_le_pi _

@[simp] theorem angDist_self (θ : Real.Angle) : angDist θ θ = 0 := by
  simp [angDist]

theorem angDist_symm (θ φ : Real.Angle) : angDist θ φ = angDist φ θ := by
  unfold angDist
  rw [← neg_sub φ θ]
  exact Real.Angle.abs_toReal_neg _

theorem angDist_eq_zero_iff (θ φ : Real.Angle) : angDist θ φ = 0 ↔ θ = φ := by
  unfold angDist
  rw [abs_eq_zero, Real.Angle.toReal_eq_zero_iff, sub_eq_zero]

theorem angDist_coe_le_abs (x y : ℝ) : angDist (x : Real.Angle) (y : Real.Angle) ≤ |x - y| := by
  unfold angDist
  rw [← Real.Angle.coe_sub]
  by_cases h : |x - y| ≤ π
  · by_cases hneg : x - y = -π
    · rw [hneg, Real.Angle.coe_neg, Real.Angle.abs_toReal_neg, Real.Angle.toReal_pi,
        abs_neg, abs_of_pos pi_pos]
    · have hgt : -π < x - y := by
        rcases lt_or_eq_of_le (abs_le.mp h).1 with hlt | heq
        · exact hlt
        · exact absurd heq.symm hneg
      have hmem : x - y ∈ Set.Ioc (-π) π := ⟨hgt, (abs_le.mp h).2⟩
      rw [Real.Angle.toReal_coe_eq_self_iff.mpr hmem]
  · exact (Real.Angle.abs_toReal_le_pi _).trans (le_of_not_ge h)

theorem angDist_coe_eq_abs_of_le_pi {x y : ℝ} (h : |x - y| ≤ π) :
    angDist (x : Real.Angle) (y : Real.Angle) = |x - y| := by
  unfold angDist
  rw [← Real.Angle.coe_sub]
  by_cases hneg : x - y = -π
  · rw [hneg, Real.Angle.coe_neg, Real.Angle.abs_toReal_neg, Real.Angle.toReal_pi,
      abs_neg, abs_of_pos pi_pos]
  · have hgt : -π < x - y := by
      rcases lt_or_eq_of_le (abs_le.mp h).1 with hlt | heq
      · exact hlt
      · exact absurd heq.symm hneg
    have hmem : x - y ∈ Set.Ioc (-π) π := ⟨hgt, (abs_le.mp h).2⟩
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr hmem]

/-- Unit complex number `e^{i θ}` for an angle `θ ∈ ℝ / 2πℤ`. -/
def unitVec (θ : Real.Angle) : ℂ := Complex.exp ((θ.toReal : ℂ) * Complex.I)

theorem unitVec_coe (x : ℝ) : unitVec (x : Real.Angle) = Complex.exp ((x : ℂ) * Complex.I) := by
  unfold unitVec
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.Angle.cos_toReal, Real.Angle.sin_toReal]
  rfl

theorem norm_unitVec (θ : Real.Angle) : ‖unitVec θ‖ = 1 := by
  unfold unitVec
  exact Complex.norm_exp_ofReal_mul_I _

theorem unitVec_ne_zero (θ : Real.Angle) : unitVec θ ≠ 0 := by
  intro h
  have := norm_unitVec θ
  rw [h, norm_zero] at this
  norm_num at this

theorem unitVec_add (θ φ : Real.Angle) : unitVec (θ + φ) = unitVec θ * unitVec φ := by
  induction θ using Real.Angle.induction_on with | _ x =>
  induction φ using Real.Angle.induction_on with | _ y =>
  rw [← Real.Angle.coe_add, unitVec_coe, unitVec_coe, unitVec_coe, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem unitVec_neg (θ : Real.Angle) : unitVec (-θ) = (unitVec θ)⁻¹ := by
  induction θ using Real.Angle.induction_on with | _ x =>
  rw [← Real.Angle.coe_neg, unitVec_coe, unitVec_coe, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem unitVec_sub (θ φ : Real.Angle) : unitVec (θ - φ) = unitVec θ * (unitVec φ)⁻¹ := by
  rw [sub_eq_add_neg, unitVec_add, unitVec_neg]

/-- Norm of `e^{i r} - 1` equals `2 * sin (|r| / 2)` for `|r| ≤ π`. -/
theorem norm_exp_mul_I_sub_one {r : ℝ} (hr : |r| ≤ π) :
    ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (|r| / 2) := by
  have hsq : ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (|r| / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos r = 1 - 2 * Real.sin (r / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (r / 2)
      have h2 := Real.sin_sq_add_cos_sq (r / 2)
      rw [show 2 * (r / 2) = r by ring] at h1
      nlinarith
    have hsc := Real.sin_sq_add_cos_sq r
    have hsin_abs : Real.sin (|r| / 2) ^ 2 = Real.sin (r / 2) ^ 2 := by
      rcases le_total 0 r with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    rw [mul_pow, hsin_abs]
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (|r| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  nlinarith [norm_nonneg (Complex.exp ((r : ℂ) * Complex.I) - 1)]

/-- Lemma 1 (geometry): `(2 / π) d ≤ ‖ζ - z‖ ≤ s + d` for `z = (1 + s) e^{i θ}`, `ζ = e^{i φ}`. -/
theorem chord_bounds {s : ℝ} (hs : 0 ≤ s) (θ φ : Real.Angle) :
    (2 / π) * angDist θ φ ≤ ‖unitVec φ - ((1 + s : ℝ) : ℂ) * unitVec θ‖ ∧
    ‖unitVec φ - ((1 + s : ℝ) : ℂ) * unitVec θ‖ ≤ s + angDist θ φ := by
  set r := (θ - φ).toReal
  have hr : |r| ≤ π := Real.Angle.abs_toReal_le_pi _
  have hd : angDist θ φ = |r| := rfl
  have hnorm_eq : ‖unitVec φ - ((1 + s : ℝ) : ℂ) * unitVec θ‖ =
      ‖((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1‖ := by
    have hfac : unitVec φ - ((1 + s : ℝ) : ℂ) * unitVec θ =
        -unitVec φ * (((1 + s : ℝ) : ℂ) * unitVec (θ - φ) - 1) := by
      rw [unitVec_sub]
      have hne := unitVec_ne_zero φ
      field_simp [hne]
      ring
    rw [hfac, norm_mul, norm_neg, norm_unitVec, one_mul]
    rfl
  rw [hnorm_eq, hd]
  have hchord : ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (|r| / 2) :=
    norm_exp_mul_I_sub_one hr
  constructor
  · have hge : ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ ≤
        ‖((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1‖ := by
      have hsq : ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ ^ 2 ≤
          ‖((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hsc' : Real.sin r * Real.sin r + Real.cos r * Real.cos r = 1 := by
          simpa [sq] using Real.sin_sq_add_cos_sq r
        have hcos : Real.cos r ≤ 1 := Real.cos_le_one r
        have hdiff : ((1 + s) * Real.cos r - 1) * ((1 + s) * Real.cos r - 1) +
            (1 + s) * Real.sin r * ((1 + s) * Real.sin r) -
            ((Real.cos r - 1) * (Real.cos r - 1) + Real.sin r * Real.sin r) =
            s * (s + 2 * (1 - Real.cos r)) := by
          linear_combination (2 * s + s ^ 2) * hsc'
        have hnn : 0 ≤ s * (s + 2 * (1 - Real.cos r)) :=
          mul_nonneg hs (by linarith)
        linarith
      nlinarith [norm_nonneg (Complex.exp ((r : ℂ) * Complex.I) - 1),
        norm_nonneg (((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1)]
    have hsin : (2 / π) * (|r| / 2) ≤ Real.sin (|r| / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have h2 : (2 / π) * |r| = 2 * ((2 / π) * (|r| / 2)) := by ring
    have h3 : (2 / π) * |r| ≤ 2 * Real.sin (|r| / 2) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left hsin (by norm_num)
    exact h3.trans (hchord.symm.le.trans hge)
  · have hdecomp : ((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1 =
        (s : ℂ) * Complex.exp ((r : ℂ) * Complex.I) + (Complex.exp ((r : ℂ) * Complex.I) - 1) := by
      push_cast; ring
    rw [hdecomp]
    have h1 : ‖(s : ℂ) * Complex.exp ((r : ℂ) * Complex.I)‖ = s := by
      rw [norm_mul, Complex.norm_of_nonneg hs, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : 2 * Real.sin (|r| / 2) ≤ |r| := by
      have := Real.sin_le (show 0 ≤ |r| / 2 by positivity)
      linarith
    linarith [norm_add_le ((s : ℂ) * Complex.exp ((r : ℂ) * Complex.I))
      (Complex.exp ((r : ℂ) * Complex.I) - 1), h1, hchord, h2]

/-- Lemma 1 (resolvent identity): `P * v_θ = (t ζ / (z' - z)) • v_θ - (s / (z' - z)) • P`. -/
theorem lemma1_resolvent_identity {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    {T : B} {s t : ℝ} {z z' ζ : ℂ}
    (hz : z ∈ resolventSet ℂ T) (hz' : z' ∈ resolventSet ℂ T) (hne : z ≠ z') :
    (((t : ℂ) * ζ) • resolvent T z') * ((s : ℂ) • resolvent T z) =
      (((t : ℂ) * ζ) / (z' - z)) • ((s : ℂ) • resolvent T z) -
      ((s : ℂ) / (z' - z)) • (((t : ℂ) * ζ) • resolvent T z') := by
  have hsub : z' - z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hres := resolvent_mul_resolvent hz hz'
  have hcomm := resolvent_comm hz hz'
  have h1 : resolvent T z' * resolvent T z = (z' - z)⁻¹ • (resolvent T z - resolvent T z') := by
    rw [← hcomm, ← hres, smul_smul, inv_mul_cancel₀ hsub, one_smul]
  rw [smul_mul_smul_comm, h1, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- A finite set of angles is `s`-separated if distinct elements have angular distance `≥ s`. -/
def IsSeparated (s : ℝ) (E : Finset Real.Angle) : Prop :=
  ∀ θ ∈ E, ∀ φ ∈ E, θ ≠ φ → s ≤ angDist θ φ

theorem IsSeparated.subset {s : ℝ} {E₁ E : Finset Real.Angle} (h : IsSeparated s E)
    (hsub : E₁ ⊆ E) : IsSeparated s E₁ :=
  fun θ hθ φ hφ hne => h θ (hsub hθ) φ (hsub hφ) hne

/-- Canonical representative in `[0, 2π)` of an angle `θ : Real.Angle`. -/
def toIco (θ : Real.Angle) : ℝ :=
  if θ.toReal < 0 then θ.toReal + 2 * π else θ.toReal

theorem toIco_nonneg (θ : Real.Angle) : 0 ≤ toIco θ := by
  unfold toIco
  split_ifs with h
  · linarith [Real.Angle.neg_pi_lt_toReal θ, pi_pos]
  · exact not_lt.mp h

theorem toIco_lt_two_pi (θ : Real.Angle) : toIco θ < 2 * π := by
  unfold toIco
  split_ifs with h
  · linarith [pi_pos]
  · linarith [Real.Angle.toReal_le_pi θ, pi_pos]

theorem coe_toIco (θ : Real.Angle) : (toIco θ : Real.Angle) = θ := by
  unfold toIco
  split_ifs with h
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, Real.Angle.coe_toReal]
  · exact Real.Angle.coe_toReal θ

theorem toIco_injective : Function.Injective toIco := by
  intro θ φ h
  have := congrArg (fun x : ℝ => (x : Real.Angle)) h
  simpa [coe_toIco] using this

/-- Lemma 2 (Selection Lemma): every `s`-separated set `E` of size `J ≥ 680` admits a center
`φ`, length `ℓ ≥ s (J₁ - 1) ≥ s` with `85 ℓ < π`, and a partition `E = E₁ ⊔ E_M ⊔ E_f`
with `|E₁| = ⌊J / 340⌋ ≥ J / 510`, `angDist ≤ ℓ / 2` on `E₁`, `|E_f| ≥ J / 2`, and
`angDist ≥ 85 ℓ` on `E_f`. -/
theorem selection_lemma {s : ℝ} (hs : 0 < s) {E : Finset Real.Angle}
    (hsep : IsSeparated s E) (hJ : 680 ≤ E.card) :
    ∃ (φ : Real.Angle) (ℓ : ℝ) (E₁ E_M E_f : Finset Real.Angle),
      s * ((E.card / 340 : ℕ) - 1 : ℝ) ≤ ℓ ∧
      s ≤ ℓ ∧
      85 * ℓ < π ∧
      E₁ ⊆ E ∧ E_M ⊆ E ∧ E_f ⊆ E ∧
      Disjoint E₁ E_M ∧ Disjoint E₁ E_f ∧ Disjoint E_M E_f ∧
      (∀ θ, θ ∈ E ↔ θ ∈ E₁ ∨ θ ∈ E_M ∨ θ ∈ E_f) ∧
      E₁.card = E.card / 340 ∧
      2 ≤ E₁.card ∧
      (E.card : ℝ) / 510 ≤ (E₁.card : ℝ) ∧
      (E.card : ℝ) / 2 ≤ (E_f.card : ℝ) ∧
      (∀ θ ∈ E₁, angDist θ φ ≤ ℓ / 2) ∧
      (∀ θ ∈ E_f, 85 * ℓ ≤ angDist θ φ) := by
  classical
  set J := E.card with hJ_def
  set J₁ := J / 340 with hJ₁_def
  have hJpos : 0 < J := by omega
  have hJ₁_ge2 : 2 ≤ J₁ := by omega
  have hJ₁_lt : J₁ < J := by omega
  have h510 : (J : ℝ) / 510 ≤ (J₁ : ℝ) := by
    have hnat : J ≤ 510 * J₁ := by omega
    have hr : (J : ℝ) ≤ 510 * (J₁ : ℝ) := by exact_mod_cast hnat
    linarith
  -- Sort the representatives `toIco θ ∈ [0, 2π)` in strictly increasing order
  set S : Finset ℝ := E.image toIco
  have hScard : S.card = J := Finset.card_image_of_injective E toIco_injective
  let e : Fin J ≃o S := (S.orderIsoOfFin hScard)
  let a : Fin J → ℝ := fun i => (e i).val
  have ha_strict : StrictMono a := fun i j hij => e.strictMono hij
  have ha_mem : ∀ i : Fin J, a i ∈ S := fun i => (e i).property
  have ha_nn : ∀ i : Fin J, 0 ≤ a i := by
    intro i
    obtain ⟨θ, _, hθ⟩ := Finset.mem_image.mp (ha_mem i)
    rw [← hθ]; exact toIco_nonneg θ
  have ha_lt : ∀ i : Fin J, a i < 2 * π := by
    intro i
    obtain ⟨θ, _, hθ⟩ := Finset.mem_image.mp (ha_mem i)
    rw [← hθ]; exact toIco_lt_two_pi θ
  have ha_coe_mem : ∀ i : Fin J, (a i : Real.Angle) ∈ E := by
    intro i
    obtain ⟨θ, hθE, hθ⟩ := Finset.mem_image.mp (ha_mem i)
    rwa [← hθ, coe_toIco]
  have ha_coe_inj : Function.Injective (fun i : Fin J => (a i : Real.Angle)) := by
    intro i j hij
    dsimp only at hij
    obtain ⟨θ₁, _, hθ₁⟩ := Finset.mem_image.mp (ha_mem i)
    obtain ⟨θ₂, _, hθ₂⟩ := Finset.mem_image.mp (ha_mem j)
    have heq : θ₁ = θ₂ := by rwa [← hθ₁, ← hθ₂, coe_toIco, coe_toIco] at hij
    have hval : a i = a j := by rw [← hθ₁, ← hθ₂, heq]
    exact e.injective (Subtype.ext hval)
  -- Periodic lifting `aLift : ℕ → ℝ`
  let aLift : ℕ → ℝ := fun k => a ⟨k % J, Nat.mod_lt k hJpos⟩ + ((k / J : ℕ) : ℝ) * (2 * π)
  have haLift_shift : ∀ k : ℕ, aLift (k + J) = aLift k + 2 * π := by
    intro k
    simp only [aLift, Nat.add_mod_right, Nat.add_div_right _ hJpos]
    push_cast
    ring
  have haLift_coe : ∀ k : ℕ, (aLift k : Real.Angle) = (a ⟨k % J, Nat.mod_lt k hJpos⟩ : Real.Angle) := by
    intro k
    simp only [aLift, Real.Angle.coe_add]
    have h2pi : ((((k / J : ℕ) : ℝ) * (2 * π)) : Real.Angle) = 0 := by
      rw [show (((k / J : ℕ) : ℝ) * (2 * π)) = (k / J : ℕ) • (2 * π) by simp [nsmul_eq_mul],
        Real.Angle.coe_nsmul, Real.Angle.coe_two_pi, smul_zero]
    rw [h2pi, add_zero]
  have haLift_step_s : ∀ k : ℕ, s ≤ aLift (k + 1) - aLift k := by
    intro k
    have hne_mod : (k + 1) % J ≠ k % J := by
      by_cases hlt : k % J + 1 < J
      · have hmod : (k + 1) % J = k % J + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < J), Nat.mod_eq_of_lt hlt]
        omega
      · have hmod0 : k % J = J - 1 := by have := Nat.mod_lt k hJpos; omega
        have hmod1 : (k + 1) % J = 0 := by
          have hk := Nat.div_add_mod k J
          have h1 : k + 1 = J * (k / J + 1) := by rw [Nat.mul_succ]; omega
          rw [h1, Nat.mul_mod_right]
        omega
    have hne_ang : (aLift (k + 1) : Real.Angle) ≠ (aLift k : Real.Angle) := by
      rw [haLift_coe, haLift_coe]
      intro h
      have := ha_coe_inj h
      exact hne_mod (congrArg Fin.val this)
    have hpos_diff : 0 < aLift (k + 1) - aLift k := by
      by_cases hlt : k % J + 1 < J
      · have hmod : (k + 1) % J = k % J + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < J), Nat.mod_eq_of_lt hlt]
        have hdiv : (k + 1) / J = k / J := by
          have hk := Nat.div_add_mod k J
          have h1 : (k + 1) = J * (k / J) + (k % J + 1) := by omega
          rw [h1, Nat.mul_add_div hJpos, Nat.div_eq_of_lt hlt, add_zero]
        have hlt_a : a ⟨k % J, Nat.mod_lt k hJpos⟩ < a ⟨(k + 1) % J, Nat.mod_lt _ hJpos⟩ :=
          ha_strict (show (⟨k % J, _⟩ : Fin J) < ⟨(k + 1) % J, _⟩ by simp [Fin.lt_def, hmod])
        dsimp [aLift]
        rw [hdiv]
        linarith
      · have hmod0 : k % J = J - 1 := by have := Nat.mod_lt k hJpos; omega
        have hmod1 : (k + 1) % J = 0 := by
          have hk := Nat.div_add_mod k J
          have h1 : k + 1 = J * (k / J + 1) := by rw [Nat.mul_succ]; omega
          rw [h1, Nat.mul_mod_right]
        have hdiv1 : (k + 1) / J = k / J + 1 := by
          have hk := Nat.div_add_mod k J
          have h1 : k + 1 = J * (k / J + 1) := by rw [Nat.mul_succ]; omega
          rw [h1, Nat.mul_div_right _ hJpos]
        dsimp [aLift]
        rw [hdiv1]
        push_cast
        have h0 := ha_nn ⟨(k + 1) % J, Nat.mod_lt _ hJpos⟩
        have h1 := ha_lt ⟨k % J, Nat.mod_lt _ hJpos⟩
        linarith
    have hsep_k : s ≤ angDist (aLift (k + 1) : Real.Angle) (aLift k : Real.Angle) := by
      rw [haLift_coe, haLift_coe]
      exact hsep _ (ha_coe_mem _) _ (ha_coe_mem _) (by simpa [haLift_coe] using hne_ang)
    have hle_abs := angDist_coe_le_abs (aLift (k + 1)) (aLift k)
    rw [abs_of_pos hpos_diff] at hle_abs
    exact hsep_k.trans hle_abs
  have haLift_step_mul : ∀ k r : ℕ, (r : ℝ) * s ≤ aLift (k + r) - aLift k := by
    intro k r
    induction r with
    | zero => simp
    | succ r ih =>
      have h1 := haLift_step_s (k + r)
      have heq : aLift (k + (r + 1)) - aLift k =
          (aLift (k + r + 1) - aLift (k + r)) + (aLift (k + r) - aLift k) := by
        rw [Nat.add_assoc]; ring
      rw [heq]; push_cast; linarith
  have haLift_strict : StrictMono aLift := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    linarith [haLift_step_s k]
  -- Minimize arc length `L i = aLift (i + J₁ - 1) - aLift i` over `i : Fin J`
  let L : Fin J → ℝ := fun i => aLift (i.val + (J₁ - 1)) - aLift i.val
  have hne_fin : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJpos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ L hne_fin
  set ℓ := L i₀ with hℓ_def
  have hℓ_le : ∀ k : ℕ, ℓ ≤ aLift (k + (J₁ - 1)) - aLift k := by
    intro k
    have hmin := hi₀_min ⟨k % J, Nat.mod_lt k hJpos⟩ (Finset.mem_univ _)
    have heq : aLift (k + (J₁ - 1)) - aLift k = L ⟨k % J, Nat.mod_lt k hJpos⟩ := by
      have hk := Nat.div_add_mod k J
      have h1 : k = k % J + J * (k / J) := by omega
      have hshift : ∀ m q : ℕ, aLift (m + J * q) = aLift m + (q : ℝ) * (2 * π) := by
        intro m q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, ← Nat.add_assoc, haLift_shift, ih]
          push_cast; ring
      have hl : aLift (k + (J₁ - 1)) = aLift (k % J + (J₁ - 1)) + ((k / J : ℕ) : ℝ) * (2 * π) := by
        have : k + (J₁ - 1) = (k % J + (J₁ - 1)) + J * (k / J) := by omega
        rw [this, hshift]
      have hr : aLift k = aLift (k % J) + ((k / J : ℕ) : ℝ) * (2 * π) := by
        conv_lhs => rw [h1]
        exact hshift (k % J) (k / J)
      rw [hl, hr]; dsimp [L]; ring
    rw [heq]; exact hmin
  have hℓ_ge : s * ((J₁ : ℝ) - 1) ≤ ℓ := by
    have h1 := haLift_step_mul i₀.val (J₁ - 1)
    have hcast : ((J₁ - 1 : ℕ) : ℝ) = (J₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ J₁), Nat.cast_one]
    rw [hcast] at h1
    dsimp [ℓ, L]
    linarith
  have hℓ_ge_s : s ≤ ℓ := by
    have hJ1r : (2 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hJ₁_ge2
    nlinarith
  have hℓ_pos : 0 < ℓ := hs.trans_le hℓ_ge_s
  -- Averaging bound: `J * ℓ ≤ (J₁ - 1) * 2π`, hence `85 * ℓ < π`
  have hsum_L : ∑ i : Fin J, L i = ((J₁ - 1 : ℕ) : ℝ) * (2 * π) := by
    have htele : ∀ i : Fin J, L i = ∑ r ∈ Finset.range (J₁ - 1),
        (aLift (i.val + r + 1) - aLift (i.val + r)) := by
      intro i
      dsimp [L]
      have h := Finset.sum_range_sub (fun r => aLift (i.val + r)) (J₁ - 1)
      simpa [Nat.add_assoc] using h.symm
    simp_rw [htele]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range (J₁ - 1),
        ∑ i : Fin J, (aLift (i.val + r + 1) - aLift (i.val + r)) = 2 * π := by
      intro r _
      have hsum_fin : ∑ i : Fin J, (aLift (i.val + r + 1) - aLift (i.val + r)) =
          ∑ i ∈ Finset.range J, (aLift (i + r + 1) - aLift (i + r)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => aLift (i + r + 1) - aLift (i + r))]
      rw [hsum_fin]
      have h := Finset.sum_range_sub (fun i => aLift (i + r)) J
      have heq : (fun i => aLift (i + r + 1) - aLift (i + r)) =
          (fun i => aLift (i + 1 + r) - aLift (i + r)) := by
        ext i; congr 2; omega
      rw [heq, h, Nat.add_comm J r, haLift_shift, zero_add]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h85ℓ : 85 * ℓ < π := by
    have hJℓ : (J : ℝ) * ℓ ≤ ((J₁ - 1 : ℕ) : ℝ) * (2 * π) := by
      calc
        (J : ℝ) * ℓ = ∑ _i : Fin J, ℓ := by simp [nsmul_eq_mul]
        _ ≤ ∑ i : Fin J, L i := Finset.sum_le_sum fun i _ => hi₀_min i (Finset.mem_univ _)
        _ = ((J₁ - 1 : ℕ) : ℝ) * (2 * π) := hsum_L
    have hJ1_sub : ((J₁ - 1 : ℕ) : ℝ) < (J : ℝ) / 340 := by
      have h1 : J₁ - 1 < J₁ := by omega
      have h2 : 340 * J₁ ≤ J := Nat.mul_div_le J 340
      have h1r : ((J₁ - 1 : ℕ) : ℝ) < (J₁ : ℝ) := by exact_mod_cast h1
      have h2r : 340 * (J₁ : ℝ) ≤ (J : ℝ) := by exact_mod_cast h2
      linarith
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJpos
    have hprod : (J : ℝ) * ℓ < ((J : ℝ) / 340) * (2 * π) :=
      hJℓ.trans_lt (mul_lt_mul_of_pos_right hJ1_sub (by positivity))
    nlinarith [pi_pos]
  -- Define center `φ_r`, angle `φ`, and partition `E = E₁ ⊔ E_M ⊔ E_f`
  set φ_r : ℝ := aLift i₀.val + ℓ / 2
  set φ : Real.Angle := (φ_r : Real.Angle)
  let E₁ : Finset Real.Angle :=
    (Finset.range J₁).image (fun r => (aLift (i₀.val + r) : Real.Angle))
  let E_f : Finset Real.Angle := E.filter (fun θ => 85 * ℓ ≤ angDist θ φ)
  let E_M : Finset Real.Angle := (E \ E_f) \ E₁
  -- Properties of `E₁`
  have hE₁_sub : E₁ ⊆ E := by
    intro θ hθ
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hθ
    rw [haLift_coe]
    exact ha_coe_mem _
  have hE₁_card : E₁.card = J₁ := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range J₁
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      dsimp only at heq
      rw [haLift_coe, haLift_coe] at heq
      have hfin := ha_coe_inj heq
      have hmod : (i₀.val + r₁) % J = (i₀.val + r₂) % J := congrArg Fin.val hfin
      have hr₁_lt : r₁ < J := lt_trans hr₁ hJ₁_lt
      have hr₂_lt : r₂ < J := lt_trans hr₂ hJ₁_lt
      have hi := i₀.isLt
      have hsub1 : (i₀.val + r₁) % J = if i₀.val + r₁ < J then i₀.val + r₁ else i₀.val + r₁ - J := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [show i₀.val + r₁ = (i₀.val + r₁ - J) + J by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          omega
      have hsub2 : (i₀.val + r₂) % J = if i₀.val + r₂ < J then i₀.val + r₂ else i₀.val + r₂ - J := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [show i₀.val + r₂ = (i₀.val + r₂ - J) + J by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          omega
      rw [hsub1, hsub2] at hmod
      split_ifs at hmod <;> omega
  have hE₁_dist : ∀ θ ∈ E₁, angDist θ φ ≤ ℓ / 2 := by
    intro θ hθ
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hθ
    have hr' : r ≤ J₁ - 1 := by
      rw [Finset.mem_range] at hr; omega
    have hlo : aLift i₀.val ≤ aLift (i₀.val + r) := haLift_strict.monotone (Nat.le_add_right _ _)
    have hhi : aLift (i₀.val + r) ≤ aLift (i₀.val + (J₁ - 1)) :=
      haLift_strict.monotone (Nat.add_le_add_left hr' _)
    have habs : |aLift (i₀.val + r) - φ_r| ≤ ℓ / 2 := by
      rw [abs_le]
      dsimp [φ_r, ℓ, L] at *
      constructor <;> linarith
    exact (angDist_coe_le_abs (aLift (i₀.val + r)) φ_r).trans habs
  -- Properties of `E_f`: count `E_near = E \ E_f` using 170 half-open intervals of length `ℓ`
  have hE_f_sub : E_f ⊆ E := Finset.filter_subset _ _
  have hE_f_dist : ∀ θ ∈ E_f, 85 * ℓ ≤ angDist θ φ := fun θ hθ => (Finset.mem_filter.mp hθ).2
  have hdisj_1f : Disjoint E₁ E_f := by
    rw [Finset.disjoint_left]
    intro θ h1 hf
    have d1 := hE₁_dist θ h1
    have df := hE_f_dist θ hf
    linarith
  have hE_M_sub : E_M ⊆ E := (Finset.sdiff_subset).trans Finset.sdiff_subset
  have hdisj_1M : Disjoint E₁ E_M := Finset.disjoint_sdiff
  have hdisj_Mf : Disjoint E_M E_f := by
    rw [Finset.disjoint_left]
    intro θ hM hf
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hM).1).2 hf
  have hunion : ∀ θ, θ ∈ E ↔ θ ∈ E₁ ∨ θ ∈ E_M ∨ θ ∈ E_f := by
    intro θ
    simp only [E_M, Finset.mem_sdiff]
    constructor
    · intro hE
      by_cases hf : θ ∈ E_f
      · exact Or.inr (Or.inr hf)
      · by_cases h1 : θ ∈ E₁
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨⟨hE, hf⟩, h1⟩)
    · rintro (h1 | ⟨⟨hE, _⟩, _⟩ | hf)
      · exact hE₁_sub h1
      · exact hE
      · exact hE_f_sub hf
  -- Bound `(E \ E_f).card ≤ 170 * J₁`
  have hnear_card : (E \ E_f).card ≤ 170 * J₁ := by
    set E_near := E \ E_f
    -- Every `θ ∈ E_near` has `angDist θ φ < 85 * ℓ < π`, so `φ_r + (θ - φ).toReal ∈ (φ_r - 85ℓ, φ_r + 85ℓ)`
    -- and equals `aLift k` for some unique `k ∈ ℕ`!
    -- Even better: shift by `2π` if needed so `φ_r + (θ - φ).toReal + 2π ≥ 0`.
    have hφ_r_nn : 0 ≤ φ_r := by
      have : 0 ≤ aLift i₀.val := by
        dsimp [aLift]
        have h0 := ha_nn ⟨i₀.val % J, Nat.mod_lt _ hJpos⟩
        positivity
      dsimp [φ_r]
      linarith
    -- Every `θ ∈ E` equals `(aLift k : Real.Angle)` with `aLift k ∈ [φ_r + 2π - 85ℓ, φ_r + 2π + 85ℓ)`
    -- for a unique `k` whenever `angDist θ φ < 85ℓ`.
    let liftNear (θ : Real.Angle) : ℝ := φ_r + 2 * π + (θ - φ).toReal
    have hlift_mem_aLift : ∀ θ ∈ E_near, ∃ k : ℕ, aLift k = liftNear θ := by
      intro θ hθ
      have hθE : θ ∈ E := (Finset.mem_sdiff.mp hθ).1
      have hdist : angDist θ φ < 85 * ℓ := by
        have hnf : θ ∉ E_f := (Finset.mem_sdiff.mp hθ).2
        simp only [E_f, Finset.mem_filter, not_and, not_le] at hnf
        exact hnf hθE
      have htoIco : toIco θ ∈ S := Finset.mem_image_of_mem toIco hθE
      let i : Fin J := e.symm ⟨toIco θ, htoIco⟩
      have hai : a i = toIco θ := by simp [a, i]
      have hdiff_coe : ((liftNear θ - a i : ℝ) : Real.Angle) = 0 := by
        simp only [liftNear, Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_two_pi,
          add_zero, Real.Angle.coe_toReal, hai, coe_toIco]
        change (φ + (θ - φ) - θ : Real.Angle) = 0
        abel
      obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.mp hdiff_coe
      rw [zsmul_eq_mul] at hm
      -- Show `m ≥ 0` because `liftNear θ ≥ 2π - 85ℓ > π` and `a i < 2π`
      have hln_gt : π < liftNear θ := by
        have h1 : -85 * ℓ < (θ - φ).toReal := by
          have := abs_lt.mp hdist; linarith
        dsimp [liftNear]
        linarith
      have hdiff_gt : -π < liftNear θ - a i := by linarith [ha_lt i]
      have hm_nn : 0 ≤ m := by
        by_contra hneg
        have hm_le : m ≤ -1 := by omega
        have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast hm_le
        have : (m : ℝ) * (2 * π) ≤ -(2 * π) := by nlinarith [pi_pos]
        linarith
      lift m to ℕ using hm_nn
      refine ⟨i.val + J * m, ?_⟩
      have hmod : (i.val + J * m) % J = i.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      have hdiv : (i.val + J * m) / J = m := by
        rw [Nat.add_mul_div_left _ _ hJpos, Nat.div_eq_of_lt i.isLt, zero_add]
      dsimp [aLift]
      simp only [hmod, hdiv]
      push_cast at hm
      linarith
    -- Assign each `θ ∈ E_near` to one of 170 buckets `m ∈ Fin 170` via `⌊(liftNear θ - (φ_r + 2π - 85ℓ)) / ℓ⌋`
    let base := φ_r + 2 * π - 85 * ℓ
    let bucket (θ : Real.Angle) : ℕ := Nat.floor ((liftNear θ - base) / ℓ)
    have hbucket_lt : ∀ θ ∈ E_near, bucket θ < 170 := by
      intro θ hθ
      have hnf : θ ∉ E_f := (Finset.mem_sdiff.mp hθ).2
      have hθE : θ ∈ E := (Finset.mem_sdiff.mp hθ).1
      simp only [E_f, Finset.mem_filter, not_and, not_le] at hnf
      have hdist : |(θ - φ).toReal| < 85 * ℓ := hnf hθE
      have hlt : (liftNear θ - base) / ℓ < 170 := by
        rw [div_lt_iff₀ hℓ_pos]
        have := (abs_lt.mp hdist).2
        dsimp [liftNear, base]
        linarith
      exact (Nat.floor_lt (by
        apply div_nonneg _ hℓ_pos.le
        have := (abs_lt.mp hdist).1
        dsimp [liftNear, base]
        linarith)).mpr hlt
    -- Each bucket contains at most `J₁` elements of `E_near`
    have hbucket_card : ∀ m ∈ Finset.range 170,
        (E_near.filter (fun θ => bucket θ = m)).card ≤ J₁ := by
      intro m _
      set B := E_near.filter (fun θ => bucket θ = m)
      -- Choose `k(θ)` with `aLift (k θ) = liftNear θ` for each `θ ∈ B`
      choose kFn hkFn using fun (θ : {x // x ∈ B}) =>
        hlift_mem_aLift θ.val (Finset.mem_filter.mp θ.property).1
      let Kset : Finset ℕ := B.attach.image kFn
      have hKcard : Kset.card = B.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro x y hxy
          have hln : liftNear x.val = liftNear y.val := by
            rw [← hkFn x, ← hkFn y, hxy]
          have htr : (x.val - φ).toReal = (y.val - φ).toReal := by
            dsimp [liftNear] at hln; linarith
          have hsub : x.val - φ = y.val - φ := by
            rw [← Real.Angle.coe_toReal (x.val - φ), ← Real.Angle.coe_toReal (y.val - φ), htr]
          exact Subtype.ext (by have := congrArg (· + φ) hsub; simpa using this)
      rw [← hKcard]
      by_contra hgt
      push Not at hgt
      have hKne : Kset.Nonempty := Finset.card_pos.mp (by omega)
      set kmin := Kset.min' hKne
      set kmax := Kset.max' hKne
      have hk_range : ∀ x ∈ Kset, kmin ≤ x ∧ x ≤ kmax :=
        fun x hx => ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
      have hKsub : Kset ⊆ Finset.Icc kmin kmax := fun x hx => Finset.mem_Icc.mpr (hk_range x hx)
      have hcard_le : Kset.card ≤ kmax + 1 - kmin := by
        have := Finset.card_le_card hKsub
        simpa [Nat.card_Icc] using this
      have hk_gap : kmin + J₁ ≤ kmax := by omega
      -- Both `aLift kmin` and `aLift kmax` lie in `[base + m * ℓ, base + (m + 1) * ℓ)`
      have hbounds : ∀ k ∈ Kset, base + (m : ℝ) * ℓ ≤ aLift k ∧ aLift k < base + ((m : ℝ) + 1) * ℓ := by
        intro k hk
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
        rw [hkFn x]
        have hxB : x.val ∈ B := x.property
        have hbm : bucket x.val = m := (Finset.mem_filter.mp hxB).2
        have hnf : x.val ∉ E_f := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).2
        have hθE : x.val ∈ E := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).1
        simp only [E_f, Finset.mem_filter, not_and, not_le] at hnf
        have hdist : |(x.val - φ).toReal| < 85 * ℓ := hnf hθE
        have hnn : 0 ≤ (liftNear x.val - base) / ℓ := by
          apply div_nonneg _ hℓ_pos.le
          have := (abs_lt.mp hdist).1
          dsimp [liftNear, base]; linarith
        have hlo : (m : ℝ) ≤ (liftNear x.val - base) / ℓ := by
          rw [← hbm]; exact Nat.floor_le hnn
        have hhi : (liftNear x.val - base) / ℓ < (m : ℝ) + 1 := by
          rw [← hbm]; exact Nat.lt_floor_add_one _
        rw [le_div_iff₀ hℓ_pos] at hlo
        rw [div_lt_iff₀ hℓ_pos] at hhi
        constructor <;> linarith
      have hlo := (hbounds kmin (Finset.min'_mem Kset hKne)).1
      have hhi := (hbounds kmax (Finset.max'_mem Kset hKne)).2
      have hgap1 : aLift (kmin + (J₁ - 1)) < aLift kmax :=
        haLift_strict (by omega : kmin + (J₁ - 1) < kmax)
      have hgap2 : ℓ ≤ aLift (kmin + (J₁ - 1)) - aLift kmin := hℓ_le kmin
      linarith
    -- Sum bucket sizes over `m ∈ Finset.range 170`
    have hpart : E_near.card = ∑ m ∈ Finset.range 170, (E_near.filter (fun θ => bucket θ = m)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext θ
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hθ; exact ⟨bucket θ, hbucket_lt θ hθ, hθ, rfl⟩
        · rintro ⟨_, _, hθ, _⟩; exact hθ
      · intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro θ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc
      ∑ m ∈ Finset.range 170, (E_near.filter (fun θ => bucket θ = m)).card
          ≤ ∑ _m ∈ Finset.range 170, J₁ := Finset.sum_le_sum hbucket_card
      _ = 170 * J₁ := by simp
  have hEf_card : (J : ℝ) / 2 ≤ (E_f.card : ℝ) := by
    have hcard_add : (E \ E_f).card + E_f.card = J := Finset.card_sdiff_add_card_eq_card hE_f_sub
    have h2 : J ≤ 2 * E_f.card := by omega
    have hr : (J : ℝ) ≤ 2 * (E_f.card : ℝ) := by exact_mod_cast h2
    linarith
  exact ⟨φ, ℓ, E₁, E_M, E_f, hℓ_ge, hℓ_ge_s, h85ℓ, hE₁_sub, hE_M_sub, hE_f_sub,
    hdisj_1M, hdisj_1f, hdisj_Mf, hunion, hE₁_card, hE₁_card.symm ▸ hJ₁_ge2,
    hE₁_card.symm ▸ h510, hEf_card, hE₁_dist, hE_f_dist⟩

/-- Telescoping harmonic sum bound: `∑_{k=0}^{J-1} 1 / (85 + k) ≤ log (1 + J / 84)`. -/
theorem harmonic_sum_le_log (J : ℕ) :
    ∑ k ∈ Finset.range J, (1 : ℝ) / (85 + (k : ℝ)) ≤ Real.log (1 + (J : ℝ) / 84) := by
  have hstep : ∀ k : ℕ, (1 : ℝ) / (85 + (k : ℝ)) ≤
      Real.log (85 + (k : ℝ)) - Real.log (84 + (k : ℝ)) := by
    intro k
    have h1 : (0 : ℝ) < 85 + (k : ℝ) := by positivity
    have h2 : (0 : ℝ) < 84 + (k : ℝ) := by positivity
    rw [← Real.log_div h1.ne' h2.ne']
    have hle := Real.one_sub_inv_le_log_of_pos (div_pos h1 h2)
    have heq : 1 - ((85 + (k : ℝ)) / (84 + (k : ℝ)))⁻¹ = 1 / (85 + (k : ℝ)) := by
      field_simp [h1.ne', h2.ne']
      ring
    rwa [heq] at hle
  calc
    ∑ k ∈ Finset.range J, (1 : ℝ) / (85 + (k : ℝ))
        ≤ ∑ k ∈ Finset.range J, (Real.log (84 + ((k + 1 : ℕ) : ℝ)) - Real.log (84 + (k : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := hstep k
          have harg : (84 : ℝ) + ((k + 1 : ℕ) : ℝ) = 85 + (k : ℝ) := by push_cast; ring
          rw [harg]
          exact h1
    _ = Real.log (84 + (J : ℝ)) - Real.log 84 := by
          have := Finset.sum_range_sub (fun k : ℕ => Real.log (84 + (k : ℝ))) J
          simpa using this
    _ = Real.log (1 + (J : ℝ) / 84) := by
          rw [← Real.log_div (by positivity) (by norm_num)]
          congr 1
          field_simp

/-- Harmonic sum bound over a far `s`-separated set `E_f`: splitting into the two halves of
the circle around `φ` yields `∑_{θ ∈ E_f} s / angDist θ φ ≤ 2 log (1 + J / 84)`. -/
theorem far_harmonic_sum_le {s : ℝ} (hs : 0 < s) {φ : Real.Angle}
    {E_f : Finset Real.Angle} {J : ℕ} (hsep : IsSeparated s E_f) (hcard : E_f.card ≤ J)
    (hfar : ∀ θ ∈ E_f, 85 * s ≤ angDist θ φ) :
    ∑ θ ∈ E_f, s / angDist θ φ ≤ 2 * Real.log (1 + (J : ℝ) / 84) := by
  classical
  -- Helper for a single side: given `F : Finset ℝ` of `m ≤ J` points in `[85 * s, ∞)`
  -- with pairwise distance `≥ s`, `∑ x ∈ F, s / x ≤ log (1 + J / 84)`.
  have hside : ∀ (F : Finset ℝ), F.card ≤ J →
      (∀ x ∈ F, 85 * s ≤ x) →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → s ≤ |x - y|) →
      ∑ x ∈ F, s / x ≤ Real.log (1 + (J : ℝ) / 84) := by
    intro F hFc hF85 hFsep
    set m := F.card
    let e := F.orderIsoOfFin rfl
    let b : Fin m → ℝ := fun i => (e i).val
    have hb_strict : StrictMono b := fun i j hij => e.strictMono hij
    have hb_step : ∀ k (hk : k + 1 < m), b ⟨k, by omega⟩ + s ≤ b ⟨k + 1, hk⟩ := by
      intro k hk
      have hlt : b ⟨k, by omega⟩ < b ⟨k + 1, hk⟩ :=
        hb_strict (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
      have hsep_k := hFsep _ (e ⟨k + 1, hk⟩).property _ (e ⟨k, by omega⟩).property hlt.ne'
      rw [abs_of_pos (sub_pos.mpr hlt)] at hsep_k
      linarith
    have hb_ge : ∀ k (hk : k < m), (85 + (k : ℝ)) * s ≤ b ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        simpa using hF85 _ (e ⟨0, hk⟩).property
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hb_step k hk
        push_cast; linarith
    have hsum_eq : ∑ x ∈ F, s / x = ∑ i : Fin m, s / b i := by
      rw [← Finset.sum_coe_sort F (fun x => s / x)]
      exact (Fintype.sum_equiv e.toEquiv (fun i => s / b i) (fun x => s / x.val) (fun _ => rfl)).symm
    rw [hsum_eq]
    calc
      ∑ i : Fin m, s / b i
          ≤ ∑ i : Fin m, (1 : ℝ) / (85 + (i.val : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hge := hb_ge i.val i.isLt
            have hpos : 0 < (85 + (i.val : ℝ)) * s := by positivity
            rw [div_le_div_iff₀ (hpos.trans_le hge) (by positivity)]
            nlinarith
      _ = ∑ k ∈ Finset.range m, (1 : ℝ) / (85 + (k : ℝ)) :=
            Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / (85 + (k : ℝ))) m
      _ ≤ ∑ k ∈ Finset.range J, (1 : ℝ) / (85 + (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hFc) (fun _ _ _ => by positivity)
      _ ≤ Real.log (1 + (J : ℝ) / 84) := harmonic_sum_le_log J
  -- Split `E_f` into `E_pos = {θ | 0 ≤ (θ - φ).toReal}` and `E_neg = {θ | (θ - φ).toReal < 0}`
  set E_pos := E_f.filter (fun θ => 0 ≤ (θ - φ).toReal)
  set E_neg := E_f.filter (fun θ => ¬ (0 ≤ (θ - φ).toReal))
  have hsplit : ∑ θ ∈ E_f, s / angDist θ φ =
      ∑ θ ∈ E_pos, s / angDist θ φ + ∑ θ ∈ E_neg, s / angDist θ φ :=
    (Finset.sum_filter_add_sum_filter_not E_f (fun θ => 0 ≤ (θ - φ).toReal) _).symm
  rw [hsplit]
  have hpos_bound : ∑ θ ∈ E_pos, s / angDist θ φ ≤ Real.log (1 + (J : ℝ) / 84) := by
    let f : Real.Angle → ℝ := fun θ => (θ - φ).toReal
    have hinj : Set.InjOn f E_pos := by
      intro θ₁ _ θ₂ _ h
      dsimp only [f] at h
      have hsub : θ₁ - φ = θ₂ - φ := by
        rw [← Real.Angle.coe_toReal (θ₁ - φ), ← Real.Angle.coe_toReal (θ₂ - φ), h]
      have := congrArg (· + φ) hsub; simpa using this
    have hsum : ∑ θ ∈ E_pos, s / angDist θ φ = ∑ x ∈ E_pos.image f, s / x := by
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hnn := (Finset.mem_filter.mp hθ).2
      simp [angDist, f, abs_of_nonneg hnn]
    rw [hsum]
    refine hside (E_pos.image f) ((Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans hcard)) ?_ ?_
    · intro x hx
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hx
      have hθf := (Finset.mem_filter.mp hθ).1
      have hnn := (Finset.mem_filter.mp hθ).2
      simpa [angDist, f, abs_of_nonneg hnn] using hfar θ hθf
    · intro x hx y hy hne
      obtain ⟨θ₁, hθ₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨θ₂, hθ₂, rfl⟩ := Finset.mem_image.mp hy
      have hθne : θ₁ ≠ θ₂ := fun h => hne (by rw [h])
      have h1 := hsep θ₁ (Finset.mem_filter.mp hθ₁).1 θ₂ (Finset.mem_filter.mp hθ₂).1 hθne
      have h2 : angDist θ₁ θ₂ = angDist (f θ₁ : Real.Angle) (f θ₂ : Real.Angle) := by
        simp only [angDist, f, Real.Angle.coe_toReal]
        congr 2; abel
      rw [h2] at h1
      exact h1.trans (angDist_coe_le_abs (f θ₁) (f θ₂))
  have hneg_bound : ∑ θ ∈ E_neg, s / angDist θ φ ≤ Real.log (1 + (J : ℝ) / 84) := by
    let g : Real.Angle → ℝ := fun θ => -((θ - φ).toReal)
    have hinj : Set.InjOn g E_neg := by
      intro θ₁ _ θ₂ _ h
      have htr : (θ₁ - φ).toReal = (θ₂ - φ).toReal := neg_inj.mp h
      have hsub : θ₁ - φ = θ₂ - φ := by
        rw [← Real.Angle.coe_toReal (θ₁ - φ), ← Real.Angle.coe_toReal (θ₂ - φ), htr]
      have := congrArg (· + φ) hsub; simpa using this
    have hsum : ∑ θ ∈ E_neg, s / angDist θ φ = ∑ x ∈ E_neg.image g, s / x := by
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hlt : (θ - φ).toReal < 0 := not_le.mp (Finset.mem_filter.mp hθ).2
      simp [angDist, g, abs_of_neg hlt]
    rw [hsum]
    refine hside (E_neg.image g) ((Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans hcard)) ?_ ?_
    · intro x hx
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hx
      have hθf := (Finset.mem_filter.mp hθ).1
      have hlt : (θ - φ).toReal < 0 := not_le.mp (Finset.mem_filter.mp hθ).2
      simpa [angDist, g, abs_of_neg hlt] using hfar θ hθf
    · intro x hx y hy hne
      obtain ⟨θ₁, hθ₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨θ₂, hθ₂, rfl⟩ := Finset.mem_image.mp hy
      have hθne : θ₁ ≠ θ₂ := fun h => hne (by rw [h])
      have h1 := hsep θ₁ (Finset.mem_filter.mp hθ₁).1 θ₂ (Finset.mem_filter.mp hθ₂).1 hθne
      have h2 : angDist θ₁ θ₂ = angDist (g θ₁ : Real.Angle) (g θ₂ : Real.Angle) := by
        simp only [angDist, g, Real.Angle.coe_neg, Real.Angle.coe_toReal]
        rw [show -(θ₁ - φ) - -(θ₂ - φ) = -(θ₁ - θ₂) by abel]
        exact (Real.Angle.abs_toReal_neg _).symm
      rw [h2] at h1
      exact h1.trans (angDist_coe_le_abs (g θ₁) (g θ₂))
  linarith

end Nikolski
