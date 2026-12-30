import SecantCubic.JointTail

/-!
# Ordered tests across colors

Split off one permutation at a time. Conditioning the other colors only
removes spectator coordinates, so the error estimate for a single letter
is applied to the original vector, not a previously conditioned state.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Selection SignedModel
open scoped Classical

variable {κ : CubicFormat} {p t : ℕ} {ι : Type}

abbrev Rules (κ : CubicFormat) (p : ℕ) :=
  (c : κ.Color) → Fin (Length p c) → Finset (Fin (Length p c))

def test (t : ℕ) (R : Rules κ p) (F : Space κ p ι) : Space κ p ι :=
  fun σ => if ∀ c, σ c ∈ wordEvent (suffixSet (Length p c) (Length t c)) (R c)
           then F σ else 0

abbrev Rest (p : ℕ) (c : κ.Color) :=
  (d : {d : κ.Color // d ≠ c}) → Perm (Fin (Length p d.val))

def split (p : ℕ) (c : κ.Color) :
    Labels κ p ≃ Perm (Fin (Length p c)) × Rest p c :=
  Equiv.piSplitAt c (fun d => Perm (Fin (Length p d)))

def slice (c : κ.Color) : Space κ p ι →ₗ[ℂ] Fibres (Length p c) (Rest p c × ι) where
  toFun F π j := F ((split p c).symm (π,j.1)) j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_translate (c : κ.Color) (π τ : Perm (Fin (Length p c))) (F : Space κ p ι) :
    slice c (translate c π F) τ = slice c F (τ * π) := by
  funext j
  have he : (split p c).symm (τ,j.1) * shift c π =
      (split p c).symm (τ * π,j.1) := by
    funext d
    by_cases hd : d = c
    · subst d; simp [split,shift,Equiv.piSplitAt_symm_apply]
    · simp [split,shift,Equiv.piSplitAt_symm_apply,hd]
  change F (_ * shift c π) j.2 = F _ j.2
  rw [he]

variable [Fintype ι]

theorem slice_mass (c : κ.Color) (F : Space κ p ι) :
    energy (slice c F) = massSq F := by
  rw [energy_sq,massSq,← Equiv.sum_comp (split p c).symm,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

def keepOthers (t : ℕ) (R : Rules κ p) (c : κ.Color) (τ : Rest p c) : Prop :=
  ∀ d, τ d ∈ wordEvent (suffixSet (Length p d.val) (Length t d.val)) (R d.val)

def mask (t : ℕ) (R : Rules κ p) (c : κ.Color) :
    Fibres (Length p c) (Rest p c × ι) →ₗ[ℂ] Fibres (Length p c) (Rest p c × ι) where
  toFun F π j := if keepOthers t R c j.1 then F π j else 0
  map_add' F G := by funext π j; simp; split <;> simp
  map_smul' z F := by funext π j; simp

theorem mask_energy (R : Rules κ p) (c : κ.Color) (F : Fibres (Length p c) (Rest p c × ι)) :
    energy (mask t R c F) ≤ energy F := by
  rw [energy_sq,energy_sq]
  refine sum_le_sum fun π _ => sum_le_sum fun j _ => ?_
  simp only [mask,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> simp

omit [Fintype ι] in
theorem slice_test (R : Rules κ p) (c : κ.Color) (F : Space κ p ι) :
    slice c (test t R F) =
    mask t R c (restrictTo (wordEvent (suffixSet (Length p c) (Length t c)) (R c))
      (slice c F)) := by
  funext π j
  let σ := (split p c).symm (π,j.1)
  have he : (∀ d, σ d ∈ wordEvent (suffixSet (Length p d) (Length t d)) (R d)) ↔
      keepOthers t R c j.1 ∧ π ∈ wordEvent (suffixSet (Length p c) (Length t c)) (R c) := by
    constructor
    · intro h
      exact ⟨fun d => by simpa [σ,split,piSplitAt_symm_apply,d.property] using h d.val,
        by simpa [σ,split,piSplitAt_symm_apply] using h c⟩
    · rintro ⟨h,hc⟩ d
      by_cases hd : d = c
      · subst d; simpa [σ,split,piSplitAt_symm_apply] using hc
      · simpa [σ,split,piSplitAt_symm_apply,hd] using h ⟨d,hd⟩
  change test t R F σ j.2 = _
  unfold test
  simp only [he,mask,LinearMap.coe_mk,AddHom.coe_mk,restrictTo]
  split_ifs <;> first | rfl | simp_all

omit [Fintype ι] in
theorem slice_defect (R : Rules κ p) (k : Head κ p t) (F : Space κ p ι) (a : ℝ) :
    let X := restrictTo (wordEvent (suffixSet (Length p k.1) (Length t k.1)) (R k.1))
      (slice k.1 F)
    slice k.1 (defect (test t R F) k a) =
      mask t R k.1 (partialStar (earlier k.2.val) k.2.val X - (a : ℂ) • X) := by
  intro X
  rw [defect,map_sub,map_smul,map_sum,slice_test,map_sub,map_smul]
  congr 1
  funext π j
  simp only [Finset.sum_apply,slice_translate,slice_test,mask,LinearMap.coe_mk,
    AddHom.coe_mk,partialStar]
  split <;> simp [X]

def letterError (R : Rules κ p) (k : Head κ p t) (F : Space κ p ι) (a : ℝ) :=
  let V := testLetter (R k.1 k.2.val) k.2.val (slice k.1 F)
  energy (starAction k.2.val V - (a : ℂ) • V)

theorem test_error (R : Rules κ p) (k : Head κ p t) (F : Space κ p ι) (a : ℝ) :
    massSq (defect (test t R F) k a) ≤ 4 * letterError R k F a +
      6 * ((suffixSet (Length p k.1) (Length t k.1)).card : ℝ)^2 * massSq F := by
  rw [← slice_mass k.1,slice_defect,← slice_mass k.1 F]
  refine (mask_energy _ _ _).trans
    (word_error _ (R k.1) ?_ k.2.val k.2.property (slice k.1 F) a)
  simp only [suffixSet,mem_filter,mem_univ,true_and,not_le,Fin.lt_def]
  exact fun _ ha _ hk => lt_of_lt_of_le ha hk

end SecantCubic.Cut
