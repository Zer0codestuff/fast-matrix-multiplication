import SecantCubic.SignedProduct

/-!
# Position symmetries and norm bounds for the joint model
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Selection SignedModel
open scoped Classical

variable {κ : CubicFormat} {p : ℕ} {D : κ.Color → ℕ} {ι : Type}

def labelsOf (π : Action κ p) : Labels κ p :=
  fun c => (Selection.slotOrder p c).permCongr (π c)

theorem positions_labels (π : Action κ p) : positionsOf (labelsOf π) = π := by
  funext c
  simp [positionsOf,labelsOf,← Equiv.permCongr_symm]

variable (M : Model κ p D ι)

theorem Model.all_labels (σ τ : Labels κ p) (f : CubicForm κ D (Fin p)) :
    M.map (act (positionsOf τ) f) σ = M.map f (σ * τ) := by
  suffices ∀ A : Finset κ.Color, (∀ c ∉ A, τ c = 1) →
      M.map (act (positionsOf τ) f) σ = M.map f (σ * τ) from
    this univ (by simp)
  intro A
  induction A using Finset.induction_on generalizing τ f with
  | empty =>
    intro h
    have h1 : τ = 1 := funext fun c => h c (notMem_empty _)
    have h2 : act (positionsOf (1 : Labels κ p)) f = f := by
      funext w
      apply congrArg f
      funext c a
      simp [moveCubicWord,positionsOf,permCongr_apply]
    rw [h1,h2,mul_one]
  | @insert c A hc ih =>
    intro h
    let τ' := Function.update τ c 1
    have ha (d) (hd : d ∉ A) : τ' d = 1 := by
      by_cases he : d = c
      · subst d; simp [τ']
      · rw [show τ' d = τ d from Function.update_of_ne he _ _]
        exact h d (by simp [he,hd])
    have he : τ' * shift c (τ c) = τ := by
      funext d
      by_cases hd : d = c
      · subst d; simp [τ',shift]
      · simp [τ',shift,hd]
    have e : act (positionsOf τ) f = act (positionsOf τ')
        (strandRep (Selection.slotOrder p c) D (τ c) f) := by
      funext w
      change f _ = f (moveCubicWord (singleAction (Selection.slotOrder p c) (τ c))
        (moveCubicWord (positionsOf τ') w))
      rw [moveCubicWord_mul]
      congr 2
      funext d
      by_cases hd : d = c
      · subst d
        simp [τ',positionsOf,singleAction]
        ext x <;> simp [permCongr_apply]
      · simp [τ',positionsOf,singleAction,hd]
    rw [e,ih τ' _ ha,M.equivariant]
    change M.map f (σ * τ' * shift c (τ c)) = _
    rw [mul_assoc,he]

theorem Model.move (π : Action κ p) (f : CubicForm κ D (Fin p)) (σ : Labels κ p) :
    M.map (act π f) σ = M.map f (σ * labelsOf π) := by
  simpa only [positions_labels] using M.all_labels σ (labelsOf π) f

theorem move_position (c : κ.Color) (a b : Fin (Length p c)) {f : CubicForm κ D (Fin p)}
    (hf : CubicInv f) : ∃ π : Action κ p, labelsOf π c a = b ∧ act π f = f := by
  let e := Selection.slotOrder p c
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨k,l⟩,rfl⟩ := e.surjective b
  let τ : Action κ p := slotPerm (swap i k)
  let γ : Action κ p := internalPerm (fun _ => Function.update
    (1 : (d : κ.Color) → Perm (Fin (κ.mult d))) c (swap j l))
  refine ⟨fun d => τ d * γ d,?_,?_⟩
  · change e.permCongr _ (e (i,j)) = _
    simp [permCongr_apply,τ,γ,slotPerm,internalPerm]
  · funext w
    change f (moveCubicWord (fun d => τ d * γ d) w) = f w
    rw [← moveCubicWord_mul]
    exact (hf.2 _ _).trans (hf.1 _ _)

variable [Fintype ι]

theorem Model.transitive {f : CubicForm κ D (Fin p)} (hf : CubicInv f)
    (c : κ.Color) (a : Fin (Length p c)) : TransitiveAt (slice c (M.map f)) a := by
  intro b
  obtain ⟨π,ha,hπ⟩ := move_position c a b hf
  let τ := labelsOf π
  let ρ : Rest p c := fun d => τ d.val
  let e : Perm (Rest p c × ι) := Equiv.prodCongr (Equiv.mulRight ρ⁻¹) (Equiv.refl _)
  let U : (Rest p c × ι → ℂ) →ₗ[ℂ] (Rest p c × ι → ℂ) :=
    { toFun := fun x => x ∘ e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨τ c,U,ha,fun x => Fintype.sum_equiv e _ _ fun _ => rfl,?_⟩
  intro σ
  funext ⟨s,i⟩
  have he : (split p c).symm (σ,s * ρ⁻¹) * τ = (split p c).symm (σ * τ c,s) := by
    funext d
    by_cases hd : d = c
    · subst d; simp [split,piSplitAt_symm_apply]
    · simp [split,piSplitAt_symm_apply,hd,ρ,mul_assoc]
  change M.map f ((split p c).symm (σ * τ c,s)) i =
    M.map f ((split p c).symm (σ,s * ρ⁻¹)) i
  rw [← he,show τ = labelsOf π from rfl,← M.move,hπ]

theorem Model.project_bound (f : CubicForm κ D (Fin p)) (S : Finset (Fin p)) :
    massSq (M.map (cubicProject S f)) ≤ massSq (M.map f) := by
  let G := GroupAt κ S
  let n := Fintype.card G
  have hp : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : cubicProject S f = (n : ℂ)⁻¹ • ∑ π : G, act (blockPerm S π) f := by
    funext w
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rfl
  have hb (σ : Labels κ p) (i : ι) :
      ‖M.map (cubicProject S f) σ i‖^2 ≤
        (n : ℝ)⁻¹ * ∑ π : G, ‖M.map f (σ * labelsOf (blockPerm S π)) i‖^2 := by
    simp only [he,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,M.move,
      norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
    have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1 : ℝ))
      (fun π => ‖M.map f (σ * labelsOf (blockPerm S π)) i‖)
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le _ _) 2).trans hs) (sq_nonneg _)).trans_eq ?_
    unfold n
    field_simp
  refine (sum_le_sum fun σ _ => sum_le_sum fun i _ => hb σ i).trans_eq ?_
  simp_rw [← Finset.mul_sum,sum_comm (s := (univ : Finset ι)) (t := (univ : Finset G))]
  rw [sum_comm (t := (univ : Finset G))]
  have hs (π : G) :
      ∑ σ, ∑ i, ‖M.map f (σ * labelsOf (blockPerm S π)) i‖^2 = massSq (M.map f) :=
    Equiv.sum_comp (Equiv.mulRight (labelsOf (blockPerm S π))) (fun σ => ∑ i, ‖M.map f σ i‖^2)
  simp_rw [hs,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hp.ne' _

end SecantCubic.Cut
