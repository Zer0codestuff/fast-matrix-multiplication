module
public import StrongListColoring.Swap
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fintype.Perm

/-! Alternation over the full clique blocks. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset Equiv
open scoped Classical
variable {K V E W B : Type*} [Field K]

theorem shift_rename (c : K) (σ : V → W) (f : MvPolynomial V K) :
    shift c (rename σ f) = rename σ (shift c f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h g => simp [h,g]
  | mul_X _ _ h => simp [h]

theorem Bounded.permute {d : V → ℕ} {f : MvPolynomial V K} (hf : Bounded d f)
    (σ : Perm V) (hs : ∀ i, d (σ i) = d i) : Bounded d (rename σ f) := by
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [degreeOf_rename_of_injective σ.injective, hs]
  exact hf j

theorem Difference.sum {d : V → ℕ} (s : Finset E) (f : E → MvPolynomial V K)
    (h : ∀ i ∈ s, Difference d (f i)) : Difference d (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => by simp,by simp⟩
  | @insert e s he ih =>
    rw [sum_insert he]
    exact (h e (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

variable {p n : ℕ} [Fact p.Prime]

def sgn (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V] (σ : Perm V) : K :=
  ((Perm.sign σ : ℤ) : K)

theorem sgn_mul [Fintype V] [DecidableEq V] (σ τ : Perm V) : sgn K (σ * τ) = sgn K σ * sgn K τ := by
  simp [sgn]

theorem sgn_sq [Fintype V] [DecidableEq V] (σ : Perm V) : sgn K σ * sgn K σ = (1 : K) := by
  have h : sgn K σ⁻¹ = sgn K σ := by simp [sgn, Perm.sign_inv]
  nth_rw 1 [← h]
  rw [← sgn_mul, inv_mul_cancel]
  simp [sgn]

theorem perm_difference [Fintype V] [DecidableEq V] [Fintype W] {d : V ⊕ W → ℕ}
    (hd : ∀ i, d i < p) (hL : ∀ i, d (.inl i) = p-2)
    {f : MvPolynomial (V ⊕ W) (ZMod p)} (hf : Bounded d f) (hi : shift 1 f = f)
    (σ : Perm V) :
    Difference d (C (sgn (ZMod p) σ) * rename (σ.sumCongr (1 : Perm W)) f - f) := by
  induction σ using Perm.swap_induction_on with
  | one =>
    have he : ⇑((1 : Perm V).sumCongr (1 : Perm W)) = id := by ext x; cases x <;> rfl
    rw [he, rename_id_apply]
    exact ⟨0,fun _ => by simp,by simp [sgn]⟩
  | swap_mul σ u v huv ih =>
    let ρ := σ.sumCongr (1 : Perm W)
    have hρ : Bounded d (rename ρ f) := hf.permute ρ (by
      rintro (x | x)
      · change d (.inl (σ x)) = _
        rw [hL, hL]
      · rfl)
    have hs := swap_difference (Sum.inl_injective.ne_iff.mpr huv) hd (hL u) (hL v) hρ
      (by rw [shift_rename, hi])
    have hh := ih.sub (hs.scale (sgn (ZMod p) σ))
    have he : ((swap u v * σ).sumCongr (1 : Perm W)) =
        swap (.inl u) (.inl v) * ρ := by
      rw [← Perm.sumCongr_swap_one, show ρ = _ from rfl, Perm.sumCongr_mul, one_mul]
    rw [he, Perm.coe_mul, ← rename_rename, sgn_mul,
        show sgn (ZMod p) (swap u v) = -1 by simp [sgn, Perm.sign_swap huv], neg_one_mul, map_neg]
    convert hh using 1
    unfold ρ
    ring

abbrev Slots (B W : Type*) (n : ℕ) := (B × Fin n) ⊕ W
abbrev GroupBlock (B : Type*) (n : ℕ) := B → Perm (Fin n)

def act (W : Type*) (σ : GroupBlock B n) : Perm (Slots B W n) :=
  Perm.sumCongr (Equiv.prodCongrRight σ) (1 : Perm W)

@[simp] theorem act_left (σ : GroupBlock B n) (b : B) (i : Fin n) :
    act W σ (.inl (b,i)) = .inl (b,σ b i) := rfl
@[simp] theorem act_right (σ : GroupBlock B n) (w : W) :
    act W σ (.inr w) = .inr w := rfl

theorem act_mul (σ τ : GroupBlock B n) : act W (σ*τ) = act W σ * act W τ := by
  ext x
  rcases x with ⟨b,i⟩ | w <;> rfl

variable [Fintype B]

def signBlock (K : Type*) [Field K] (σ : GroupBlock B n) : K := ∏ b, sgn K (σ b)

theorem signBlock_eq (σ : GroupBlock B n) :
    signBlock K σ = sgn K (Equiv.prodCongrRight σ) := by
  unfold signBlock sgn
  rw [Perm.sign_prodCongrRight σ, Units.coe_prod, Int.cast_prod]

theorem signBlock_mul (σ τ : GroupBlock B n) :
    signBlock K (σ * τ) = signBlock K σ * signBlock K τ := by
  simp only [signBlock, Pi.mul_apply, sgn_mul, prod_mul_distrib]

theorem signBlock_sq (σ : GroupBlock B n) : signBlock K σ * signBlock K σ = 1 := by
  rw [signBlock_eq, sgn_sq]

def alt (f : MvPolynomial (Slots B W n) K) :=
  ∑ σ : GroupBlock B n, C (signBlock K σ) * rename (act W σ) f

theorem alt_transform (f : MvPolynomial (Slots B W n) K) (τ : GroupBlock B n) :
    C (signBlock K τ) * rename (act W τ) (alt f) = alt f := by
  rw [alt, map_sum, mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  change _ = C (signBlock K (τ * σ)) * rename (act W (τ*σ)) f
  rw [map_mul, rename_C, rename_rename, signBlock_mul, map_mul, act_mul, Perm.coe_mul, mul_assoc]

theorem factorial_ne_zero (n : ℕ) (h : n < p) : (n.factorial : ZMod p) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (cast_pos_ne_zero (by omega) h) (ih (by omega))

theorem alt_bounded {d : Slots B W n → ℕ} {m : ℕ} (hL : ∀ i, d (.inl i) = m)
    {f : MvPolynomial (Slots B W n) K} (hf : Bounded d f) : Bounded d (alt f) := by
  apply bounded_sum
  intro σ _
  apply Bounded.const_mul
  apply hf.permute
  rintro (⟨b,i⟩ | w)
  · rw [act_left, hL, hL]
  · rfl

theorem alt_ne_zero [Fintype W] (hn : n < p) {d : Slots B W n → ℕ} (hd : ∀ i, d i < p)
    (hL : ∀ i, d (.inl i) = p-2) {f : MvPolynomial (Slots B W n) (ZMod p)}
    (hf : Bounded d f) (hi : shift 1 f = f) (h : ¬ Difference d f) : alt f ≠ 0 := by
  have hh : Difference d (alt f - ∑ _σ : GroupBlock B n, f) := by
    rw [alt, ← sum_sub_distrib]
    apply Difference.sum
    intro σ _
    rw [signBlock_eq]
    exact perm_difference hd hL hf hi _
  intro hz
  let c : ZMod p := Fintype.card (GroupBlock B n)
  have hc : c ≠ 0 := by
    simp only [c, GroupBlock, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Nat.cast_pow]
    exact pow_ne_zero _ (factorial_ne_zero n hn)
  rw [hz, sum_const, card_univ, nsmul_eq_mul, ← map_natCast (C (R := ZMod p)), zero_sub] at hh
  have hg := hh.scale (-c⁻¹)
  change Difference d (C (-c⁻¹) * -(C c * f)) at hg
  rw [map_neg, neg_mul_neg, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hg
  exact h hg

end StrongListColoring
