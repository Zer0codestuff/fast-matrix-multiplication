module
public import StrongListColoring.Interpolation

/-! A direct homotopy for the symmetric part of two slots.
Functions of degree at most p-2 have zero sum in that coordinate. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {V : Type*} {p : ℕ} [Fact p.Prime]

def Kpair (u v : V) (f : MvPolynomial V (ZMod p)) (a b : ZMod p) :=
  plug u v a b f * deltaDiff u a b * deltaDiff v a b

theorem bounded_Kpair {u v : V} (huv : u ≠ v) {d : V → ℕ} (hu : d u = p-2)
    (hv : d v = p-2) {f : MvPolynomial V (ZMod p)} (hf : Bounded d f) (a b : ZMod p) :
    Bounded d (Kpair u v f a b) := by
  intro i
  apply (degreeOf_mul_le ..).trans
  apply (Nat.add_le_add ((degreeOf_mul_le ..).trans
    (Nat.add_le_add (deg_plug u v i a b f) (deg_delta u i a b))) (deg_delta v i a b)).trans
  by_cases h : i = u
  · subst i; simp [huv, hu]
  by_cases g : i = v
  · subst i; simp [huv.symm, hv]
  simp [h,g,hf i]

theorem shift_Kpair (u v : V) {f : MvPolynomial V (ZMod p)} (h : shift 1 f = f)
    (a b : ZMod p) : shift 1 (Kpair u v f (a+1) (b+1)) = Kpair u v f a b := by
  have he (q : MvPolynomial V (ZMod p)) :
      shift 1 (plug u v (a+1) (b+1) q) = plug u v a b (shift 1 q) := by
    induction q using MvPolynomial.induction_on with
    | C => simp [plug]
    | add _ _ h h' => simp only [map_add, h, h']
    | mul_X _ i hi =>
      rw [map_mul, map_mul, hi, map_mul (shift _), map_mul]
      simp only [plug, aeval_X, shift_X, map_add, aeval_C]
      split_ifs <;> simp
  have hδ (i : V) : shift 1 (deltaDiff i (a+1) (b+1)) = deltaDiff i a b := by
    simp [deltaDiff]
  rw [Kpair, map_mul, map_mul, he, h, hδ, hδ]
  rfl

theorem sum_Kpair (H : ZMod p → ZMod p → ZMod p) (x y : ZMod p)
    (hr : ∀ a, ∑ b, H a b = 0) (hc : ∀ b, ∑ a, H a b = 0) :
    (∑ a, ∑ b, H a b * (indicator x b - indicator x a) * (indicator y b - indicator y a)) =
      -(H x y + H y x) := by
  simp_rw [show ∀ a b, H a b * (indicator x b - indicator x a) * (indicator y b - indicator y a) =
      H a b * (indicator x b * indicator y b) -
      H a b * indicator x b * indicator y a -
      H a b * indicator y b * indicator x a +
      H a b * (indicator x a * indicator y a) from fun a b => by ring,
      sum_add_distrib, sum_sub_distrib]
  have h₁ : ∑ a, ∑ b, H a b * (indicator x b * indicator y b) = 0 := by
    rw [sum_comm]
    simp_rw [← sum_mul, hc, zero_mul, sum_const_zero]
  rw [h₁]
  simp_rw [← sum_mul, hr, zero_mul, sum_const_zero]
  simp [indicator, mul_ite]
  ring

variable [Fintype V] [DecidableEq V]

theorem Kpair_identity {u v : V} (huv : u ≠ v) {d : V → ℕ} (hd : ∀ i, d i < p)
    (hu : d u = p-2) (hv : d v = p-2) {f : MvPolynomial V (ZMod p)} (hf : Bounded d f) :
    (∑ a, ∑ b, Kpair u v f a b) = 0 - (f + rename (Equiv.swap u v) f) := by
  have hr : Bounded d (rename (Equiv.swap u v) f) := by
    intro i
    have he := degreeOf_rename_of_injective (p := f) (Equiv.swap u v).injective
      (Equiv.swap u v i)
    rw [Equiv.swap_apply_self] at he
    rw [he]
    apply (hf _).trans
    by_cases h : i = u
    · simp [h, hu, hv]
    by_cases g : i = v
    · simp [g, hu, hv]
    rw [Equiv.swap_apply_of_ne_of_ne h g]
  apply field_ext hd (bounded_sum _ _ fun a _ => bounded_sum _ _ fun b _ =>
      bounded_Kpair huv hu hv hf a b) ((show Bounded d (0 : MvPolynomial V (ZMod p)) from
        fun i => by simp).sub (hf.add hr))
  intro x
  let H := fun a b => eval (put x u v a b) f
  have h₁ (a) : ∑ b, H a b = 0 := marginal_zero f v ((hf v).trans hv.le)
    (fun b => put x u v a b) (by simp [put, huv.symm]) (by intro b j hj; simp [put,hj])
  have h₂ (b) : ∑ a, H a b = 0 := marginal_zero f u ((hf u).trans hu.le)
    (fun a => put x u v a b) (by simp [put]) (by intro a j hj; simp [put,hj])
  simp only [map_sum, map_neg, map_add, eval_rename, Kpair, map_mul, eval_plug,
    eval_delta, zero_sub]
  have hxy : put x u v (x u) (x v) = x := by
    funext j
    unfold put
    split_ifs <;> subst_vars <;> rfl
  have hyx : put x u v (x v) (x u) = x ∘ Equiv.swap u v := by
    funext j
    by_cases h : j = u
    · simp [h,put]
    by_cases g : j = v
    · simp [g,put,huv.symm]
    simp [put,h,g,Equiv.swap_apply_of_ne_of_ne h g]
  simpa only [H,hxy,hyx] using sum_Kpair H (x u) (x v) h₁ h₂

/-- Transposition acts by minus one modulo bounded differences. -/
theorem swap_difference {u v : V} (huv : u ≠ v) {d : V → ℕ} (hd : ∀ i, d i < p)
    (hu : d u = p-2) (hv : d v = p-2) {f : MvPolynomial V (ZMod p)} (hf : Bounded d f)
    (hi : shift 1 f = f) : Difference d (f + rename (Equiv.swap u v) f) := by
  let q := fun a b => C (-a) * Kpair u v f a b
  refine ⟨∑ a, ∑ b, q a b, bounded_sum _ _ fun a _ => bounded_sum _ _ fun b _ =>
    (bounded_Kpair huv hu hv hf a b).const_mul _, ?_⟩
  simp only [map_sum]
  have he : (∑ a, ∑ b, shift 1 (q a b)) =
      ∑ a, ∑ b, shift 1 (q (a+1) (b+1)) := by
    symm
    apply Fintype.sum_equiv (Equiv.addRight 1)
    exact fun a => Equiv.sum_comp (Equiv.addRight 1) (fun b => shift 1 (q (a+1) b))
  rw [he, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, q, map_mul, shift_C, shift_Kpair u v hi]
  have e (a b : ZMod p) : C (-(a+1)) * Kpair u v f a b - C (-a) * Kpair u v f a b =
      -(Kpair u v f a b) := by rw [map_neg, map_neg, map_add, map_one]; ring
  simp_rw [e, sum_neg_distrib, Kpair_identity huv hd hu hv hf, zero_sub, neg_neg]

end StrongListColoring
