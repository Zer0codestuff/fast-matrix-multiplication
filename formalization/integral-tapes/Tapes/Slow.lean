module
public import Tapes.Weights

/-! A common nonzero scale for finitely many errors over an arbitrary value group. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Filter

def slow (O : ValuationSubring L) : Filter L where
  sets := {s | ∃ x, Falls O x 0 ∧ ∀ δ, δ ≠ 0 → Falls O δ 0 → O.valuation x ≤ O.valuation δ → δ ∈ s}
  univ_sets := ⟨0,Falls.zero,fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro a b ⟨x,h,H⟩ e
    exact ⟨x,h,fun δ hd hδ he => e (H δ hd hδ he)⟩
  inter_sets := by
    rintro a b ⟨x,h,H⟩ ⟨y,k,G⟩
    rcases le_total (O.valuation x) (O.valuation y) with l|l
    · exact ⟨y,k,fun δ hd hδ he => ⟨H δ hd hδ (l.trans he),G δ hd hδ he⟩⟩
    exact ⟨x,h,fun δ hd hδ he => ⟨H δ hd hδ he,G δ hd hδ (l.trans he)⟩⟩

theorem slow_pick {P : L → Prop} {x : L} (h : Falls O x 0) (hn : x ≠ 0)
    (e : ∀ᶠ δ in slow O, P δ) : ∃ δ, P δ := by
  obtain ⟨y,k,G⟩ := e
  by_cases hy : y = 0
  · subst y
    exact ⟨x,G x hn h (by simp)⟩
  exact ⟨y,G y hy k le_rfl⟩
theorem slow_small (O : ValuationSubring L) : ∀ᶠ δ in slow O, δ ≠ 0 ∧ Falls O δ 0 :=
  ⟨0,Falls.zero,fun _ hd h _ => ⟨hd,h⟩⟩

theorem Falls.pos_pow {x : L} (h : Falls O x 0) {n : ℤ} (hn : 0 < n) :
    Falls O (x^n) 0 := by
  have e := h.pow n.toNat
  rw [zero_pow (show n.toNat ≠ 0 by omega),← zpow_natCast,Int.toNat_of_nonneg hn.le] at e
  exact e

variable [IsAlgClosed L]
theorem slow_pow {x : L} (h : Falls O x 0) (n : ℤ) :
    ∀ᶠ δ in slow O, Falls O (δ^n * x) 0 := by
  let m := n.natAbs + 1
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < m by omega)
  have he : Falls O r 0 := by
    apply Falls.ofSmall
    apply lt_of_not_ge
    intro g
    have e := one_le_pow₀ (n:=m) g
    rw [← map_pow,hr] at e
    exact h.small.not_ge e
  refine ⟨r,he,fun δ hd hδ hle => ?_⟩
  have hu : O.valuation (x/δ^m) ≤ 1 := by
    rw [map_div₀,div_le_one₀ (O.valuation.pos_iff.mpr (pow_ne_zero _ hd)),← hr,map_pow,map_pow]
    exact pow_le_pow_left₀ (by simp) hle _
  obtain ⟨a,ha⟩ := Falls.exists_of_le hu
  have hm := (hδ.pos_pow (show 0 < n+(m:ℤ) by unfold m; omega)).mul ha
  rw [zero_mul,zpow_add₀ hd,zpow_natCast,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hd)] at hm
  exact hm

theorem slow_action {n d : ℕ} (w : Weight n) (k : ℤ) {r : Raw L (Lane n) d}
    (h : Links O r 0) : ∀ᶠ δ in slow O, Links O (δ^k • w.action δ d r) 0 := by
  have e : ∀ᶠ δ in slow O, ∀ t, Falls O (δ ^ (k + w.score t) * r t) 0 :=
    eventually_all.mpr fun t => slow_pow (h t) _
  filter_upwards [e,slow_small O] with δ he hd
  intro t
  change Falls O (δ^k * (δ ^ w.score t * r t)) 0
  rw [← mul_assoc,← zpow_add₀ hd.1]
  exact he t

theorem slow_sum {U : Type} [Fintype U] {v : U → L} {a : U → Red O} (h : Links O v a)
    {g : U} (w : U → ℤ) (hw : Function.Injective w)
    (hg : a g = 1) (hz : ∀ j, w j < w g → a j = 0) :
    ∀ᶠ δ in slow O, Links O (fun j => δ ^ (w j - w g) * v j) (pin g) := by
  unfold Links
  apply eventually_all.mpr
  intro j
  rw [pin_at]
  rcases lt_trichotomy (w j) (w g) with l|l|l
  · have ne : j ≠ g := fun e => l.ne (congrArg w e)
    rw [ite_eq_right ne]
    exact slow_pow (hz j l ▸ h j : Falls O (v j) 0) _
  · have e := hw l
    subst j
    simp only [sub_self,zpow_zero,one_mul,ite_true]
    exact Eventually.of_forall fun _ => hg ▸ h g
  have ne : j ≠ g := fun e => l.ne (congrArg w e.symm)
  rw [ite_eq_right ne]
  filter_upwards [slow_small O] with δ hd
  simpa only [zero_mul] using (hd.2.pos_pow (sub_pos.mpr l)).mul (h j)

end Tapes.Rect
