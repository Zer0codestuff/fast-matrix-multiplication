import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
namespace Kreiss
open Complex Polynomial Metric
open scoped ComplexConjugate

def Regular (Q : ℂ[X]) := ∀ w : ℂ, ‖w‖ ≤ 1 → Q.eval w ≠ 0
def rat (P Q : ℂ[X]) (w : ℂ) := P.eval w / Q.eval w
def D (g : ℂ → ℂ) (w : ℂ) := w * deriv g w
def L (P : ℂ[X]) (w : ℂ) := w * (derivative P).eval w / P.eval w
def b (Q : ℂ[X]) (n : ℕ) (w : ℂ) := (n:ℝ) - 2 * (L Q w).re
def mass (s : Multiset ℂ) (w : ℂ) := (s.map (fun p => poissonKernel 0 p w)).sum
def inside (P : ℂ[X]) := P.roots.filter (fun p => ‖p‖ < 1)

theorem identity_41 {w p : ℂ} (hne : w ≠ p) :
    2 * (w / (w-p)).re = 1 + poissonKernel 0 p w := by
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    herglotzRieszKernel_def, sub_zero, sub_zero]
  have h : (w+p)/(w-p) = w/(w-p) + w/(w-p) - 1 := by
    field_simp [sub_ne_zero.mpr hne]
    ring
  rw [h, sub_re, add_re, one_re]
  ring

theorem identity_42 (P : ℂ[X]) {w : ℂ} (hw : P.eval w ≠ 0) :
    2 * (L P w).re = P.natDegree + mass P.roots w := by
  induction P using WellFounded.induction (measure (fun R : ℂ[X] => R.natDegree)).wf with
  | h P ih =>
  by_cases hd : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd]
    simp [L, mass]
  have hp : P ≠ 0 := by intro h; simp [h] at hw
  obtain ⟨p,hp'⟩ := IsAlgClosed.exists_root P (fun he => hd (by simp [natDegree, he]))
  obtain ⟨R, rfl⟩ := dvd_iff_isRoot.mpr hp'
  have hr := right_ne_zero_of_mul hp
  have he := natDegree_mul (X_sub_C_ne_zero p) hr
  rw [natDegree_X_sub_C] at he
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hw
  have hw' := left_ne_zero_of_mul hw
  have hR := right_ne_zero_of_mul hw
  have hL : L ((X-C p)*R) w = w/(w-p) + L R w := by
    simp only [L, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one]
    field_simp
  rw [hL, add_re, he, Nat.cast_add, Nat.cast_one, roots_mul hp, roots_X_sub_C]
  have hm : mass ({p} + R.roots) w = poissonKernel 0 p w + mass R.roots w := by simp [mass]
  rw [hm]
  linarith only [identity_41 (sub_ne_zero.mp hw'), ih R (show R.natDegree < ((X-C p)*R).natDegree by omega) hR]


theorem mass_cons (p : ℂ) (s : Multiset ℂ) (w : ℂ) :
    mass (p ::ₘ s) w = poissonKernel 0 p w + mass s w := by simp [mass]

theorem Regular.b_pos {Q : ℂ[X]} (hq : Regular Q) {n : ℕ} (hn : 0 < n)
    (hd : Q.natDegree ≤ n) {w : ℂ} (hw : ‖w‖ = 1) : 0 < b Q n w := by
  have hq0 : Q ≠ 0 := by
    intro he
    simpa [he] using hq w hw.le
  have hneg (p : ℂ) (hp : p ∈ Q.roots) : poissonKernel 0 p w < 0 := by
    have hr : 1 < ‖p‖ := lt_of_not_ge fun h => hq p h ((mem_roots hq0).mp hp)
    have hne : w ≠ p := by intro he; rw [← he,hw] at hr; linarith
    simp only [poissonKernel_def, sub_zero, hw]
    exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _)
  rw [b, identity_42 Q (hq w hw.le)]
  have he (s : Multiset ℂ) (hs : s ≤ Q.roots) :
      mass s w ≤ 0 ∧ (s ≠ 0 → mass s w < 0) := by
    induction s using Multiset.induction_on with
    | zero => simp [mass]
    | cons p s ih =>
      have h := add_neg_of_neg_of_nonpos
        (hneg p (Multiset.mem_of_le hs (Multiset.mem_cons_self _ _)))
        (ih ((Multiset.le_cons_self _ _).trans hs)).1
      rw [mass_cons]
      exact ⟨h.le, fun _ => h⟩
  have h := he _ le_rfl
  rcases hd.eq_or_lt with heq|hlt
  · have hne : Q.roots ≠ 0 := by
      intro hz
      have hh := (IsAlgClosed.splits Q).natDegree_eq_card_roots
      rw [hz, Multiset.card_zero] at hh
      omega
    rw [heq]
    linarith [h.2 hne]
  · have : (Q.natDegree:ℝ) < n := by exact_mod_cast hlt
    linarith [h.1]

theorem numerator_bound (P : ℂ[X]) {w : ℂ} (hw : ‖w‖ = 1) (hp : P.eval w ≠ 0) :
    2 * (L P w).re ≤ P.natDegree + mass (inside P) w := by
  rw [identity_42 P hp]
  apply add_le_add_right
  unfold inside
  generalize P.roots = s
  induction s using Multiset.induction_on with
  | zero => simp
  | cons p s ih =>
    rw [mass_cons]
    by_cases h : ‖p‖ < 1
    · rw [Multiset.filter_cons_of_pos (p := fun p : ℂ => ‖p‖ < 1) s h, mass_cons]
      exact add_le_add_right ih _
    · rw [Multiset.filter_cons_of_neg (p := fun p : ℂ => ‖p‖ < 1) s h]
      have hle : poissonKernel 0 p w ≤ 0 := by
        simp only [poissonKernel_def, sub_zero, hw]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [not_lt.mp h]) (sq_nonneg _)
      linarith
end Kreiss
