import Kreiss.Ellipse

noncomputable section
namespace Kreiss
open Complex Polynomial Metric
open scoped ComplexConjugate

def shifted (g : ℂ → ℂ) (d : ℕ) (w : ℂ) := D g w + (d:ℂ)/2 * g w

theorem D_mul_pow (g : ℂ → ℂ) (d : ℕ) {w : ℂ} (hg : DifferentiableAt ℂ g w) :
    D (fun z => z^d * g z) w = w^d * (D g w + d * g w) := by
  unfold D
  rw [(((hasDerivAt_id' w).fun_pow d).fun_mul hg.hasDerivAt).deriv]
  cases d with
  | zero => simp
  | succ d => rw [Nat.succ_sub_one, pow_succ]; ring

theorem lemma_7 {P Q : ℂ[X]} {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (hp : P.natDegree ≤ m)
    (hd : Q.natDegree ≤ n) (hq : Regular Q)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖rat P Q z‖ ≤ 1) {w : ℂ} (hw : ‖w‖ = 1) :
    let Y := shifted (rat P Q) (n-m) w
    ‖Y‖ + ‖Y - (b Q n w:ℂ) * rat P Q w‖ ≤ b Q n w := by
  let d := n-m
  have he : rat (X^d * P) Q = fun z => z^d * rat P Q z := by
    funext z
    simp [rat, mul_div_assoc]
  have hdeg : (X^d*P).natDegree ≤ n := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  have hg' (z : ℂ) (hz : ‖z‖ = 1) : ‖rat (X^d * P) Q z‖ ≤ 1 := by
    simpa [he, norm_mul, norm_pow, hz] using hg z hz
  have h1 := lemma_6 hn (hp.trans hm) hd hq hg hw
  have h2 := lemma_6 hn hdeg hd hq hg' hw
  have hdiff : DifferentiableAt ℂ (rat P Q) w :=
    ((P.hasDerivAt w).div (Q.hasDerivAt w) (hq w hw.le)).differentiableAt
  rw [he, D_mul_pow _ d hdiff, mul_left_comm (b Q n w:ℂ), ← mul_sub,
    norm_mul, norm_mul, norm_pow, hw, one_pow, one_mul, one_mul] at h2
  let u := D (rat P Q) w
  let v := u + (d:ℂ) * rat P Q w
  let y := (b Q n w:ℂ) * rat P Q w
  let t := shifted (rat P Q) d w
  have ht : u + v = 2*t := by unfold v t shifted u; ring
  have ht' : u-y+(v-y) = 2*(t-y) := by linear_combination ht
  have h3 := norm_add_le u v
  have h4 := norm_add_le (u-y) (v-y)
  rw [ht, norm_mul, norm_ofNat] at h3
  rw [ht', norm_mul, norm_ofNat] at h4
  change ‖u‖ + ‖u-y‖ ≤ _ at h1
  change ‖v‖ + ‖v-y‖ ≤ _ at h2
  change ‖t‖ + ‖t-y‖ ≤ _
  linarith

theorem dist_sq (x g : ℂ) (B : ℝ) :
    ‖x - (B:ℂ)*g‖^2 = ‖x‖^2 + B^2 * ‖g‖^2 - 2*B*(x * conj g).re := by
  rw [Complex.sq_norm, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, map_mul, conj_ofReal,
    mul_left_comm x, mul_re, ofReal_re, ofReal_im]
  ring

theorem ellipse_bounds {x g : ℂ} {B : ℝ} (hb : 0 < B) (h : ‖x‖ + ‖x - (B:ℂ)*g‖ ≤ B) :
    ‖x‖ ≤ B/2*(1-‖g‖^2) + (x * conj g).re ∧
    ‖x - (B:ℂ)*g‖ ≤ B/2*(1+‖g‖^2) - (x * conj g).re := by
  constructor
  · have hh := pow_le_pow_left₀ (norm_nonneg (x-(B:ℂ)*g)) (show ‖x-(B:ℂ)*g‖ ≤ B-‖x‖ by linarith) 2
    rw [dist_sq] at hh
    apply le_of_mul_le_mul_left _ hb
    linarith
  · have hh := pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ B-‖x-(B:ℂ)*g‖ by linarith) 2
    apply le_of_mul_le_mul_left _ hb
    linarith [dist_sq x g B]

theorem log_shift {P Q : ℂ[X]} {w : ℂ} (hp : P.eval w ≠ 0) (hq : Q.eval w ≠ 0) (d : ℕ) :
    (shifted (rat P Q) d w * conj (rat P Q w)).re =
      ((L P w).re - (L Q w).re + d/2) * ‖rat P Q w‖^2 := by
  have h : shifted (rat P Q) d w = (L P w - L Q w + d/2) * rat P Q w := by
    rw [shifted, D, rat_deriv P Q hq]
    unfold L rat
    field_simp
  rw [h, mul_assoc, mul_conj, normSq_eq_norm_sq, mul_re, ofReal_re, ofReal_im]
  simp
end Kreiss
