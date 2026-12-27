import Kreiss.ArcLength

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
open scoped ComplexConjugate

def a (P : ℂ[X]) := mass (inside P)
def μ (P Q : ℂ[X]) (n : ℕ) (w : ℂ) := (a P w + b Q n w)/2
def V (z : ℂ) : ℝ := max (‖1-z‖^2) (1-z.re)

structure Full (P Q : ℂ[X]) (n : ℕ) : Prop where
  hn : 2 ≤ n
  hp : P.natDegree ≤ n-1
  hd : Q.natDegree ≤ n
  hq : Regular Q
  hg : ∀ z : ℂ, ‖z‖ = 1 → ‖rat P Q z‖ ≤ 1
  count : (inside P).card = n-1

variable {P Q : ℂ[X]} {n : ℕ}

theorem Full.roots (h : Full P Q n) : inside P = P.roots :=
  Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) ((card_roots' P).trans (h.count.symm ▸ h.hp))

theorem Full.log_eq (h : Full P Q n) {w : ℂ} (hw : ‖w‖ = 1) :
    (shifted (rat P Q) 1 w * conj (rat P Q w)).re = μ P Q n w * ‖rat P Q w‖^2 := by
  have hn := h.hn
  have hp0 : P ≠ 0 := by
    intro he
    have hc := h.count
    simp [inside, he] at hc
    omega
  have hp : P.eval w ≠ 0 := by
    intro he
    have hm := (mem_roots hp0).mpr (show P.IsRoot w from he)
    rw [← h.roots] at hm
    exact (Multiset.mem_filter.mp hm).2.ne hw
  have hdeg : P.natDegree = n-1 := le_antisymm h.hp (by
    rw [← h.count, h.roots]; exact card_roots' _)
  have he := identity_42 P hp
  rw [hdeg, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ← h.roots] at he
  rw [log_shift hp (h.hq w hw.le), Nat.cast_one, μ, a, b]
  congr 1
  linarith

theorem Full.pointwise (h : Full P Q n) {w : ℂ} (hw : ‖w‖ = 1) :
    let x := shifted (rat P Q) 1 w
    let g := rat P Q w
    ‖x‖ ≤ (b Q n w + a P w * ‖g‖^2)/2 ∧
    ‖x - (b Q n w:ℂ)*g‖ ≤ (b Q n w - a P w * ‖g‖^2)/2 ∧
    ‖x - (a P w:ℂ)*g‖ = ‖x - (b Q n w:ℂ)*g‖ := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.hn
  have he := lemma_7 hn (Nat.sub_le n 1) h.hp h.hd h.hq h.hg hw
  rw [show n-(n-1) = 1 by omega] at he
  obtain ⟨hl,hr⟩ := ellipse_bounds (h.hq.b_pos hn h.hd hw) he
  have ht := h.log_eq hw
  rw [μ] at ht
  dsimp only
  refine ⟨by linarith, by linarith, ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [dist_sq, dist_sq, ht]
  ring

theorem lemma_9 (h : Full P Q n) {w u : ℂ} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) :
    a P w / 2 * V (u * rat P Q w) ≤ μ P Q n w - (u * shifted (rat P Q) 1 w).re := by
  let x := shifted (rat P Q) 1 w
  let g := rat P Q w
  have ha : 0 ≤ a P w := (inside_mean P).2.2 w hw
  obtain ⟨hl,hr,he⟩ := h.pointwise hw
  have h1 := re_le_norm (u*x)
  rw [norm_mul, hu, one_mul] at h1
  have h2 := re_le_norm (u*(x - (a P w:ℂ)*g))
  rw [norm_mul, hu, one_mul, he, mul_sub, mul_left_comm u (a P w:ℂ),
    sub_re, mul_re (a P w:ℂ), ofReal_re, ofReal_im, zero_mul, sub_zero] at h2
  have hz : ‖1-u*g‖^2 = 1 + ‖g‖^2 - 2*(u*g).re := by
    rw [Complex.sq_norm, normSq_sub, normSq_one, one_mul, conj_re, normSq_eq_norm_sq,
      norm_mul, hu, one_mul]
  change ‖x‖ ≤ (b Q n w + a P w * ‖g‖^2)/2 at hl
  change ‖x - (b Q n w:ℂ)*g‖ ≤ (b Q n w - a P w * ‖g‖^2)/2 at hr
  change a P w / 2 * max (‖1-u*g‖^2) (1-(u*g).re) ≤ (a P w+b Q n w)/2 - (u*x).re
  rw [hz, mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (by linarith) (by linarith)
end Kreiss
