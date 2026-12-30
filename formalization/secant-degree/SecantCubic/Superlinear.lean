import SecantCubic.SmallHeight
import SecantCubic.Envelope

/-!
# Unconditional superlinear rank regime

For any prescribed multiplier k, a uniform ratio r / d suffices to exclude
all degrees up to k * r. The ratio produced here depends on k.
-/

noncomputable section
namespace SecantCubic
open Filter Finset Topology
open scoped Classical

/-- Block packing gives an explicit degree exclusion for all cubic formats. -/
theorem cubic_no_equation_packing (κ : CubicFormat) {d r p b : ℕ}
    (h : p / (b+1) + (8 * b + 8 * (8*b+1)^3 * (d+1)) ≤ r) :
    CubicNoEquation κ (balancedDim κ d) r p := by
  apply W_cubic_no_equation (d := d) (fun _ => le_rfl)
  apply W_cubic_le
  intro D hD f hf hn
  obtain ⟨L,hL,hne,_,_,hl⟩ := cubic_packing b hf hn hD
  exact ⟨L,hL,hl.trans h,hne⟩

def sufficientRatio (k : ℕ) := 2 * (8 * (2*k) + 16 * (8 * (2*k) + 1)^3)

/-- For every multiple of rank, a finite sufficient ratio excludes all
degrees through that multiple, uniformly for positive dimensions. -/
theorem cubic_alpha_gt_multiple (κ : CubicFormat) (k : ℕ) {d r : ℕ} (hd : 1 ≤ d)
    (hr : sufficientRatio k * d ≤ r) :
    ((k * r : ℕ) : WithTop ℕ) < alphaDeg κ d r := by
  apply lt_alphaDeg_iff.mpr
  intro p hp
  apply cubic_no_equation_packing κ (b := 2*k)
  have hlo : 2 * (p / (2*k+1)) ≤ r := by
    by_contra! h
    have hu := Nat.div_mul_le_self p (2*k+1)
    nlinarith
  have hh : 2 * (8 * (2*k) + 8 * (8 * (2*k)+1)^3 * (d+1)) ≤ r := by
    refine le_trans ?_ hr
    unfold sufficientRatio
    have he := Nat.mul_le_mul_left ((8 * (2*k)+1)^3) hd
    nlinarith [Nat.mul_le_mul_left k hd]
  omega

/-- If r/d tends to infinity, then the least degree divided by r
also tends to infinity. This does not assert divergence at any fixed ratio. -/
theorem cubic_alpha_superlinear (κ : CubicFormat) (r : ℕ → ℕ)
    (hr : Tendsto (fun d => (r d : ℝ) / d) atTop atTop) (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, ((⌊K * (r d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d (r d) := by
  let k := ⌈K⌉₊
  filter_upwards [eventually_ge_atTop 1,
    hr.eventually (eventually_ge_atTop (sufficientRatio k : ℝ))] with d hd h
  have hpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hratio : sufficientRatio k * d ≤ r d := by
    exact_mod_cast (le_div_iff₀ hpos).mp h
  have hle : ⌊K * (r d : ℝ)⌋₊ ≤ k * r d := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg _)
  exact lt_of_le_of_lt (by exact_mod_cast hle) (cubic_alpha_gt_multiple κ k hd hratio)

end SecantCubic

