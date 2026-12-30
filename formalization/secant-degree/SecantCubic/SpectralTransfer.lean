import SecantCubic.Strip
import SecantCubic.YoungDiagram

/-!
# From box contents to column weights

The negative part of the last box's content is a decreasing function of the
column index. It therefore satisfies the same tightness estimate as the
column profile. This gives a uniform comparison, including columns whose
indices escape to infinity.
-/
noncomputable section
namespace SecantCubic.Strip

open Filter Finset Topology SecantThreshold
open scoped Classical
variable {κ : CubicFormat}

def depth (u : CubicState κ) (i : CubicLetter κ) : ℝ :=
  max (u.profile i - ((i.2 : ℝ) + 1) / u.p) 0

def spectralWeight (ρ q x : ℝ) : ℝ := (max (-x) 0 / ρ) ^ (q - 1)

theorem last_box {u v : CubicState κ} {S : Finset (Fin u.p)} (h : u.Tail S v)
    {i : CubicLetter κ} (hi : i ∈ changes u v) (ρ q : ℝ) :
    spectralWeight ρ q ((YD.cellContent (v.n i, i.2) : ℝ) / u.p) =
      cubicWeight (depth u) ρ q i := by
  have he := drop h i
  rw [ite_eq_left hi] at he
  unfold spectralWeight cubicWeight depth CubicState.profile YD.cellContent
  rw [he, ← sub_div, ← neg_div]
  push_cast
  ring_nf

theorem depth_profile {u : ℕ → CubicState κ}
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : CubicLetter κ → ℝ} (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i))) :
    Profile (fun j => pad (fun i => depth (u j) i / 3)) (pad (fun i => α i / 3)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j i
    simp only [pad, depth]
    split <;> positivity
  · intro j c a b hab
    by_cases h : c.val < κ.numColors
    · simp only [pad, h, dite_true, depth, CubicState.profile]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply max_le_max _ le_rfl
      exact sub_le_sub
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((u j).sorted _ hab)) (by positivity))
        (div_le_div_of_nonneg_right (by gcongr) (by positivity))
    · simp [pad,h]
  · intro j c s
    apply le_trans _ (mass_bound (u j) le_rfl c s)
    refine sum_le_sum fun k _ => ?_
    by_cases h : c.val < κ.numColors
    · simp only [scaled,pad,h,dite_true,mass,Nat.cast_mul,Nat.cast_ofNat]
      rw [mul_comm (3 : ℝ), ← div_div]
      unfold depth CubicState.profile
      gcongr
      exact max_le (sub_le_self _ (by positivity)) (by positivity)
    · simp [scaled,pad,h]
  · intro i
    by_cases h : i.1.val < κ.numColors
    · let k : CubicLetter κ := (⟨i.1.val,h⟩,i.2)
      have hn := ge_of_tendsto (hc k) (Eventually.of_forall fun j => ((u j).profile_mem k).1)
      have ht : Tendsto (fun j => ((k.2 : ℝ) + 1) / (u j).p) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
      have he := (((hc k).sub ht).max (tendsto_const_nhds (x := (0 : ℝ)))).div_const 3
      rw [sub_zero,max_eq_left hn] at he
      simp only [pad,h,dite_true]
      exact he
    · simp [pad,h]

theorem uniform_depth {u : ℕ → CubicState κ}
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : CubicLetter κ → ℝ} (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {q ρ ε : ℝ} (hq : 1 < q) (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i, |cubicWeight (depth (u j)) ρ q i - cubicWeight α ρ q i| < ε := by
  have H := (depth_profile hp hc).gradient (fun _ => ρ/3) tendsto_const_nhds
    (by positivity) hq ε he
  filter_upwards [H] with j hj i
  simpa only [weight,pad_emb,cubicWeight,div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]
    using hj (emb κ i)

def contentCost (ρ q : ℝ) (u v : CubicState κ) : ℝ :=
  ∑ i ∈ changes u v, spectralWeight ρ q ((YD.cellContent (v.n i, i.2) : ℝ) / u.p)

theorem uniform_spectral {u : ℕ → CubicState κ}
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : CubicLetter κ → ℝ} (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {q ρ : ℝ} (hq : 1 < q) (hr : 0 < ρ) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ S v, (u j).Tail S v → S.card ≤ B →
      |contentCost ρ q (u j) v - ∑ i ∈ changes (u j) v, cubicWeight α ρ q i| < δ := by
  let ε := δ / (3 * (B : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [uniform_depth hp hc hq hr he] with j hj S v ht hb
  unfold contentCost
  rw [← sum_sub_distrib]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  refine lt_of_le_of_lt (sum_le_sum (g := fun _ => ε) fun i hi => ?_) ?_
  · rw [last_box ht hi]
    exact (hj i).le
  · rw [sum_const, nsmul_eq_mul, changes_card ht]
    push_cast
    calc
      _ < (3 * (B : ℝ) + 1) * ε := by
        apply mul_lt_mul_of_pos_right _ he
        linarith [Nat.cast_le (α := ℝ) |>.mpr hb]
      _ = δ := mul_div_cancel₀ _ (by positivity)

end SecantCubic.Strip

namespace SecantCubic
open Filter Topology
variable {κ : CubicFormat}

/-- The minor test can be made directly on the contents of the removed boxes. -/
def SelectedContentLimit (κ : CubicFormat) : Prop :=
  PencilLimit κ CubicState.Selected (fun _ ρ q u v => Strip.contentCost ρ q u v)

theorem SelectedContentLimit.strips (h : SelectedContentLimit κ) : SelectedStripLimit κ := by
  intro u hu hp α hc ha q ρ hq hr hρ
  obtain ⟨φ,T,hφ,hcap,hdiag,hT,htr⟩ := h u hu hp α hc ha q ρ hq hr hρ
  refine ⟨φ,T,hφ,hcap,hdiag,?_,htr⟩
  intro L b z J hb hJ hdet δ hδ
  have he := Strip.uniform_spectral (u := u ∘ φ) (hp.comp hφ.tendsto_atTop)
    (fun i => (hc i).comp hφ.tendsto_atTop) hq hr b (half_pos hδ)
  filter_upwards [he,hT L b z J hb hJ hdet (δ/2) (half_pos hδ)] with j hj htest
  obtain ⟨S,v,ht,hv,hb',hcost⟩ := htest
  refine ⟨S,v,ht,hv,hb',?_⟩
  have hdrop := hj S v ht hb'.le
  simp only [Function.comp_apply] at hdrop
  rw [abs_lt] at hdrop hcost ⊢
  constructor <;> linarith

end SecantCubic
