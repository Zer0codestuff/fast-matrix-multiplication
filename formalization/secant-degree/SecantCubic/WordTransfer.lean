import SecantCubic.Realization

/-!
# Uniform transfer from an ordered head word to a selected tail

The total error controls all elementary positions at once. Neither the
assignment nor the selected packet needs to be fixed before taking limits.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Selection SignedModel Filter Topology
open scoped Classical

variable {κ : CubicFormat} {p t h b : ℕ} {u : CubicState κ}

theorem suffix_card (ht : t + b = p) (c : κ.Color) :
    (suffixSet (Length p c) (Length t c)).card = κ.mult c * b := by
  change (last (Length p c) (Length t c)).card = _
  rw [last_card (length_le (by omega : t ≤ p) c)]
  simp [Length,← ht,Nat.mul_add]

theorem head_card (κ : CubicFormat) (ht : t + b = p) :
    Fintype.card (Head κ p t) = 3 * b := by
  simp only [Head,Fintype.card_sigma,Fintype.card_coe,suffix_card ht,← Finset.sum_mul,κ.sum_mult]

def totalCap (p h b : ℕ) : ℝ :=
  (3 * (b : ℝ)) * (4 * errorCap p h + 6 * (3 * (b : ℝ))^2)

def overlap (t : ℕ) (A : Realization u h) (R : Assignment κ u.p h) :=
  ‖inner (test t (rules u.diagram R) A.state)
    (A.model.map (cubicProject (last u.p t) u.f))‖

theorem total_error (ht : t + b = u.p) (A : Realization u h) (R : Assignment κ u.p h) :
    ∑ k : Head κ u.p t, massSq (defect (test t (rules u.diagram R) A.state) k
      (target u.diagram R k)) ≤ totalCap u.p h b := by
  let B := 4 * errorCap u.p h + 6 * (3 * (b : ℝ))^2
  refine (sum_le_card_nsmul _ _ B (fun k _ => ?_)).trans_eq ?_
  · refine (test_error _ k _ _).trans ?_
    rw [A.normalized,mul_one,suffix_card ht]
    have hm : ((κ.mult k.1 * b : ℕ) : ℝ) ≤ 3 * b := by
      exact_mod_cast Nat.mul_le_mul_right b (CubicState.mult_le_three k.1)
    exact add_le_add (mul_le_mul_of_nonneg_left (A.letter_bound R k) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (by norm_num))
  · rw [card_univ,head_card κ ht,nsmul_eq_mul]
    simp only [B,totalCap,Nat.cast_mul,Nat.cast_ofNat]

theorem cap_limit {p h : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (hh : Tendsto h atTop atTop) (hr : Tendsto (fun j => (h j : ℝ) / p j) atTop (𝓝 0))
    (b : ℕ) : Tendsto (fun j => totalCap (p j) (h j) b / (p j : ℝ)^2) atTop (𝓝 0) := by
  have hx : Tendsto (fun j => 3 / ((h j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j => le_add_of_nonneg_right (by norm_num : 0 ≤ (1 : ℝ)))
      (tendsto_natCast_atTop_atTop.comp hh))
  have hy : Tendsto (fun j => 1 / (p j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
  have he := ((((hx.pow 2).add (((hr.const_mul 2).add hy).mul_const 6)).const_mul 4).add
    ((hy.pow 2).const_mul (6 * (3 * (b : ℝ))^2))).const_mul (3 * (b : ℝ))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with j hj
  have hn : (p j : ℝ) ≠ 0 := by positivity
  unfold totalCap errorCap
  field_simp
  ring

theorem supported_word (hu : u.Selected) (ht : t + b = u.p) (hb : 0 < b)
    (A : Realization u h) (R : Assignment κ u.p h) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (ho : η ≤ overlap t A R)
    (he : totalCap u.p h b / (u.p : ℝ)^2 < ε^2 * η^2) :
    ∃ (v : CubicState κ) (w : Head κ u.p t → ℝ), u.Tail (last u.p t) v ∧ v.Selected ∧
      (∀ k, |w k / u.p - target u.diagram R k / u.p| < ε) ∧
      ∀ g : ℝ → ℝ, ∑ i ∈ Strip.changes u v, g (YD.cellContent (v.n i,i.2)) =
        ∑ k, g (w k) := by
  have hp : 0 < (u.p : ℝ) := by exact_mod_cast (show 0 < u.p by omega)
  have hm : totalCap u.p h b < (ε * u.p)^2 * η^2 := by
    rw [div_lt_iff₀ (by positivity)] at he
    exact he.trans_eq (by ring)
  obtain ⟨v,w,hv,hs,_,hw,heq⟩ := Model.transfer u hu (by omega : t < u.p) A.model
    _ (target u.diagram R) (mul_pos hε hp) hη.le ho (A.projected _)
    ((total_error ht A R).trans_lt hm)
  refine ⟨v,w,hv,hs,fun k => ?_,heq⟩
  rw [← sub_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact hw k

def odd {h : ℕ} (l : StepClass (2*h)) : Option ℕ :=
  match l with
  | none => none
  | some j => if j.val < h then some j.val else none

def weight (α : CubicLetter κ → ℝ) (ρ q : ℝ) (c : κ.Color) (l : StepClass (2*h)) :=
  ((odd l).map (fun j => cubicWeight α ρ q (c,j))).getD 0

def wordWeight (α : CubicLetter κ → ℝ) (ρ q : ℝ) (t : ℕ) (R : Assignment κ p h) :=
  ∑ k : Head κ p t, weight α ρ q k.1 (R k.1 k.2.val)

theorem center_odd (u : CubicState κ) (c : κ.Color) (l : StepClass (2*h)) :
    |max (-(center (u.diagram c) h l)) 0 -
      (((odd l).map (fun j => (u.n (c,j) : ℝ))).getD 0)| ≤ 1 := by
  cases l with
  | none => simp [center,odd]
  | some j =>
    by_cases hj : j.val < h
    · simp only [center,odd,ite_eq_left hj,block_card,peelPop_odd _ _ j hj,
        u.diagram_cols,Option.map_some,Option.getD_some]
      rw [abs_le]
      have hn := Nat.cast_nonneg (α := ℝ) (u.n (c,j.val))
      cases max_choice (-(-1 * ((u.n (c,j.val) : ℝ) - 1))) 0 with
      | inl he => rw [he]; constructor <;> linarith
      | inr he =>
        have := le_max_left (-(-1 * ((u.n (c,j.val) : ℝ) - 1))) 0
        rw [he] at this ⊢
        constructor <;> linarith
    · simp only [center,odd,ite_eq_right hj,Option.map_none,Option.getD_none,sub_zero]
      rw [abs_of_nonneg (le_max_right _ (0 : ℝ))]
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) (block (u.diagram c) h j.val).card])
        (by norm_num)


theorem uniform_profile {u : ℕ → CubicState κ} {α : CubicLetter κ → ℝ}
    (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i, |(u j).profile i - α i| < ε := by
  have hx (i) : Tendsto (fun j => ((u j).n i : ℝ) / (Strip.mass (u j) : ℝ))
      atTop (𝓝 (α i / 3)) := by
    apply ((hc i).div_const 3).congr
    intro j
    simp [CubicState.profile,Strip.mass,div_div,mul_comm]
  have hf := Strip.scaled_profile u (fun j => Strip.mass (u j)) (fun _ => le_rfl) _ hx
  have hh := hf.gradient (fun _ => (1 : ℝ) / 3) tendsto_const_nhds (by norm_num)
    (by norm_num : (1 : ℝ) < 2) ε he
  filter_upwards [hh] with j hj i
  have hi := hj (Strip.emb κ i)
  simp only [SecantThreshold.weight,Strip.scaled,Strip.pad_emb] at hi
  rw [show ((u j).n i : ℝ) / (Strip.mass (u j) : ℝ) = (u j).profile i / 3 by
    simp [CubicState.profile,Strip.mass,div_div,mul_comm]] at hi
  norm_num [div_div_div_cancel_right₀] at hi
  exact hi

def oddValue (α : CubicLetter κ → ℝ) (c : κ.Color) (l : StepClass (2*h)) :=
  ((odd l).map fun j => α (c,j)).getD 0

theorem uniform_center {u : ℕ → CubicState κ} {α : CubicLetter κ → ℝ}
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ h c (l : StepClass (2*h)),
      |max (-(center ((u j).diagram c) h l / (u j).p)) 0 - oddValue α c l| < ε := by
  have hz : Tendsto (fun j => 1 / ((u j).p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
  filter_upwards [hz.eventually (gt_mem_nhds (half_pos he)),uniform_profile hc (half_pos he),
    hp.eventually (eventually_gt_atTop 0)] with j hj hu hjp h c l
  have hp' : 0 < ((u j).p : ℝ) := by exact_mod_cast hjp
  have h1 := div_le_div_of_nonneg_right (center_odd (u j) c l) hp'.le
  rw [← abs_of_pos hp'] at h1
  have hd : Monotone (fun x : ℝ => x / (u j).p) :=
    fun _ _ h => div_le_div_of_nonneg_right h hp'.le
  rw [← abs_div,abs_of_pos hp',sub_div,hd.map_max,
    zero_div,neg_div] at h1
  have h2 := h1.trans_lt hj
  unfold oddValue
  cases hh : odd l with
  | none => simpa [hh] using h2.trans (half_lt_self he)
  | some a =>
    simp only [hh,Option.map_some,Option.getD_some] at h2 ⊢
    have ha := hu (c,a)
    unfold CubicState.profile at ha
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h2 ha).trans_eq (add_halves ε))

theorem uniform_word_weight {u : ℕ → CubicState κ} {α : CubicLetter κ → ℝ}
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {ρ q ε : ℝ} (hq : 1 < q) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ j in atTop, ∀ h c (l : StepClass (2*h)) (x : ℝ),
      |x - center ((u j).diagram c) h l / (u j).p| < γ →
      |Strip.spectralWeight ρ q x - weight α ρ q c l| < ε := by
  let f (y : ℝ) := (y / ρ) ^ (q - 1)
  have hf : Continuous f := (continuous_id.div_const ρ).rpow_const
    (fun _ => Or.inr (by linarith))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 4)).uniformContinuousOn_of_continuous hf.continuousOn)
    ε he
  let γ := min (δ/2) (1/2)
  have hg : 0 < γ := by unfold γ; positivity
  refine ⟨γ,hg,?_⟩
  filter_upwards [uniform_center hp hc hg] with j hj h c l x hx
  have ha : oddValue α c l ∈ Set.Icc (0 : ℝ) 3 := by
    unfold oddValue
    cases odd l with
    | none => norm_num
    | some a =>
      exact isClosed_Icc.mem_of_tendsto (hc (c,a))
        (Eventually.of_forall fun k => (u k).profile_mem (c,a))
  have hy := hj h c l
  have hb : |max (-x) 0 - oddValue α c l| < γ + γ := by
    refine (abs_sub_le _ _ _).trans_lt (add_lt_add ?_ hy)
    refine (abs_max_sub_max_le_abs _ _ _).trans_lt ?_
    rwa [neg_sub_neg,abs_sub_comm]
  have hv : f (oddValue α c l) = weight α ρ q c l := by
    unfold f oddValue weight
    cases odd l <;> simp [cubicWeight,Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  rw [← hv]
  have h4 : max (-x) 0 ≤ 4 := by
    linarith [(abs_lt.mp hb).2,ha.2,show γ ≤ 1/2 from min_le_right _ _]
  rw [← Real.dist_eq]
  exact hd _ ⟨le_max_right _ _,h4⟩ _ ⟨ha.1,ha.2.trans (by norm_num)⟩
    (by rw [Real.dist_eq]; linarith [show γ ≤ δ/2 from min_le_left _ _])


/-- A lower bound on the overlap of a single ordered assignment suffices
for a selected tail. The conclusion is uniform in the realization. -/
theorem word_transfer {u : ℕ → CubicState κ} (hu : ∀ j, (u j).Selected)
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : CubicLetter κ → ℝ}
    (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {h : ℕ → ℕ} (hh : Tendsto h atTop atTop)
    (hr : Tendsto (fun j => (h j : ℝ) / (u j).p) atTop (𝓝 0))
    {q η δ : ℝ} (ρ : ℝ) (hq : 1 < q) (hb : 0 < b) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ t, t + b = (u j).p →
      ∀ (A : Realization (u j) (h j)) (R : Assignment κ (u j).p (h j)),
      η ≤ overlap t A R →
      ∃ v, (u j).Tail (last (u j).p t) v ∧ v.Selected ∧
        |Strip.contentCost ρ q (u j) v - wordWeight α ρ q t R| < δ := by
  let ε := δ / (3 * (b : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨γ,hγ,hw⟩ := uniform_word_weight (ρ := ρ) hp hc hq he
  filter_upwards [hw,(cap_limit hp hh hr b).eventually
    (gt_mem_nhds (by positivity : 0 < γ^2 * η^2))] with j hj hcap t ht A R ho
  obtain ⟨v,w,hv,hs,ha,hg⟩ := supported_word (hu j) ht hb A R hγ hη ho hcap
  refine ⟨v,hv,hs,?_⟩
  unfold Strip.contentCost wordWeight
  rw [hg (fun x => Strip.spectralWeight ρ q (x / (u j).p)),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (sum_le_card_nsmul _ _ ε (fun k _ => (hj _ _ _ _ (ha k)).le)).trans_lt ?_
  rw [card_univ,head_card κ ht,nsmul_eq_mul]
  push_cast
  calc
    _ < (3 * (b : ℝ) + 1) * ε := by gcongr; linarith
    _ = δ := mul_div_cancel₀ _ (by positivity)

end SecantCubic.Cut
