import SecantCubic.CubicLimit
import SecantThreshold.Gradient

/-!
# Uniform potential drop for bounded horizontal strips

Embed the color set in three banks and normalize both diagrams by the parent
mass. This lets the ordinary gradient estimate apply even to a single color
of multiplicity three. The changed columns may move with the diagram.
-/

noncomputable section
namespace SecantCubic
open Filter Finset Topology SecantThreshold
open scoped Classical
variable {κ : CubicFormat}

namespace Strip

def emb (κ : CubicFormat) : CubicLetter κ ↪ Letter where
  toFun i := (Fin.castLE (show κ.numColors ≤ 3 by cases κ <;> decide) i.1, i.2)
  inj' := by
    rintro ⟨c,j⟩ ⟨d,k⟩ h
    exact Prod.ext (Fin.ext (congrArg (fun x : Letter => x.1.val) h)) (congrArg (fun x : Letter => x.2) h)

def pad (x : CubicLetter κ → ℝ) (i : Letter) : ℝ :=
  if h : i.1.val < κ.numColors then x (⟨i.1.val,h⟩,i.2) else 0

@[simp] theorem pad_emb (x : CubicLetter κ → ℝ) (i : CubicLetter κ) :
    pad x (emb κ i) = x i := by unfold pad; rw [dite_eq_left (show (emb κ i).1.val < κ.numColors from i.1.isLt)]; rfl

theorem subset (κ : CubicFormat) (L : ℕ) :
    (cubicHeadSet κ L).map (emb κ) ⊆ headSet L := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact mem_product.mpr ⟨mem_univ _,(mem_product.mp hj).2⟩

theorem absent {i : Letter} {L : ℕ} (hi : i ∈ headSet L)
    (h : i ∉ (cubicHeadSet κ L).map (emb κ)) : κ.numColors ≤ i.1.val := by
  by_contra! hlt
  exact h (mem_map.mpr ⟨(⟨i.1.val,hlt⟩,i.2),mem_product.mpr
    ⟨mem_univ _,(mem_product.mp hi).2⟩,rfl⟩)

theorem powers (x : CubicLetter κ → ℝ) (L : ℕ) {q : ℝ} (hq : 1 < q) :
    ∑ i ∈ headSet L, pad x i ^ q = ∑ i ∈ cubicHeadSet κ L, x i ^ q := by
  rw [← sum_subset (subset κ L) (f := fun i => pad x i ^ q) (fun i hi hn => by
    simp [pad,not_lt.mpr (absent hi hn), Real.zero_rpow (by linarith : q ≠ 0)]), sum_map]
  simp only [pad_emb]

def mass (u : CubicState κ) := 3 * u.p

theorem off (u : CubicState κ) {i : CubicLetter κ} (hi : i ∉ cubicHeadSet κ (mass u)) :
    u.n i = 0 := by
  have h : mass u ≤ i.2 := by simpa [cubicHeadSet] using hi
  exact u.outside i.1 i.2 ((Nat.mul_le_mul_right _ (CubicState.mult_le_three i.1)).trans h)

def scaled (u : CubicState κ) (N : ℕ) := pad (fun i => (u.n i : ℝ) / N)

theorem radius (u : CubicState κ) {N : ℕ} (hle : mass u ≤ N) (hn : 0 < N)
    {q : ℝ} (hq : 1 < q) :
    (N : ℝ) * Rq q (headSet N) (scaled u N) = u.R q := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  unfold Rq scaled CubicState.R
  rw [powers _ _ hq]
  simp_rw [fun i => Real.div_rpow (Nat.cast_nonneg (u.n i)) hp.le q, ← sum_div]
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.rpow_rpow_inv hp.le (by linarith : q ≠ 0), mul_div_cancel₀ _ hp.ne']
  unfold Rq
  rw [← sum_subset (cubicHead_mono (κ := κ) hle) (f := fun i => (u.n i : ℝ)^q)
    (fun i _ hi => by simp [off u hi, Real.zero_rpow (by linarith : q ≠ 0)])]
  rfl

theorem mass_bound (u : CubicState κ) {N : ℕ} (hle : mass u ≤ N)
    (c : Fin 3) (s : Finset ℕ) : ∑ k ∈ s, scaled u N (c,k) ≤ 1 := by
  by_cases hc : c.val < κ.numColors
  · let d : κ.Color := ⟨c.val,hc⟩
    have h : ∑ k ∈ s, (u.n (d,k) : ℝ) ≤ (N : ℝ) := by
      have hh := sum_le_sum_of_subset_of_nonneg (s := s ∩ range (κ.mult d * u.p))
        (f := fun k => u.n (d,k)) inter_subset_right (fun _ _ _ => Nat.zero_le _)
      rw [u.total] at hh
      have he : ∑ k ∈ s ∩ range (κ.mult d * u.p), u.n (d,k) = ∑ k ∈ s, u.n (d,k) :=
        sum_subset inter_subset_left fun k hk hnk => u.outside d k (by simpa [hk] using hnk)
      rw [he] at hh
      exact_mod_cast hh.trans ((Nat.mul_le_mul_right _ (CubicState.mult_le_three d)).trans hle)
    simp only [scaled,pad,hc, dite_true, ← sum_div]
    exact div_le_one_of_le₀ h (Nat.cast_nonneg _)
  · simp [scaled,pad,hc]


def changes (u v : CubicState κ) := (cubicHeadSet κ (mass u)).filter fun i => v.n i < u.n i

theorem drop {u v : CubicState κ} {S : Finset (Fin u.p)} (h : u.Tail S v)
    (i : CubicLetter κ) :
    u.n i = v.n i + if i ∈ changes u v then 1 else 0 := by
  obtain ⟨hl,hh⟩ := h.2.2.2.1 i
  by_cases hi : i ∈ cubicHeadSet κ (mass u)
  · simp only [changes,mem_filter,hi,true_and]; split <;> omega
  · simp only [changes,mem_filter,hi,false_and,ite_false]
    have := off u hi
    omega

theorem changes_card {u v : CubicState κ} {S : Finset (Fin u.p)} (h : u.Tail S v) :
    (changes u v).card = 3 * S.card := by
  have hp := h.2.2.1
  have hm : mass v ≤ mass u := by unfold mass; omega
  have ht (x : CubicState κ) : ∑ i ∈ cubicHeadSet κ (mass x), x.n i = mass x := by
    unfold mass; exact_mod_cast x.total_mass
  have hv : ∑ i ∈ cubicHeadSet κ (mass u), v.n i = mass v := by
    rw [← sum_subset (cubicHead_mono hm) (fun i _ hi => off v hi)]
    exact ht v
  have hc : ∑ i ∈ cubicHeadSet κ (mass u), (if i ∈ changes u v then 1 else 0 : ℕ) =
      (changes u v).card := by
    rw [← card_filter,filter_mem_eq_inter,changes,inter_eq_right.mpr (filter_subset _ _)]
  have he := ht u
  rw [sum_congr rfl (fun i _ => drop h i),sum_add_distrib,hv,hc] at he
  unfold mass at he
  omega

theorem scaled_profile (u : ℕ → CubicState κ) (N : ℕ → ℕ)
    (hN : ∀ j, mass (u j) ≤ N j) (α : CubicLetter κ → ℝ)
    (ht : ∀ i, Tendsto (fun j => ((u j).n i : ℝ) / (N j : ℝ)) atTop (𝓝 (α i))) :
    Profile (fun j => scaled (u j) (N j)) (pad α) := by
  refine ⟨?_,?_,fun j => mass_bound _ (hN j),?_⟩
  · intro j i; dsimp only [scaled,pad]; split <;> positivity
  · intro j c a b hab
    by_cases hc : c.val < κ.numColors
    · simp only [scaled,pad,hc,dite_true]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((u j).sorted _ hab)) (Nat.cast_nonneg _)
    · simp [scaled,pad,hc]
  · intro i
    by_cases hi : i.1.val < κ.numColors
    · simpa only [scaled,pad,hi,dite_true] using ht (⟨i.1.val,hi⟩,i.2)
    · simp [scaled,pad,hi]


theorem scaled_drop {u v : CubicState κ} {S : Finset (Fin u.p)} (h : u.Tail S v)
    (i : Letter) :
    scaled u (mass u) i - scaled v (mass u) i =
      if i ∈ (changes u v).map (emb κ) then 1 / (mass u : ℝ) else 0 := by
  by_cases hi : i.1.val < κ.numColors
  · let k : CubicLetter κ := (⟨i.1.val,hi⟩,i.2)
    have he : i = emb κ k := rfl
    rw [he,scaled,scaled,pad_emb,pad_emb]
    simp only [mem_map' (emb κ)]
    rw [drop h k]
    split <;> simp [add_div]
  · have hn : i ∉ (changes u v).map (emb κ) := by
      intro hx
      obtain ⟨k,_,rfl⟩ := mem_map.mp hx
      exact hi k.1.isLt
    simp [scaled,pad,hi,hn]

/-- Equation (6) for the actual column data of any bounded sequence of tails. -/
theorem gradient {u v : ℕ → CubicState κ} {S : ∀ j, Finset (Fin (u j).p)}
    {B : ℕ} (ht : ∀ j, (u j).Tail (S j) (v j)) (hb : ∀ j, (S j).card ≤ B)
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : CubicLetter κ → ℝ} (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {q ρ : ℝ} (hq : 1 < q) (hr : 0 < ρ)
    (hρ : Tendsto (fun L => ∑ i ∈ cubicHeadSet κ L, α i ^ q) atTop (𝓝 (ρ^q))) :
    Tendsto (fun j => (u j).R q - (v j).R q -
      ∑ i ∈ changes (u j) (v j), cubicWeight α ρ q i) atTop (𝓝 0) := by
  let N := fun j => mass (u j)
  let a := fun i => α i / 3
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun j => show (u j).p ≤ N j by unfold N mass; omega) hp
  have hv (j) : mass (v j) ≤ N j := by
    have := (ht j).2.2.1
    unfold N mass; omega
  have hx (i) : Tendsto (fun j => ((u j).n i : ℝ) / (N j : ℝ)) atTop (𝓝 (a i)) := by
    apply ( (hc i).div_const 3).congr
    intro j
    simp [CubicState.profile,N,mass,div_div, mul_comm]
  have hy (i) : Tendsto (fun j => ((v j).n i : ℝ) / (N j : ℝ)) atTop (𝓝 (a i)) := by
    have hz : Tendsto (fun j => 1 / (N j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using (hx i).sub hz) (hx i) ?_ ?_
    · intro j
      dsimp only
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact sub_le_iff_le_add.mpr (by exact_mod_cast ((ht j).2.2.2.1 i).2)
    · exact fun j => div_le_div_of_nonneg_right (Nat.cast_le.mpr ((ht j).2.2.2.1 i).1)
        (Nat.cast_nonneg _)
  have hrad : Tendsto (fun L => ∑ i ∈ headSet L, pad a i ^ q) atTop (𝓝 ((ρ/3)^q)) := by
    simp_rw [powers _ _ hq]
    have hnn (i) : 0 ≤ α i := ge_of_tendsto (hc i)
      (Eventually.of_forall fun j => ((u j).profile_mem i).1)
    unfold a
    simp_rw [fun i => Real.div_rpow (hnn i) (by norm_num : (0 : ℝ) ≤ 3) q, ← sum_div,
      Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 3)]
    exact hρ.div_const _
  let t j := (changes (u j) (v j)).map (emb κ)
  have hsub (j) : t j ⊆ headSet (N j) :=
    (map_subset_map.mpr (filter_subset _ _)).trans (subset κ (N j))
  have hcard (j) : (t j).card ≤ 3 * B := by
    unfold t; rw [card_map,changes_card (ht j)]
    exact Nat.mul_le_mul_left _ (hb j)
  have h := gradient_estimate N hn (scaled_profile u N (fun _ => le_rfl) a hx)
    (scaled_profile v N hv a hy) hq (by positivity : 0 < ρ / 3) hrad t hsub (3 * B)
    hcard (fun j => scaled_drop (ht j))
  apply h.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  rw [mul_sub,radius (u j) le_rfl hj hq,radius (v j) (hv j) hj hq]
  unfold t
  rw [sum_map]
  simp [weight,pad_emb,a,cubicWeight,div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]


/-- Uniformity over all admissible tails, even when the block and the tail
are chosen after the parent is known. -/
theorem uniform {u : ℕ → CubicState κ} (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : CubicLetter κ → ℝ} (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {q ρ : ℝ} (hq : 1 < q) (hr : 0 < ρ)
    (hρ : Tendsto (fun L => ∑ i ∈ cubicHeadSet κ L, α i ^ q) atTop (𝓝 (ρ^q)))
    (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ S v, (u j).Tail S v → S.card ≤ B →
      |(u j).R q - v.R q - ∑ i ∈ changes (u j) v, cubicWeight α ρ q i| < δ := by
  rw [eventually_atTop]
  by_contra! h
  choose φ hφ S v ht hb he using h
  have htend : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have ht' : ∀ j, (u (φ j)).Tail (S j) (v j) := ht
  have hl := gradient (u := u ∘ φ) (S := S) (v := v) ht' hb (hp.comp htend)
    (fun i => (hc i).comp htend) hq hr hρ
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hl δ hδ).exists
  rw [Real.dist_eq,sub_zero] at hj
  exact (he j).not_gt hj

end Strip


/-- The outstanding model only needs to match the weights of the columns
actually shortened. The norm drop follows from the uniform estimate. -/
def SelectedStripLimit (κ : CubicFormat) : Prop :=
  PencilLimit κ CubicState.Selected
    (fun α ρ q u v => ∑ i ∈ Strip.changes u v, cubicWeight α ρ q i)

theorem SelectedStripLimit.positive (h : SelectedStripLimit κ) :
    PositiveLimit κ CubicState.Selected := by
  intro u hu hp α hc ha q ρ hq hr hρ
  obtain ⟨φ,T,hφ,hcap,hdiag,hT,htr⟩ := h u hu hp α hc ha q ρ hq hr hρ
  refine ⟨φ,T,hφ,hcap,hdiag,?_,htr⟩
  intro L b z J hb hJ hdet δ hδ
  have he := Strip.uniform (u := u ∘ φ) (hp.comp hφ.tendsto_atTop)
    (fun i => (hc i).comp hφ.tendsto_atTop) hq hr hρ b (half_pos hδ)
  filter_upwards [he,hT L b z J hb hJ hdet (δ/2) (half_pos hδ)] with j hj htest
  obtain ⟨S,v,ht,hv,hb',hcost⟩ := htest
  refine ⟨S,v,ht,hv,hb',?_⟩
  have hdrop := hj S v ht hb'.le
  simp only [Function.comp_apply] at hdrop
  rw [abs_lt] at hdrop hcost ⊢
  constructor <;> linarith

def SelectedStripLimit.assemble (h : SelectedStripLimit κ) : CubicSpectralLimit κ :=
  .ofSelected h.positive

/-- Conditional endpoint and directional-budget consequences for the concrete
extremal weight selection. The remaining hypothesis is visible in the type. -/
theorem threshold_and_budgets_of_strips (h : SelectedStripLimit κ) :
    CubicThreshold (W_cubic κ) ∧
    (∀ K : ℝ, 0 < K → ∀ᶠ d : ℕ in atTop,
      ((⌊K * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d (2*d)) ∧
    (∀ a : ℕ, 1 ≤ a →
      Tendsto (fun d : ℕ => (Pa_cubic κ a d : ℝ) / (d : ℝ)) atTop (𝓝 ((H_kappa κ a : ℝ) / 2))) := by
  have ha := theorem_A κ h.assemble
  refine ⟨ha.1,?_,fun a h1 => ((theorem_B κ h.assemble).1 a h1).1⟩
  apply ha.2.2.2.2.1 (fun d => 2 * d)
  intro c hc
  filter_upwards with d
  push_cast
  exact mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _)

end SecantCubic

