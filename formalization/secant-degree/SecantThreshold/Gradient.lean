import SecantThreshold.Limit

noncomputable section
namespace SecantThreshold
open Filter Finset Topology
variable {q ρ : ℝ}

private theorem dual_mass (s : Finset Letter) (x : Letter → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : 1 < q) (hp : 0 < Rq q s x) :
    ∑ i ∈ s, (x i / Rq q s x)^q = 1 := by
  simp_rw [fun i => Real.div_rpow (hx i) hp.le q,← sum_div]
  have e : (Rq q s x)^q = ∑ i ∈ s, x i ^ q :=
    Real.rpow_inv_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hx i) _) (by linarith)
  rw [← e,div_self (by positivity)]

theorem norm_support (s : Finset Letter) (x y : Letter → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hq : 1 < q) (hp : 0 < Rq q s x) :
    Rq q s x - Rq q s y ≤ ∑ i ∈ s, (x i - y i)*weight x (Rq q s x) q i := by
  let w := weight x (Rq q s x) q
  have hn (i) := div_nonneg (hx i) hp.le
  have hc := Real.HolderConjugate.conjExponent hq
  have he : ∑ i ∈ s, (w i)^(Real.conjExponent q) = 1 := by
    have e : (q-1)*Real.conjExponent q = q := by linarith [hc.mul_eq_add]
    simp only [w,weight, ← Real.rpow_mul (hn _),e]
    exact dual_mass _ _ hx hq hp
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := y) (g := w) hc (fun i _ => hy i)
    (fun i _ => Real.rpow_nonneg (hn i) _)
  rw [he, Real.one_rpow, mul_one, one_div] at h
  have id (i) : x i*w i = Rq q s x * (x i / Rq q s x)^q := by
    rw [show (x i / Rq q s x)^q = (x i / Rq q s x)*w i by
      unfold w weight
      conv => lhs; arg 2; rw [show q = 1+(q-1) by ring]
      rw [Real.rpow_add_of_nonneg (hn i) (by norm_num) (by linarith),Real.rpow_one]]
    rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
  change _ ≤ ∑ i ∈ s, (x i-y i)*w i
  simp_rw [sub_mul,sum_sub_distrib,id,← Finset.mul_sum,dual_mass _ _ hx hq hp,mul_one]
  exact sub_le_sub_left h _

def Profile (x : ℕ → Letter → ℝ) (α : Letter → ℝ) : Prop :=
  (∀ j i, 0 ≤ x j i) ∧ (∀ j a, Antitone (fun k => x j (a,k))) ∧
  (∀ j a (s : Finset ℕ), ∑ k ∈ s, x j (a,k) ≤ 1) ∧
  ∀ i, Tendsto (fun j => x j i) atTop (𝓝 (α i))

namespace Profile
variable {x : ℕ → Letter → ℝ} {α : Letter → ℝ} (h : Profile x α)
include h

theorem height (j L : ℕ) (i : Letter) (hi : L ≤ i.2) : x j i ≤ ((L : ℝ)+1)⁻¹ := by
  have le := (sum_le_sum (s := range (L+1)) (f := fun _ => x j i)
    (fun k hk => h.2.1 j i.1 ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hi))).trans
      (h.2.2.1 j i.1 _)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at le
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact le

theorem radius (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (hq : 1 < q) (hr : 0 < ρ)
    (hρ : Tendsto (fun L => ∑ i ∈ headSet L, α i ^ q) atTop (𝓝 (ρ^q))) :
    Tendsto (fun j => Rq q (headSet (p j)) (x j)) atTop (𝓝 ρ) := by
  have hq0 : 0 < q := by linarith
  have ht : Tendsto (fun L : ℕ => 3*(((L : ℝ)+1)⁻¹ ^ (q-1))) atTop (𝓝 0) := by
    have he : Tendsto (fun L : ℕ => ((L : ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ =>
        show (n : ℝ) ≤ (n : ℝ)+1 by simp) tendsto_natCast_atTop_atTop)
    simpa [Real.zero_rpow (by linarith : q-1 ≠ 0)] using
      (he.rpow_const (Or.inr (by linarith : 0 ≤ q-1))).const_mul (3 : ℝ)
  suffices hh : Tendsto (fun j => ∑ i ∈ headSet (p j), x j i ^ q) atTop (𝓝 (ρ^q)) by
    simpa [Rq,Real.rpow_rpow_inv hr.le hq0.ne'] using
      hh.rpow_const (Or.inr (show 0 ≤ q⁻¹ by positivity))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε3 : 0 < ε/3 := by positivity
  obtain ⟨L,hl,hb⟩ := ((Metric.tendsto_nhds.mp hρ _ hε3).and
    (ht.eventually (gt_mem_nhds hε3))).exists
  have hi := tendsto_finsetSum (headSet L) fun i _ =>
    (h.2.2.2 i).rpow_const (Or.inr hq0.le)
  filter_upwards [hp.eventually (eventually_ge_atTop L),
    Metric.tendsto_nhds.mp hi _ hε3] with j hj hh
  have he : headSet (p j) \ headSet L =
      univ ×ˢ (range (p j) \ range L) := by ext i; simp [headSet]
  have tail : ∑ i ∈ headSet (p j) \ headSet L, (x j i)^q ≤
      3 * (((L : ℝ)+1)⁻¹ ^ (q-1)) := by
    rw [he,sum_product]
    have le (a : Fin 3) := uniform_tail (fun k => x j (a,k)) (fun k => h.1 _ _)
      (h.2.1 j a) (h.2.2.1 j a) L hq (range (p j) \ range L)
      (fun i hi => by simpa using (mem_sdiff.mp hi).2)
    have b := sum_le_sum (s := univ) (fun a _ => le a)
    rw [show 1-q = -(q-1) by ring,Real.rpow_neg (by positivity)] at b
    rw [Real.inv_rpow (by positivity)]
    simpa using b
  have nn := sum_nonneg (s := headSet (p j) \ headSet L)
    (fun i _ => Real.rpow_nonneg (h.1 j i) q)
  rw [← sum_sdiff (head_mono hj) (f := fun i => x j i ^ q)]
  rw [Real.dist_eq,abs_lt] at hl hh ⊢
  constructor <;> linarith

theorem gradient (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 ρ)) (hρ : 0 < ρ)
    (hq : 1 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i, |weight (x j) (r j) q i - weight α ρ q i| < ε := by
  have hz : Tendsto (fun L : ℕ => ((L : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ =>
      show (n : ℝ) ≤ (n : ℝ)+1 by simp) tendsto_natCast_atTop_atTop)
  have ht := (hz.div_const (ρ/2)).rpow_const (Or.inr (by linarith : 0 ≤ q-1))
  rw [zero_div, Real.zero_rpow (by linarith : q-1 ≠ 0)] at ht
  obtain ⟨L,hL⟩ := (ht.eventually (gt_mem_nhds he)).exists
  have head : ∀ᶠ j in atTop, ∀ i ∈ headSet L,
      |weight (x j) (r j) q i - weight α ρ q i| < ε := by
    apply (eventually_all_finite (headSet L).finite_toSet).mpr
    intro i _
    simp only [← Real.dist_eq]
    exact Metric.tendsto_nhds.mp (((h.2.2.2 i).div hr hρ.ne').rpow_const
      (Or.inr (by linarith : 0 ≤ q-1))) _ he
  filter_upwards [head,hr.eventually (lt_mem_nhds (show ρ/2 < ρ by linarith))] with j hj hrj
  intro i
  by_cases hi : i ∈ headSet L
  · exact hj i hi
  have hil : L ≤ i.2 := by simpa [headSet] using hi
  have hn : 0 ≤ α i := ge_of_tendsto (h.2.2.2 i) (Eventually.of_forall fun k => h.1 k i)
  have hu := le_of_tendsto (h.2.2.2 i) (Eventually.of_forall fun k => h.height k L i hil)
  have small (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ ((L : ℝ)+1)⁻¹) (hb : ρ/2 ≤ b) :
      0 ≤ (a/b)^(q-1) ∧ (a/b)^(q-1) < ε := by
    have bp : 0 < b := by linarith
    refine ⟨by positivity, lt_of_le_of_lt ?_ hL⟩
    gcongr
  unfold weight
  rw [abs_lt]
  constructor <;> linarith [small _ _ (h.1 j i) (h.height j L i hil) hrj.le,
    small _ _ hn hu (by linarith : ρ/2 ≤ ρ)]
end Profile

private theorem strip_cost (s t : Finset Letter) (ht : t ⊆ s) (x y : Letter → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hq : 1 < q)
    (hp : 0 < Rq q s x) (hp' : 0 < Rq q s y) (p : ℝ) (hp0 : 0 < p)
    (strip : ∀ i, x i - y i = if i ∈ t then 1/p else 0) :
    (∑ i ∈ t, weight y (Rq q s y) q i) ≤ p*(Rq q s x - Rq q s y) ∧
    p*(Rq q s x - Rq q s y) ≤ ∑ i ∈ t, weight x (Rq q s x) q i := by
  have he (f : Letter → ℝ) :
      p * ∑ i ∈ s, (x i - y i) * f i = ∑ i ∈ t, f i := by
    rw [Finset.mul_sum]
    refine (sum_subset (f := fun i => p * ((x i-y i)*f i)) ht ?_).symm.trans ?_
    · intro i _ hi
      simp [strip,hi]
    exact sum_congr rfl fun i hi => by rw [strip,ite_eq_left hi,← mul_assoc,mul_one_div_cancel hp0.ne',one_mul]
  have hi := mul_le_mul_of_nonneg_left (norm_support s y x hy hx hq hp') hp0.le
  simp_rw [show ∀ i, y i - x i = -(x i-y i) from fun i => (neg_sub _ _).symm,
    neg_mul,sum_neg_distrib,mul_neg,he] at hi
  have lo := mul_le_mul_of_nonneg_left (norm_support s x y hx hy hq hp) hp0.le
  rw [he] at lo
  exact ⟨by linarith only [hi],lo⟩

/-- Equation (3) for arbitrary moving horizontal strips of bounded cardinality.
Both profiles are normalized by the original size p. The two supporting
hyperplanes of the q-norm replace integration of its gradient. -/
theorem gradient_estimate {x y : ℕ → Letter → ℝ} {α : Letter → ℝ}
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (hx : Profile x α) (hy : Profile y α) (hq : 1 < q) (hr : 0 < ρ)
    (hρ : Tendsto (fun L => ∑ i ∈ headSet L, α i ^ q) atTop (𝓝 (ρ^q)))
    (t : ℕ → Finset Letter) (ht : ∀ j, t j ⊆ headSet (p j))
    (B : ℕ) (hb : ∀ j, (t j).card ≤ B)
    (strip : ∀ j i, x j i - y j i = if i ∈ t j then 1/(p j : ℝ) else 0) :
    Tendsto (fun j => (p j : ℝ)*(Rq q (headSet (p j)) (x j) - Rq q (headSet (p j)) (y j)) -
      ∑ i ∈ t j, weight α ρ q i) atTop (𝓝 0) := by
  have rx := hx.radius p hp hq hr hρ
  have ry := hy.radius p hp hq hr hρ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/((B : ℝ)+1)
  have he : 0 < δ := by unfold δ; positivity
  filter_upwards [hp.eventually (eventually_gt_atTop 0), rx.eventually (lt_mem_nhds hr),
    ry.eventually (lt_mem_nhds hr),hx.gradient _ rx hr hq δ he,hy.gradient _ ry hr hq δ he]
    with j hj ex ey gx gy
  obtain ⟨lo,hi⟩ := strip_cost _ _ (ht j) _ _ (hx.1 j) (hy.1 j) hq ex ey _
    (by exact_mod_cast hj : 0 < (p j : ℝ)) (strip j)
  have err (w : Letter → ℝ) (hw : ∀ i, |w i - weight α ρ q i| < δ) :
      |(∑ i ∈ t j, w i) - ∑ i ∈ t j, weight α ρ q i| < ε := by
    rw [← sum_sub_distrib]
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    apply lt_of_le_of_lt (sum_le_card_nsmul _ _ δ (fun i _ => (hw i).le))
    rw [nsmul_eq_mul]
    have lt : ((t j).card : ℝ) < B+1 := by exact_mod_cast Nat.lt_succ_of_le (hb j)
    exact (mul_lt_mul_of_pos_right lt he).trans_eq (mul_div_cancel₀ _ (by positivity))
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨lt_of_lt_of_le (abs_lt.mp (err _ gy)).1 (sub_le_sub_right lo _),
    lt_of_le_of_lt (sub_le_sub_right hi _) (abs_lt.mp (err _ gx)).2⟩
end SecantThreshold
