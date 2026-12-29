import SecantDegree.ShortBank

/-! Degree gaps for sub-dense three-tensor secants, Sections 1 through 3. -/
noncomputable section
namespace SecantDegree
open Finset
open scoped Classical

variable {p a D H k r m : ℕ}

def shortHeight (p : ℕ) := ⌊2 * (p : ℝ) ^ (2/3 : ℝ)⌋₊

private theorem height_cube (p : ℕ) :
    (2 * (p : ℝ) ^ (2/3 : ℝ))^3 = 8 * (p : ℝ)^2 := by
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Exact integer bounds for the floor in Section 3. -/
theorem short_height_bounds (hp : 0 < p) :
    0 < shortHeight p ∧ shortHeight p ^ 3 ≤ 8 * p^2 ∧ 8 * p^2 < (shortHeight p+1)^3 := by
  have hh : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have lo : (shortHeight p : ℝ) ≤ 2 * (p : ℝ) ^ (2/3 : ℝ) :=
    Nat.floor_le (by positivity)
  have hi : 2 * (p : ℝ) ^ (2/3 : ℝ) < (shortHeight p : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.le_floor ?_,?_,?_⟩
  · have := Real.one_le_rpow hh (by norm_num : (0 : ℝ) ≤ 2/3)
    norm_num
    linarith
  · have h := pow_le_pow_left₀ (by positivity) lo 3
    rw [height_cube] at h
    exact_mod_cast h
  · have h := pow_lt_pow_left₀ hi (by positivity) (by decide : (3 : ℕ) ≠ 0)
    rw [height_cube] at h
    exact_mod_cast h

theorem three_width_arithmetic (hp : 0 < p) (h : 8 * p^2 < (H+1)^3) :
    8 * (p / (H+1))^3 < p := by
  apply Nat.lt_of_mul_lt_mul_left (a := (H+1)^3)
  calc
    _ = 8 * ((H+1)*(p/(H+1)))^3 := by ring
    _ ≤ 8 * p^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le _ _) 3)
    _ = 8 * p^2 * p := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h hp

variable {T : Type} [Fintype T] {d : Fin 3 → ℕ} {A : Finset T} {f : Form d T}

private theorem short_integer (hd : ∀ i, d i ≤ D) (ha : Diag A f) (hn : f ≠ 0)
    (hz : Absent A a f) (hp : 0 < A.card) :
    A.card ≤ 24 * D * a + 8 * a^2 * shortHeight A.card := by
  obtain ⟨x,_⟩ := Function.ne_iff.mp hn
  obtain ⟨j,_⟩ := card_pos.mp hp
  have hD := lt_of_lt_of_le (Nat.zero_lt_of_lt (x 0 j).isLt) (hd 0)
  obtain ⟨ho,_,hw⟩ := short_height_bounds hp
  have le := short_bank_bound hd ha hn hz ho (three_width_arithmetic hp hw)
  nlinarith [Nat.le_mul_of_pos_left a hD]

/-- Equation (6), including arbitrary previously used slots. -/
theorem subdense_height_bound (hd : ∀ i, d i ≤ D) (ha : Diag A f) (hn : f ≠ 0)
    (hz : Absent A a f) :
    (A.card : ℝ) ≤ 24 * D * a + 16 * (a : ℝ)^2 * (A.card : ℝ) ^ (2/3 : ℝ) := by
  by_cases hp : A.card = 0
  · rw [hp,Nat.cast_zero]; positivity
  have h : (A.card : ℝ) ≤ 24 * D * a + 8 * (a : ℝ)^2 * shortHeight A.card := by
    exact_mod_cast short_integer hd ha hn hz (Nat.pos_of_ne_zero hp)
  have lo : (shortHeight A.card : ℝ) ≤ 2 * (A.card : ℝ) ^ (2/3 : ℝ) :=
    Nat.floor_le (by positivity)
  linarith [mul_le_mul_of_nonneg_left lo (sq_nonneg (a : ℝ))]

private theorem sixth_power (hp : 0 < p) (h : p ≤ 24*D*a + 8*a^2*H) (hc : H^3 ≤ 8*p^2) :
    p ≤ max (48*D*a) (32^3*a^6) := by
  by_cases hl : p ≤ 48*D*a
  · exact le_max_of_le_left hl
  have hr : p ≤ 16*a^2*H := by linarith
  apply le_max_of_le_right
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
  calc
    _ = p^3 := by ring
    _ ≤ (16*a^2*H)^3 := Nat.pow_le_pow_left hr _
    _ = (16*a^2)^3 * H^3 := mul_pow _ _ _
    _ ≤ (16*a^2)^3 * (8*p^2) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- Contrapositive of (3) for arbitrary active sets. -/
theorem subdense_block_bound (hd : ∀ i, d i ≤ D) (ha : Diag A f) (hn : f ≠ 0)
    (hz : Absent A a f) : A.card ≤ max (48 * D * a) (32^3 * a^6) := by
  rcases Nat.eq_zero_or_pos A.card with he | hp
  · rw [he]; exact Nat.zero_le _
  exact sixth_power hp (short_integer hd ha hn hz hp) (short_height_bounds hp).2.1

theorem subdense_project_zero (hd : ∀ i, d i ≤ D) (ha : Diag A f)
    (hz : Absent A a f) (hp : max (48 * D * a) (32^3 * a^6) < A.card) : f = 0 := by
  by_contra hn
  exact hp.not_ge (subdense_block_bound hd ha hn hz)

/-- Equation (3) in the polarized pure-power annihilator formulation. -/
theorem subdense_artinian (hd : ∀ i, d i ≤ D) (hf : Diag univ f) (hz : Killed (a+1) f)
    (hp : max (48 * D * a) (32^3 * a^6) < Fintype.card T) : f = 0 :=
  subdense_project_zero hd hf (fun S _ hs => killed_project hz S hs) (by rwa [card_univ])

/-- Slot charge at positive residual size s. -/
def slotCharge (D s : ℕ) : ℝ := 48 * D / (s : ℝ) + 6 / (s : ℝ) ^ (1/6 : ℝ)

def labelBudget (D k : ℕ) := ∑ i ∈ range k, slotCharge D (i+1)

theorem block_charge (hp : 0 < p) (h : p ≤ max (48*D*m) (32^3*m^6)) :
    1 ≤ (m : ℝ) * slotCharge D p := by
  rw [slotCharge,mul_add]
  rcases le_max_iff.mp h with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have he : (p : ℝ) ≤ 48 * D * m := by exact_mod_cast h
    linarith
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (6 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    have he : (p : ℝ) ≤ 32^3 * (m : ℝ)^6 := by exact_mod_cast h
    nlinarith [show 0 ≤ (m : ℝ)^6 by positivity]

theorem harmonic_sum_bound (k : ℕ) :
    ∑ i ∈ range k, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : k = 0
    · simp [h]
    have pos : 0 < (k : ℝ) := by positivity
    have hl := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ)/(k+1) by positivity)
    rw [Real.log_div pos.ne' (by positivity)] at hl
    have he : (k : ℝ)/(k+1) + 1/(k+1) = 1 := by rw [← add_div,div_self (by positivity)]
    rw [sum_range_succ,Nat.cast_succ]
    linarith

private theorem sixth_step (x : ℝ) (hx : 0 ≤ x) :
    1 / (x+1) ^ (1/6 : ℝ) ≤ 6/5 * ((x+1) ^ (5/6 : ℝ) - x ^ (5/6 : ℝ)) := by
  have hp : 0 < x+1 := by positivity
  have hb := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ -(1 / (x+1)) by rw [neg_le_neg_iff,div_le_iff₀ hp]; linarith)
    (by norm_num : (0 : ℝ) ≤ 5/6) (by norm_num)
  rw [show 1 + -(1/(x+1)) = x/(x+1) by field_simp; ring,
    Real.div_rpow hx hp.le,div_le_iff₀ (by positivity)] at hb
  have he : (x+1) ^ (5/6 : ℝ) / (x+1) = 1 / (x+1) ^ (1/6 : ℝ) := by
    rw [div_eq_div_iff hp.ne' (by positivity),← Real.rpow_add hp]
    norm_num
  linarith [show x ^ (5/6 : ℝ) ≤ (x+1) ^ (5/6 : ℝ) - 5/6 * (1/(x+1) ^ (1/6 : ℝ)) by
    rw [← he]; convert hb using 1; ring]

theorem sixth_sum_bound (k : ℕ) :
    ∑ i ∈ range k, 1 / ((i : ℝ)+1) ^ (1/6 : ℝ) ≤ 6/5 * (k : ℝ) ^ (5/6 : ℝ) := by
  induction k with
  | zero => simp [Real.zero_rpow (by norm_num : (5/6 : ℝ) ≠ 0)]
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith [sixth_step k (by positivity)]

theorem label_budget_bound (D k : ℕ) :
    labelBudget D k ≤ 48 * D * (1 + Real.log k) + 40 * (k : ℝ) ^ (5/6 : ℝ) := by
  have hh := mul_le_mul_of_nonneg_left (harmonic_sum_bound k)
    (show (0 : ℝ) ≤ 48 * D by positivity)
  have he (i : ℕ) : slotCharge D (i+1) =
      48 * D * (1 / ((i : ℝ)+1)) + 6 * (1 / ((i : ℝ)+1) ^ (1/6 : ℝ)) := by
    rw [slotCharge,Nat.cast_succ]; ring
  simp only [labelBudget,he,sum_add_distrib,← mul_sum]
  linarith [sixth_sum_bound k, show 0 ≤ (k : ℝ) ^ (5/6 : ℝ) by positivity]

private theorem budget_step (hm : m ≤ p) (hp : 0 < p)
    (h : p ≤ max (48*D*m) (32^3*m^6)) : labelBudget D (p-m) + 1 ≤ labelBudget D p := by
  have eq := sum_range_add (fun i => slotCharge D (i+1)) (p-m) m
  rw [Nat.sub_add_cancel hm] at eq
  unfold labelBudget
  rw [eq]
  apply add_le_add_right
  refine (block_charge hp h).trans ?_
  have e : (m : ℝ) * slotCharge D p = ∑ _i ∈ range m, slotCharge D p := by simp
  rw [e]
  apply sum_le_sum
  intro i hi
  have hi' : p - m + i + 1 ≤ p := by have := mem_range.mp hi; omega
  have le : ((p - m + i + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hi'
  unfold slotCharge
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) le)
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) le (by norm_num)))

/-- Take a largest surviving block, then recurse with all previously used
coordinates as spectators. -/
theorem subdense_cover (hd : ∀ i, d i ≤ D) (ha : Diag A f) (hn : f ≠ 0) :
    ∃ L, Cover A L ∧ projections L f ≠ 0 ∧ (L.length : ℝ) ≤ labelBudget D A.card := by
  induction A using Finset.strongInductionOn generalizing f with
  | _ A ih =>
    rcases Nat.eq_zero_or_pos A.card with he | hp
    · rw [card_eq_zero.mp he]
      exact ⟨[],.nil,hn,by simp [labelBudget]⟩
    let blocks := A.powerset.filter fun S => project S f ≠ 0
    have non : blocks.Nonempty :=
      ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by rwa [project_empty]⟩⟩
    obtain ⟨S,hs,hmax⟩ := exists_max_image _ card non
    obtain ⟨hu,ne⟩ := mem_filter.mp hs
    have sub := mem_powerset.mp hu
    have hz : Absent A S.card f := by
      intro U hU eq
      by_contra he
      have := hmax U (mem_filter.mpr ⟨mem_powerset.mpr hU,he⟩)
      omega
    have h := subdense_block_bound hd ha hn hz
    have pos : 0 < S.card := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0] at h
      exact hp.not_ge (by simpa only [mul_zero,zero_pow (by decide : (6 : ℕ) ≠ 0),max_self] using h)
    have dis : Disjoint S (A \ S) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have ht : A \ S ⊂ A := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨j,hj⟩ := card_pos.mp pos
      exact ⟨j,sub hj,by simp [hj]⟩)
    obtain ⟨L,hL,hne,hl⟩ := ih _ ht ((ha.mono sdiff_subset).project dis) ne
    refine ⟨S::L,.cons sub hL,hne,?_⟩
    rw [List.length_cons,Nat.cast_succ]
    rw [card_sdiff_of_subset sub] at hl
    exact (add_le_add_left hl _).trans (budget_step (card_le_card sub) hp h)

open MvPolynomial

/-- Exact decreasing-charge version of (1). The witness is a concrete
weighted sum of pure tensors. -/
theorem subdense_witness_sum (hd : ∀ i, d i ≤ D) {P : Poly d} (hP : P.IsHomogeneous k)
    (hn : P ≠ 0) :
    ∃ n : ℕ, (n : ℝ) ≤ labelBudget D k ∧ ∃ z v, eval (secantMap d n z v) P ≠ 0 := by
  obtain ⟨g,hg,e⟩ := polarization P hP
  have ne : g ≠ 0 := by
    intro he
    apply hn
    apply MvPolynomial.funext
    intro v
    rw [← e,he]
    simp [diagonal,ml]
  obtain ⟨L,hL,hne,hl⟩ := subdense_cover hd hg ne
  obtain ⟨z,v,hv⟩ := partition_witness hL hg hne le_rfl
  exact ⟨L.length,by simpa using hl,z,v,by rwa [e] at hv⟩

/-- Equation (1). Degree zero uses the empty sum. -/
theorem subdense_witness (hd : ∀ i, d i ≤ D) {P : Poly d} (hP : P.IsHomogeneous k)
    (hn : P ≠ 0) :
    ∃ n : ℕ, (n : ℝ) ≤ 48 * D * (1 + Real.log k) + 40 * (k : ℝ) ^ (5/6 : ℝ) ∧
      ∃ z v, eval (secantMap d n z v) P ≠ 0 := by
  obtain ⟨n,h,ne⟩ := subdense_witness_sum hd hP hn
  exact ⟨n,h.trans (label_budget_bound D k),ne⟩

theorem subdense_no_equation_sum (d : Fin 3 → ℕ) (hd : ∀ i, d i ≤ D)
    (hr : labelBudget D k ≤ r) :
    NoEquation d r k := by
  intro P hP
  obtain ⟨g,hg,e⟩ := polarization P hP.1
  by_cases ne : g = 0
  · apply MvPolynomial.funext
    intro v
    rw [← e,ne]
    simp [diagonal,ml]
  obtain ⟨L,hL,hne,hl⟩ := subdense_cover hd hg ne
  have le : (L.length : ℝ) ≤ r :=
    (show (L.length : ℝ) ≤ labelBudget D k by simpa using hl).trans hr
  obtain ⟨z,v,hv⟩ := partition_witness hL hg hne (Nat.cast_le.mp le : L.length ≤ r)
  exact (hv ((e _).trans ((closure_iff P).mp hP.2 z v))).elim

theorem subdense_no_equation (d : Fin 3 → ℕ) (hd : ∀ i, d i ≤ D)
    (hr : 48 * D * (1 + Real.log k) + 40 * (k : ℝ) ^ (5/6 : ℝ) ≤ r) :
    NoEquation d r k :=
  subdense_no_equation_sum d hd ((label_budget_bound D k).trans hr)

/-- Explicit six-fifths barrier. Both conditions are real inequalities. -/
theorem subdense_six_fifths (d : Fin 3 → ℕ) (hd : ∀ i, d i ≤ D)
    (hk : (k : ℝ) ≤ ((r : ℝ)/80) ^ (6/5 : ℝ))
    (hl : 48 * D * (1 + Real.log k) ≤ (r : ℝ)/2) : NoEquation d r k := by
  have h := Real.rpow_le_rpow (by positivity) hk (by norm_num : (0 : ℝ) ≤ 5/6)
  rw [← Real.rpow_mul (by positivity),show (6/5 : ℝ)*(5/6) = 1 by norm_num,
    Real.rpow_one] at h
  exact subdense_no_equation d hd (by linarith)

end SecantDegree
