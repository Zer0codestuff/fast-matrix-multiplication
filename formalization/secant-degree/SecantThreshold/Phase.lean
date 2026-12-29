import SecantThreshold.Flattening
import SecantThreshold.Bounds

noncomputable section
namespace SecantThreshold
open SecantDegree Filter Koszul

def LinearDegrees (c : ℝ) : Prop :=
  ∃ M : ℕ, ∀ᶠ d : ℕ in atTop,
    (∀ p : ℕ, p ≤ ⌊c*d⌋₊ → NoEquation (cube d) ⌊c*d⌋₊ p) ∧
    ∃ p ≤ M*d, ∃ F : Poly (cube d), F ≠ 0 ∧ Equation (cube d) ⌊c*d⌋₊ p F

theorem choose_ratio (c : ℝ) (hc : c < 2) :
    ∃ a : ℕ, 1 ≤ a ∧ c * ((2*a).choose a : ℝ) < ((2*a+1).choose a : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(2-c))
  let a := k+1
  refine ⟨a,by omega,?_⟩
  have h : c*((a : ℝ)+1) < 2*a+1 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2-c)] at hk
    unfold a
    push_cast
    linarith
  have he := Nat.choose_mul_succ_eq (2*a) a
  rw [show 2*a+1-a = a+1 by omega] at he
  have he' : ((2*a).choose a : ℝ)*(2*a+1) = ((2*a+1).choose a : ℝ)*(a+1) := by
    exact_mod_cast he
  have hp : (0 : ℝ) < (2*a).choose a := by exact_mod_cast Nat.choose_pos (by omega : a ≤ 2*a)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (a : ℝ)+1)
  linarith only [he',mul_lt_mul_of_pos_left h hp]

theorem packed_rank_gap (M N : ℕ) {c : ℝ} (hc : 0 < c) (hm : 0 < M) (h : c*N < M) :
    ∀ᶠ d : ℕ in atTop, ⌊c*d⌋₊ * N < M*M*(d/M) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((M : ℝ)*M/(M-c*N)))] with d hd
  change (M : ℝ)*M/(M-c*N) < d at hd
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hd
  have lo : d < M*(d/M) + M := by
    have := Nat.div_add_mod d M
    have := Nat.mod_lt d hm
    omega
  have lo' : (d : ℝ) < (M : ℝ)*(↑(d/M : ℕ)) + M := by exact_mod_cast lo
  have hi := Nat.floor_le (by positivity : 0 ≤ c*d)
  have he : (↑⌊c*d⌋₊ : ℝ)*N < (M : ℝ)*M*(↑(d/M : ℕ)) := by
    linarith only [hd,mul_lt_mul_of_pos_left lo' (by exact_mod_cast hm : 0 < (M : ℝ)),
      mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg N)]
  exact_mod_cast he

/-- An entire square minor on packed blocks. Its degree is at most M*d. -/
theorem below_two (c : ℝ) (hc : 0 < c) (hc' : c < 2) : LinearDegrees c := by
  obtain ⟨a,ha,hr⟩ := choose_ratio c hc'
  let n := 2*a+1
  let M := n.choose a
  have hm : 0 < M := Nat.choose_pos (by unfold n;omega)
  have sym : n.choose (a+1) = M := by
    rw [show a+1 = n-a by unfold n;omega]
    exact Nat.choose_symm (by unfold n;omega)
  refine ⟨M,?_⟩
  filter_upwards [packed_rank_gap M ((2*a).choose a) hc hm hr,
    eventually_ge_atTop n] with d hd hn
  refine ⟨fun _ h => elementary _ h,?_⟩
  let b := d/M
  have hb : M*b ≤ d := Nat.mul_div_le d M
  obtain ⟨y⟩ := Function.Embedding.nonempty_of_card_le
    (α := Blade n a × Fin b) (β := Fin d) (by
      rw [Fintype.card_prod,blade_card,Fintype.card_fin,Fintype.card_fin]
      exact hb)
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (α := Blade n (a+1) × Fin b) (β := Fin d) (by
      rw [Fintype.card_prod,blade_card,sym,Fintype.card_fin,Fintype.card_fin]
      exact hb)
  let P : Packing n a b d := ⟨Fin.castLEEmb hn,y,z⟩
  refine ⟨n.choose a * n.choose (a+1) * b,?_,P.equation ?_ ?_⟩
  · rw [sym,mul_assoc]
    exact Nat.mul_le_mul_left M hb
  · rw [sym]
    exact ((square_full a ha).1.trans (pow_two _))
  · rw [sym,show n-1 = 2*a by unfold n;omega]
    exact hd
end SecantThreshold
