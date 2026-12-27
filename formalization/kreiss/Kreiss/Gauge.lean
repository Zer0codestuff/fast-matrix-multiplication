import Kreiss.Homogeneous
import Kreiss.Critical

noncomputable section
namespace Kreiss
open Real Nat Finset Set

abbrev Test := ℕ × Set.Ico (0:ℝ) 1
instance : Nonempty Test := ⟨(0,⟨0,le_rfl,zero_lt_one⟩)⟩

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
def profile (v : Vec n) (i : ℕ) := if h : i < n+1 then ‖v ⟨i,h⟩‖ else 0
def score (L : ℝ) (v : Vec n) (t : Test) :=
  moment (n+1) t.1 (profile v) t.2.val / L^t.1
def gauge (L : ℝ) (v : Vec n) := ⨆ t : Test, score L v t

theorem profile_nn (v : Vec n) (i : ℕ) : 0 ≤ profile v i := by
  unfold profile; split <;> positivity

theorem score_bdd {L : ℝ} (hL : crit n ≤ L) (v : Vec n) :
    BddAbove (Set.range (score L v)) := by
  have hl := zero_lt_one.trans_le ((one_le_crit n).trans hL)
  refine ⟨∑ i ∈ range (n+1),profile v i,Set.forall_mem_range.mpr ?_⟩
  rintro ⟨m,r,hr⟩
  change moment (n+1) m (profile v) r / L^m ≤ _
  rw [div_le_iff₀ (by positivity),moment,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_comm (profile v i)]
  exact mul_le_mul_of_nonneg_right
    (weight_crit (Nat.lt_succ_iff.mp (mem_range.mp hi)) hL hr.1 hr.2) (profile_nn v i)

theorem moment_le_gauge {L : ℝ} (hL : crit n ≤ L) (v : Vec n) (m : ℕ)
    {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) : moment (n+1) m (profile v) r ≤ gauge L v * L^m := by
  have hl := zero_lt_one.trans_le ((one_le_crit n).trans hL)
  exact (div_le_iff₀ (by positivity : 0 < L^m)).mp (le_ciSup (score_bdd hL v) (m,⟨r,hr⟩))

theorem gauge_first {L : ℝ} (hL : crit n ≤ L) (v : Vec n) : ‖v 0‖ ≤ gauge L v := by
  have hh := moment_le_gauge hL v 0 (r := 0) ⟨le_rfl,zero_lt_one⟩
  simpa [moment_zero,profile] using hh

theorem gauge_smul (L : ℝ) (v : Vec n) (c : ℂ) : gauge L (c • v) = ‖c‖ * gauge L v := by
  have he : profile (c • v) = fun i => ‖c‖ * profile v i := by
    funext i
    unfold profile
    split <;> simp
  rw [gauge,gauge,Real.mul_iSup_of_nonneg (norm_nonneg _)]
  congr 1
  funext t
  rw [score,score,he,moment_smul,mul_div_assoc]

theorem gauge_add {L : ℝ} (hL : crit n ≤ L) (x y : Vec n) :
    gauge L (x+y) ≤ gauge L x + gauge L y := by
  have hl := zero_lt_one.trans_le ((one_le_crit n).trans hL)
  apply ciSup_le
  rintro ⟨m,r,hr⟩
  change moment (n+1) m (profile (x+y)) r / L^m ≤ _
  rw [div_le_iff₀ (by positivity), add_mul]
  apply le_trans _ (add_le_add (moment_le_gauge hL x m hr) (moment_le_gauge hL y m hr))
  rw [moment,moment,moment,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nn m i hr.1 hr.2)
  unfold profile
  split
  · exact norm_add_le _ _
  · simp

theorem gauge_zero_iff {L : ℝ} (hL : crit n ≤ L) (v : Vec n) : gauge L v = 0 ↔ v = 0 := by
  constructor
  · intro he
    funext i
    have hr : (1/2:ℝ) ∈ Set.Ico (0:ℝ) 1 := by constructor <;> norm_num
    have hh := moment_le_gauge hL v 1 hr
    rw [he,zero_mul,moment] at hh
    have h := (single_le_sum (f := fun j => weight 1 j (1/2) * profile v j)
      (fun j _ => mul_nonneg (weight_nn 1 j hr.1 hr.2) (profile_nn v j))
      (mem_range.mpr i.isLt)).trans hh
    have hw : 0 < weight 1 i.val (1/2) := by
      simp only [weight,multichoose_one,Nat.cast_one]
      positivity
    have hz := nonpos_of_mul_nonpos_right h hw
    rw [profile,dite_eq_left i.isLt] at hz
    exact norm_le_zero_iff.mp hz
  · rintro rfl
    simpa using gauge_smul L (0:Vec n) 0

def spike (n : ℕ) : Vec n := fun i => if i = Fin.last n then 1 else 0

theorem spike_moment (n m : ℕ) (r : ℝ) :
    moment (n+1) m (profile (spike n)) r = weight m n r := by
  have he (i : ℕ) : profile (spike n) i = if i = n then 1 else 0 := by
    by_cases h : i < n+1
    · simp [profile, h,spike,Fin.ext_iff]; split <;> simp
    · simp [profile,h,show i ≠ n by omega]
  simp [moment,he]

theorem gauge_spike {L : ℝ} (hL : crit n ≤ L) (hn : 1 ≤ n) :
    gauge L (spike n) ≤ 1 / (Cstar (n+1)*L) := by
  have hl := zero_lt_one.trans_le ((one_le_crit n).trans hL)
  have hc := Cstar_pos (n+1)
  apply ciSup_le
  rintro ⟨m,r,hr⟩
  change moment (n+1) m (profile (spike n)) r / L^m ≤ _
  rw [spike_moment, div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases hm : m = 0
  · simp [hm,weight_zero,show n ≠ 0 by omega]
  have hh := (diagonal_crit (show 1 ≤ m by omega) hn hr.1 hr.2).trans
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_crit n)) hL _)
  have he := mul_le_mul_of_nonneg_right hh hl.le
  rw [← pow_succ,Nat.sub_add_cancel (by omega)] at he
  linarith
end Kreiss
