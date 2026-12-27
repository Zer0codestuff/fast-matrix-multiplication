import Kreiss.Gauge
import Kreiss.MainTheorem

noncomputable section
namespace Kreiss
open Real Nat Finset
variable {n : ℕ}

def shift (v : Vec n) (i : Fin (n+1)) := if h : i.val+1 < n+1 then v ⟨i.val+1,h⟩ else 0

theorem profile_shift (y : Vec n) (i : ℕ) (hi : i < n+1) :
    ‖shift y ⟨i,hi⟩‖ = profile y (i+1) := by
  simp only [shift,profile]
  split <;> simp

theorem gauge_residual {L : ℝ} (hL : crit n ≤ L) (y : Vec n) {w : ℂ} (hw : ‖w‖ < 1) :
    (1-‖w‖)*gauge L y ≤ L * gauge L (y - w • shift y) := by
  have hl := zero_lt_one.trans_le ((one_le_crit n).trans hL)
  rw [gauge, Real.mul_iSup_of_nonneg (sub_nonneg.mpr hw.le)]
  apply ciSup_le
  rintro ⟨m,r,hr⟩
  change (1-‖w‖) * (moment (n+1) m (profile y) r / L^m) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  obtain ⟨t,ht,he⟩ := merge (n := n) (profile y) (by simp [profile]) m hr ⟨norm_nonneg w,hw⟩
  rw [he,show L * gauge L (y - w • shift y) * L ^ m = gauge L (y-w • shift y) * L^(m+1)
    by rw [pow_succ];ring]
  refine le_trans ?_ (moment_le_gauge hL _ (m+1) ht)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (weight_nn _ _ ht.1 ht.2)
  have hi' := mem_range.mp hi
  dsimp only
  rw [profile,dite_eq_left hi',← profile_shift _ _ hi',profile,dite_eq_left hi']
  simpa only [Pi.sub_apply,Pi.smul_apply,norm_smul] using
    norm_sub_norm_le (y ⟨i,hi'⟩) (w • shift y ⟨i,hi'⟩)

abbrev Threshold (n : ℕ) := {L : ℝ // crit n ≤ L}

/-- A copy of the coordinate space carrying the extremal norm. -/
def Block (n : ℕ) (_L : Threshold n) := Vec n

namespace Block
variable {L : Threshold n}

instance : AddCommGroup (Block n L) := inferInstanceAs (AddCommGroup (Vec n))
instance : Module ℂ (Block n L) := inferInstanceAs (Module ℂ (Vec n))
instance : FiniteDimensional ℂ (Block n L) := inferInstanceAs (FiniteDimensional ℂ (Vec n))
instance : Norm (Block n L) := ⟨gauge L.val⟩

theorem core (n : ℕ) (L : Threshold n) : NormedSpace.Core ℂ (Block n L) where
  norm_nonneg v := (norm_nonneg _).trans (gauge_first L.property v)
  norm_smul c v := gauge_smul L.val v c
  norm_triangle x y := gauge_add L.property x y
  norm_eq_zero_iff v := gauge_zero_iff L.property v

instance : NormedAddCommGroup (Block n L) := NormedAddCommGroup.ofCore (core n L)
instance : NormedSpace ℂ (Block n L) := NormedSpace.ofCore (core n L)

theorem dim (n : ℕ) (L : Threshold n) : Module.finrank ℂ (Block n L) = n+1 := by
  change Module.finrank ℂ (Fin (n+1) → ℂ) = _
  rw [Module.finrank_pi,Fintype.card_fin]

def J (n : ℕ) (L : Threshold n) : Block n L →L[ℂ] Block n L :=
  LinearMap.toContinuousLinearMap {
    toFun := shift
    map_add' := by
      intro x y
      change shift (x+y : Vec n) = shift x + shift y
      funext i
      simp only [shift,Pi.add_apply]
      split
      · rfl
      · simp
    map_smul' := by
      intro c x
      change shift (c • x : Vec n) = c • shift x
      funext i
      simp only [shift,Pi.smul_apply]
      split
      · rfl
      · simp }

def coord (v : Block n L) : Vec n := v

theorem iterates (v : Block n L) (k : ℕ) (i : Fin (n+1)) :
    coord ((J n L ^ k) v) i =
      if h : i.val+k < n+1 then coord v ⟨i.val+k,h⟩ else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,dite_eq_left (show i.val+0 < n+1 from i.isLt)]
    rfl
  | succ k ih =>
    rw [_root_.pow_succ']
    change shift (coord ((J n L ^ k) v)) i = _
    unfold shift
    by_cases hi : i.val+1 < n+1
    · rw [dite_eq_left hi, ih]
      simp only [show i.val+1+k=i.val+(k+1) by omega]
    · rw [dite_eq_right hi,dite_eq_right (by omega : ¬ i.val+(k+1) < n+1)]

theorem nil (n : ℕ) (L : Threshold n) : J n L ^ (n+1) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change coord ((J n L ^ (n+1)) v) = (0:Vec n)
  funext i
  rw [iterates,dite_eq_right (by omega : ¬ i.val+(n+1)<n+1)]
  rfl

theorem lower (hn : 1 ≤ n) (L : Threshold n) : Cstar (n+1)*L.val ≤ ‖J n L ^ n‖ := by
  let v : Block n L := spike n
  have hv : ‖v‖ ≤ 1 / (Cstar (n+1)*L.val) := gauge_spike L.property hn
  have he : coord ((J n L ^ n) v) 0 = 1 := by
    rw [iterates]
    simp [v,coord,spike,Fin.ext_iff]
  have hh : 1 ≤ ‖(J n L ^ n) v‖ :=
    (show (1:ℝ) = ‖coord ((J n L ^ n) v) 0‖ by rw [he,norm_one]).trans_le
      (gauge_first L.property _)
  have h := hh.trans (((J n L ^ n).le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
  have hp := Cstar_pos (n+1)
  have hl := zero_lt_one.trans_le ((one_le_crit n).trans L.property)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_one] at h
  exact h
end Block
end Kreiss
