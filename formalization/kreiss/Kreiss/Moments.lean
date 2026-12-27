import Kreiss.Diagonal

noncomputable section
namespace Kreiss
open Real Nat Finset

def raw (n m : ℕ) (u : ℕ → ℝ) (r : ℝ) :=
  ∑ i ∈ range n, (m.multichoose i:ℝ) * r^i * u i

def moment (n m : ℕ) (u : ℕ → ℝ) (r : ℝ) :=
  ∑ i ∈ range n, weight m i r * u i

theorem moment_eq (n m : ℕ) (u : ℕ → ℝ) (r : ℝ) :
    moment n m u r = (1-r)^m * raw n m u r := by
  rw [moment, raw, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold weight
  ring

theorem choose_deriv (m i : ℕ) :
    (m.multichoose (i+1):ℝ)*(i+1) = m*((m+1).multichoose i:ℝ) := by
  norm_cast
  rw [multichoose_eq,multichoose_eq,show m+(i+1)-1=m+i by omega,
    show m+1+i-1=m+i by omega,choose_succ_right_eq,Nat.add_sub_cancel,mul_comm]

theorem raw_step {n : ℕ} (u : ℕ → ℝ) (hu : u n = 0) (m : ℕ) (r : ℝ) :
    raw n m u r + r * raw n (m+1) (fun i => u (i+1)) r = raw n (m+1) u r := by
  cases n with
  | zero => simp [raw]
  | succ n =>
    unfold raw
    rw [sum_range_succ' (fun i => (m.multichoose i:ℝ)*r^i*u i),
      sum_range_succ (fun i => ((m+1).multichoose i:ℝ)*r^i*u (i+1)),
      sum_range_succ' (fun i => ((m+1).multichoose i:ℝ)*r^i*u i)]
    simp only [hu,mul_zero,add_zero,multichoose_zero_right,Nat.cast_one,pow_zero,one_mul]
    rw [add_right_comm, mul_sum, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [multichoose_succ_succ,Nat.cast_add,pow_succ]
    ring

theorem raw_deriv {n : ℕ} (u : ℕ → ℝ) (hu : u n = 0) (m : ℕ) (r : ℝ) :
    HasDerivAt (raw n m u) ((m:ℝ) * raw n (m+1) (fun i => u (i+1)) r) r := by
  unfold raw
  refine (HasDerivAt.fun_sum (u := range n)
    (fun i _ => (((hasDerivAt_id' r).fun_pow i).const_mul (m.multichoose i:ℝ)).mul_const (u i))).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', sum_range_succ (fun i => ((m+1).multichoose i:ℝ)*r^i*u (i+1))]
    simp only [Nat.cast_zero,zero_mul,mul_zero,hu,add_zero,Nat.succ_sub_one,mul_one,Nat.cast_succ]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    linear_combination r^i * u (i+1) * choose_deriv m i

def H (n m : ℕ) (u : ℕ → ℝ) (b r : ℝ) := (r-b)^m * raw n m u r
def G (m : ℕ) (b r : ℝ) := ((r-b)/(1-r))^m

theorem H_deriv {n : ℕ} (u : ℕ → ℝ) (hu : u n = 0) (m : ℕ) (b r : ℝ) :
    HasDerivAt (H n m u b) ((m:ℝ)*(r-b)^(m-1) *
      (raw n (m+1) u r - b*raw n (m+1) (fun i => u (i+1)) r)) r := by
  refine ((((hasDerivAt_id' r).sub_const b).fun_pow m).fun_mul
    (raw_deriv u hu m r)).congr_deriv ?_
  have he := raw_step u hu m r
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one, pow_succ (r-b) m]
    linear_combination ((m+1:ℕ):ℝ)*(r-b)^m * he

theorem G_deriv (m : ℕ) (b r : ℝ) (hr : r < 1) :
    HasDerivAt (G m b) ((m:ℝ)*(r-b)^(m-1)*(1-b)/(1-r)^(m+1)) r := by
  have hh : 0 < 1-r := by linarith
  refine ((((hasDerivAt_id' r).sub_const b).fun_div ((hasDerivAt_id' r).const_sub 1)
    hh.ne').fun_pow m).congr_deriv ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one,div_pow,pow_succ (1-r) (m+1),pow_succ (1-r) m]
    field_simp
    ring
end Kreiss
