import Kreiss.Merge

noncomputable section
namespace Kreiss
open Real Nat Finset Set

/-- Complete homogeneous symmetric polynomials, recursively separating the first variable. -/
def homogeneous : List ℝ → ℕ → ℝ
  | _, 0 => 1
  | [], _+1 => 0
  | b::bs, j+1 => homogeneous bs (j+1) + b*homogeneous (b::bs) j

def reversedH (n : ℕ) (bs : List ℝ) (i : ℕ) :=
  if i ≤ n then homogeneous bs (n-i) else 0

def factor (bs : List ℝ) := (bs.map (fun b => 1-b)).prod

theorem reversed_step (n : ℕ) (b : ℝ) (bs : List ℝ) (i : ℕ) :
    reversedH n (b::bs) i - b*reversedH n (b::bs) (i+1) = reversedH n bs i := by
  rcases lt_trichotomy i n with h|h|h
  · rw [reversedH,ite_eq_left h.le,reversedH,ite_eq_left (show i+1 ≤ n from h),reversedH,ite_eq_left h.le,
      show n-i=n-(i+1)+1 by omega,homogeneous]
    ring
  · subst i
    simp [reversedH,homogeneous]
  · simp [reversedH,not_le.mpr h,show ¬i+1 ≤ n by omega]

theorem reduce_homogeneous (n m : ℕ) (bs : List ℝ) (hbs : ∀ b ∈ bs, b ∈ Ico (0:ℝ) 1)
    {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    ∃ t ∈ Ico (0:ℝ) 1, moment (n+1) m (reversedH n bs) r * factor bs =
      weight (m+bs.length) n t := by
  induction bs generalizing m r with
  | nil =>
    refine ⟨r,hr,?_⟩
    have he (i : ℕ) : reversedH n [] i = if i = n then 1 else 0 := by
      rcases lt_trichotomy i n with h|h|h
      · rw [reversedH,ite_eq_left h.le, ite_eq_right h.ne,show n-i=n-(i+1)+1 by omega,homogeneous]
      · simp [h,reversedH,homogeneous]
      · simp [reversedH,not_le.mpr h,h.ne']
    simp [moment,he,factor]
  | cons b bs ih =>
    obtain ⟨t,ht,he⟩ := merge (n := n) (reversedH n (b::bs)) (by simp [reversedH]) m hr
      (hbs b (by simp))
    simp only [reversed_step] at he
    obtain ⟨s,hs,hh⟩ := ih (m+1) (fun a ha => hbs a (by simp [ha])) ht
    refine ⟨s,hs,?_⟩
    rw [List.length_cons,show m+(bs.length+1)=m+1+bs.length by omega,← hh,← he,
      show factor (b::bs)=(1-b)*factor bs by simp [factor]]
    ring

theorem lemma_11 {n : ℕ} (hn : 2 ≤ n) (bs : List ℝ) (hm : 1 ≤ bs.length)
    (hbs : ∀ b ∈ bs, b ∈ Ico (0:ℝ) 1) :
    Cstar n * homogeneous bs (n-1) * factor bs ≤ (4/exp 1)^(bs.length-1) := by
  obtain ⟨r,hr,he⟩ := reduce_homogeneous (n-1) 0 bs hbs (r := 0) ⟨le_rfl,zero_lt_one⟩
  rw [moment_zero, reversedH, ite_eq_left (Nat.zero_le _), Nat.sub_zero,zero_add] at he
  rw [mul_assoc,he]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
    diagonal_bound hm (show 1 ≤ n-1 by omega) hr.1 hr.2
end Kreiss
