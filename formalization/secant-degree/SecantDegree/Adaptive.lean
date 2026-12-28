import SecantDegree.Polynomial

noncomputable section
namespace SecantDegree
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {D t r p k : ℕ}

theorem cost_bound (d : ι → ℕ) (hι : Fintype.card ι = t+3)
    (hcut : ∀ I : Finset ι, I ≠ ∅ → cut d I ≤ D) {a : ℕ} (ha : a ≤ D) :
    B d a ≤ 2^(t+4) * D * a^(t+2) := by
  by_cases h0 : a = 0
  · simp [h0]
  have pos := Nat.pos_of_ne_zero h0
  have bound (I : Finset ι) (hi : I ≠ ∅) : a^I.card * cut d I ≤ D * a^(t+2) := by
    by_cases h : I = univ
    · subst I
      have hc : cut d univ ≤ 1 := by simp [cut]
      rw [card_univ,hι,pow_succ]
      nlinarith [Nat.mul_le_mul_left (a^(t+2)) ha,
        Nat.mul_le_mul_left (a^(t+2)*a) hc]
    have lt := card_lt_card (ssubset_univ_iff.mpr h)
    rw [card_univ,hι] at lt
    rw [mul_comm]
    exact Nat.mul_le_mul (hcut _ hi) (Nat.pow_le_pow_right pos (by omega))
  have b : cost d a ≤ 2^(t+3) * (D * a^(t+2)) := by
    unfold cost
    refine le_trans (sum_le_sum (fun I hi => bound I (mem_erase.mp hi).1)) ?_
    rw [sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    exact (card_le_univ _).trans (by rw [Fintype.card_finset,hι])
  have ba : a ≤ D * a^(t+2) :=
    ha.trans (Nat.le_mul_of_pos_right D (pow_pos pos _))
  have ba' := ba.trans (Nat.le_mul_of_pos_left (D*a^(t+2)) (show 0 < 2^(t+3) by positivity))
  unfold B
  rw [show t+4 = (t+3)+1 from rfl, pow_succ 2]
  nlinarith

private theorem lost (r n : ℕ) :
    (r+1)^(n+1) ≤ r^(n+1) + (n+1) * (r+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.mul_le_mul_right (r+1) ih
    rw [← pow_succ,add_mul,mul_assoc,← pow_succ] at e
    have le := Nat.pow_le_pow_left (Nat.le_succ r) (n+1)
    rw [pow_succ r (n+1)]
    nlinarith

theorem residual {M m : ℕ} (hp : 0 < p) (hm : m ≤ p)
    (h : M*p^(t+1) ≤ (r+1)^(t+2)) (step : (t+2)*p ≤ m*(r+1)) :
    M*(p-m)^(t+1) ≤ r^(t+2) := by
  have h1 : M*(p-m)^(t+1)*p ≤ (r+1)^(t+2)*(p-m) := by
    calc
      _ = M*(p-m)^t*p*(p-m) := by ring
      _ ≤ M*p^t*p*(p-m) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) t)))
      _ = M*p^(t+1)*(p-m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have h2 : (r+1)^(t+2)*p ≤ r^(t+2)*p + (t+2)*(r+1)^(t+1)*p := by
    have hlost := Nat.mul_le_mul_right p (lost r (t+1))
    rw [add_mul] at hlost
    exact hlost
  have h3 : (t+2)*(r+1)^(t+1)*p ≤ (r+1)^(t+2)*m := by
    calc
      _ = (t+2)*p*(r+1)^(t+1) := by ring
      _ ≤ m*(r+1)*(r+1)^(t+1) := Nat.mul_le_mul_right _ step
      _ = _ := by ring
  have h4 := congrArg ((r+1)^(t+2) * ·) (Nat.sub_add_cancel hm)
  rw [mul_add] at h4
  apply Nat.le_of_mul_le_mul_right _ hp
  omega

theorem admissible {M a : ℕ} (h : (t+2)^(t+2)*M*p^(t+1) ≤ r^(t+2))
    (hstep : a*r < (t+2)*p) : M*a^(t+2) < p := by
  have lt := Nat.pow_lt_pow_left hstep (by omega : t+2 ≠ 0)
  rw [mul_pow,mul_pow,pow_succ p (t+1)] at lt
  have h' := (Nat.mul_le_mul_left (a^(t+2)) h).trans_lt lt
  apply Nat.lt_of_mul_lt_mul_left (a := (t+2)^(t+2)*p^(t+1))
  convert h' using 1 <;> ring

/-- An integer budget recurrence. The chosen size is ceil((t+2)p/r).
No rounding or analytic estimates on fractional powers are needed. -/
theorem adaptive (d : ι → ℕ) (hι : Fintype.card ι = t+3) (hd : 0 < D)
    (hcut : ∀ I : Finset ι, I ≠ ∅ → cut d I ≤ D)
    (hk : k ≤ D^(t+3))
    (budget : (t+2)^(t+2)*(2^(t+4)*D)*k^(t+1) ≤ r^(t+2)) :
    ∃ n ≤ r, Plan d k n := by
  induction r generalizing k with
  | zero =>
    by_cases e : k = 0
    · subst k; exact ⟨0,le_rfl,.done⟩
    rw [zero_pow (by omega : t+2 ≠ 0)] at budget
    exact (not_lt.mpr budget (by positivity)).elim
  | succ r ih =>
    by_cases e : k = 0
    · subst k; exact ⟨0,Nat.zero_le _,.done⟩
    have pos := Nat.pos_of_ne_zero e
    let a := ((t+2)*k-1)/(r+1)
    have hpos : 0 < (t+2)*k := by positivity
    have low : a*(r+1) < (t+2)*k :=
      lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
    have high : (t+2)*k ≤ (a+1)*(r+1) := by
      have h := Nat.mod_lt ((t+2)*k-1) (by omega : 0 < r+1)
      have h' := Nat.mod_add_div ((t+2)*k-1) (r+1)
      change _ + (r+1)*a = _ at h'
      rw [show (a+1)*(r+1) = (r+1)*a + (r+1) by ring]
      omega
    have lt := admissible budget low
    have small : a ≤ D := by
      by_contra! h
      have le : D^(t+3) ≤ 2^(t+4)*D*a^(t+2) := by
        rw [pow_succ D (t+2),mul_comm]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity))
          (Nat.pow_le_pow_left h.le _)
      exact (lt.trans_le hk).not_ge le
    have ok := (cost_bound d hι hcut small).trans_lt lt
    have hm : a+1 ≤ k := by unfold B at ok;omega
    obtain ⟨n,hn,plan⟩ := ih ((Nat.sub_le _ _).trans hk) (residual pos hm budget high)
    exact ⟨n+1,Nat.succ_le_succ hn,.step ok plan⟩

theorem general_order (d : ι → ℕ) (hι : Fintype.card ι = t+3) (hd : 0 < D)
    (hcut : ∀ I : Finset ι, I ≠ ∅ → cut d I ≤ D)
    (hk : k ≤ D^(t+3))
    (budget : (t+2)^(t+2)*(2^(t+4)*D)*k^(t+1) ≤ r^(t+2)) :
    NoEquation d r k := by
  obtain ⟨_,hn,plan⟩ := adaptive d hι hd hcut hk budget
  exact exclude plan hn

end SecantDegree
