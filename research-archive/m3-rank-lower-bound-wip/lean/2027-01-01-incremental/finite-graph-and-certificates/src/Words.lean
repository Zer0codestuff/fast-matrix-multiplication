import Packed
namespace M3Graph

/-- The kth input bit at each of the 2^n binary assignments. -/
def inputWord : Nat → Nat → Nat
  | 0, _ => 0
  | n+1,k =>
    if k = n then BExp.full (2^n) <<< (2^n)
    else if k < n then
      let v := inputWord n k
      v ||| (v <<< (2^n))
    else 0

theorem inputWord_bit (n k i : Nat) :
    (inputWord n k).testBit i = (decide (i < 2^n) && i.testBit k) := by
  induction n generalizing k i with
  | zero =>
    by_cases hi : i < 1
    · have : i = 0 := by omega
      subst i
      simp [inputWord]
    · simp [inputWord,hi]
  | succ n ih =>
    rw [inputWord, Nat.pow_succ]
    by_cases hk : k = n
    · subst k
      simp only [if_pos rfl, Nat.testBit_shiftLeft, BExp.full,
        Nat.testBit_two_pow_sub_one]
      by_cases hlow : i < 2^n
      · have hz := Nat.testBit_lt_two_pow hlow
        simp [hz, show ¬ i ≥ 2^n by omega]
      · by_cases hhigh : i < 2^n * 2
        · have hp : 2^n ≤ i := by omega
          have hd : i < 2^(n+1) := by simpa [Nat.pow_succ] using hhigh
          have hz := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hp hd
          simp [hp, hhigh,hz, show i-2^n < 2^n by omega]
        · simp [hhigh, show ¬ i-2^n < 2^n by omega]
    · simp only [hk, if_false]
      by_cases hkn : k < n
      · rw [if_pos hkn, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
        by_cases hlow : i < 2^n
        · simp [hlow, show ¬ i ≥ 2^n by omega, show i < 2^n*2 by omega]
        · by_cases hhigh : i < 2^n*2
          · have hp : i ≥ 2^n := by omega
            have hrest : i-2^n < 2^n := by omega
            have hbit : i.testBit k = (i-2^n).testBit k := by
              conv_lhs => rw [show i = 2^n + (i-2^n) by omega]
              exact Nat.testBit_two_pow_add_gt hkn _
            simp [hlow,hhigh,hp,hrest,hbit]
          · simp [hlow,hhigh,show ¬ i-2^n < 2^n by omega]
      · rw [if_neg hkn]
        by_cases hi : i < 2^n*2
        · have hd : i < 2^k :=
            lt_of_lt_of_le hi (by
              rw [← Nat.pow_succ]
              exact Nat.pow_le_pow_of_le (by decide) (by omega))
          simp [hi,Nat.testBit_lt_two_pow hd]
        · simp [hi]

theorem inputWord_in (n k i : Nat) (h : i < 2^n) :
    (inputWord n k).testBit i = i.testBit k := by
  simp [inputWord_bit,h]

end M3Graph
