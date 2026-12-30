module
public import StrongListColoring.Tensor

/-! The distinguished line in every even arity. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V : Type*} [Field K] [Fintype V]

def dup (d : V → ℕ) : V ⊕ V → ℕ := Sum.elim d d

def E (K : Type*) [Field K] (d : V → ℕ) : MvPolynomial (V ⊕ V) K :=
  ∏ i, D K (.inl i) (.inr i) ^ d i

omit [Fintype V] in
theorem dup_bump (d : V → ℕ) (u : V) :
    dup (bump u d) = raise (.inl u) (.inr u) (dup d) := by
  ext (i | i) <;> simp [dup,raise,bump]

omit [Fintype V] in
theorem dup_const (m : ℕ) : dup (fun _ : V => m) = fun _ => m := by
  ext (i | i) <;> rfl

@[simp] theorem E_zero : E K (0 : V → ℕ) = 1 := by simp [E]

theorem E_bump (d : V → ℕ) (u : V) :
    E K (bump u d) = D K (.inl u) (.inr u) * E K d := by
  unfold E
  rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _
    (fun i : V => D K (Sum.inl i : V ⊕ V) (.inr i) ^ d i) (mem_univ u), ← mul_assoc]
  simp only [bump, ite_true, pow_succ']
  congr 1
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

theorem E_add (d e : V → ℕ) : E K (d+e) = E K d * E K e := by
  simp [E,pow_add,prod_mul_distrib]

theorem E_word (d : V → ℕ) : BracketProduct (dup d) (E K d) := by
  induction d using degree_induction with
  | h0 =>
    rw [E_zero,show dup (0 : V → ℕ) = 0 by ext (i | i) <;> rfl]
    exact .empty
  | step u d h => rw [dup_bump, E_bump]; exact .edge Sum.inl_ne_inr h

theorem E_split (d : V → ℕ) (u : V) :
    E K d = D K (.inl u) (.inr u) ^ d u * E K (Function.update d u 0) := by
  unfold E
  rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _
    (fun i : V => D K (Sum.inl i : V ⊕ V) (.inr i) ^ Function.update d u 0 i) (mem_univ u)]
  rw [Function.update_self, pow_zero, one_mul]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem omega_E (d : V → ℕ) (u : V) :
    Ω (.inl u) (.inr u) (d u+1) (d u+1) (E K (bump u d)) =
      C ((d u+1 : K)*(d u+2)) * E K d := by
  let e := Function.update d u 0
  have he := (E_word (K := K) e).span.bounded
  have hz : Ω (.inl u) (.inr u) 0 0 (E K e) = 0 := by
    have hu : dup e (.inl u) = 0 := by simp [dup,e]
    have hv : dup e (.inr u) = 0 := by simp [dup,e]
    simpa only [hu,hv] using omega_boundary he (Or.inl hu : dup e (.inl u) = 0 ∨ dup e (.inr u) = 0)
  rw [E_bump,E_split d u, ← mul_assoc, ← pow_succ']
  have hh := omega_power (K := K) (Sum.inl_ne_inr (a := u) (b := u)) 0 0 (d u+1) (E K e)
  rw [hz,mul_zero,add_zero,zero_add,Nat.add_sub_cancel] at hh
  rw [hh]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one,
    map_natCast, map_ofNat]
  ring

theorem E_norm (d : V → ℕ) :
    contract (dup d) (E K d) (E K d) =
      ∏ u, (((d u).factorial : K) * ((d u+1).factorial : K)) := by
  induction d using degree_induction with
  | h0 =>
    rw [E_zero,show dup (0 : V → ℕ) = 0 by ext (i | i) <;> rfl, contract_one]
    simp
  | step u d ih =>
    rw [dup_bump]
    have he := contract_M Sum.inl_ne_inr (E_word (K := K) d).span.bounded (E K (bump u d))
      (u := Sum.inl u) (v := Sum.inr u)
    change contract _ (D K _ _ * E K d) _ =
      contract _ _ (Ω _ _ (d u+1) (d u+1) _) at he
    rw [← E_bump, omega_E, contract_scale, ih] at he
    rw [he]
    exact (bump_prod u d (fun i => (i.factorial : K) * ((i+1).factorial : K))
      ((d u+1 : K)*(d u+2)) (by rw [Nat.factorial_succ (d u+1), Nat.factorial_succ (d u)]; push_cast; ring)).symm

variable {p : ℕ} [Fact p.Prime]

def line (p : ℕ) [Fact p.Prime] (V : Type*) [Fintype V] :=
  E (ZMod p) (fun _ : V => p-2)

theorem line_word : BracketProduct (fun _ => p-2) (line p V) := by
  simpa only [dup_const,line] using E_word (K := ZMod p) (fun _ : V => p-2)

theorem line_norm :
    contract (fun _ => p-2) (line p V) (line p V) = (-1 : ZMod p)^Fintype.card V := by
  have hp := (Fact.out : p.Prime).two_le
  have he := wilson_split (p := p) (p-2) 1 (by omega)
  have he' : ((p-2).factorial : ZMod p) = 1 := by simpa using he
  simpa [dup_const, he', show p-2+1 = p-1 by omega, line] using
    E_norm (K := ZMod p) (fun _ : V => p-2)

end StrongListColoring
