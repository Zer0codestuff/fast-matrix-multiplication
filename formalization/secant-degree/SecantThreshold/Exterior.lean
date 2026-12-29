import SecantThreshold.Generic
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace SecantThreshold.Koszul
open Matrix Finset
open scoped ComplexOrder
variable {n k : ℕ}

abbrev Blade (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

theorem blade_card (n k : ℕ) : Fintype.card (Blade n k) = n.choose k := by
  rw [Fintype.card_subtype]
  have e : (univ.filter (fun s : Finset (Fin n) => s.card = k)) = powersetCard k univ := by
    ext; simp
  rw [e,card_powersetCard,card_univ,Fintype.card_fin]

def sgn (i : Fin n) (s : Finset (Fin n)) : ℂ := (-1 : ℂ) ^ (s.filter (· < i)).card

private theorem sgn_sq (i : Fin n) (s : Finset (Fin n)) : sgn i s * sgn i s = 1 := by
  unfold sgn
  rw [← mul_pow]
  simp

private theorem sgn_add {i j : Fin n} {s : Finset (Fin n)} (h : j ∉ s) :
    sgn i (insert j s) = if j < i then -sgn i s else sgn i s := by
  unfold sgn
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [h]),pow_succ]; simp
  · rfl

private theorem sgn_del (i : Fin n) {j : Fin n} {s : Finset (Fin n)} (h : j ∈ s) :
    sgn i (s.erase j) = if j < i then -sgn i s else sgn i s := by
  have he := sgn_add (i := i) (notMem_erase j s)
  rw [insert_erase h] at he
  split <;> simp_all

def create (k : ℕ) (i : Fin n) : Matrix (Blade n (k+1)) (Blade n k) ℂ :=
  Matrix.of fun t s => if i ∉ s.val ∧ t.val = insert i s.val then sgn i s.val else 0

def contract (k : ℕ) (i : Fin n) := (create k i)ᴴ

private theorem contract_entry (i : Fin n) (s : Blade n (k+1)) (t : Blade n k) :
    contract k i t s = if i ∈ s.val ∧ t.val = s.val.erase i then sgn i s.val else 0 := by
  have iff : (i ∉ t.val ∧ s.val = insert i t.val) ↔
      (i ∈ s.val ∧ t.val = s.val.erase i) := by
    constructor
    · rintro ⟨h,e⟩
      simp [e,h]
    · rintro ⟨h,e⟩
      simp [e,insert_erase h]
  rw [contract,conjTranspose_apply,create,of_apply,if_congr iff rfl rfl]
  split
  · next h =>
      rw [h.2,sgn_del _ h.1]
      simp [sgn]
  · simp

private def raise (i : Fin n) (s : Blade n k) (h : i ∉ s.val) : Blade n (k+1) :=
  ⟨insert i s.val,by rw [card_insert_of_notMem h,s.property]⟩

private def lower (i : Fin n) (s : Blade n (k+1)) (h : i ∈ s.val) : Blade n k :=
  ⟨s.val.erase i, by rw [card_erase_of_mem h,s.property];simp⟩

private theorem mul_create {T : Type} (M : Matrix T (Blade n (k+1)) ℂ) (i : Fin n) (t : T)
    (s : Blade n k) :
    (M * create k i) t s = if h : i ∉ s.val then M t (raise i s h) * sgn i s.val else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ s.val
  · simp [create,h]
  · rw [dite_eq_left h,Fintype.sum_eq_single (raise i s h)]
    · simp [create,h,raise]
    · intro u hu
      have ne : u.val ≠ insert i s.val := fun e => hu (Subtype.ext e)
      simp [create,ne]

private theorem mul_contract {T : Type} (M : Matrix T (Blade n k) ℂ) (i : Fin n) (t : T)
    (s : Blade n (k+1)) :
    (M * contract k i) t s = if h : i ∈ s.val then M t (lower i s h) * sgn i s.val else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ s.val
  · rw [dite_eq_left h,Fintype.sum_eq_single (lower i s h)]
    · simp [contract_entry,h,lower]
    · intro u hu
      have ne : u.val ≠ s.val.erase i := fun e => hu (Subtype.ext e)
      simp [contract_entry,ne]
  · simp [contract_entry,h]

theorem number_entry (i : Fin n) (s t : Blade n (k+1)) :
    (create k i * contract k i) t s = if i ∈ s.val ∧ t = s then 1 else 0 := by
  rw [mul_contract]
  by_cases h : i ∈ s.val
  · rw [dite_eq_left h]
    simp [create,lower,insert_erase h,sgn_del _ h,ite_mul,sgn_sq,h,Subtype.val_inj]
  · simp [h]

theorem car (i j : Fin n) :
    contract (k+1) i * create (k+1) j + create k j * contract k i =
      if i = j then 1 else 0 := by
  ext t s
  rw [Matrix.add_apply]
  by_cases he : i = j
  · subst j
    rw [number_entry,mul_create,ite_eq_left rfl,Matrix.one_apply]
    by_cases h : i ∈ s.val
    · simp [h]
    · rw [dite_eq_left h,contract_entry]
      simp [raise,h,sgn_add,ite_mul,sgn_sq,Subtype.val_inj]
  rw [ite_eq_right he, Matrix.zero_apply,mul_create,mul_contract]
  by_cases hi : i ∈ s.val <;> by_cases hj : j ∈ s.val
  · simp [hi,hj,create,lower,(Ne.symm he)]
  · rw [dite_eq_left hj,dite_eq_left hi,contract_entry,create,of_apply]
    have heq : (insert j s.val).erase i = insert j (s.val.erase i) :=
      erase_insert_of_ne (Ne.symm he)
    simp only [raise, lower,mem_insert,he,heq,hi,hj,mem_erase,
      sgn_add hj,sgn_del _ hi]
    rcases lt_or_gt_of_ne he with h|h <;>
      simp [h,h.not_gt,ite_mul] <;> split <;> ring
  · simp [hi,hj]
  · rw [dite_eq_left hj, dite_eq_right hi,contract_entry]
    simp [raise,hi,he]

theorem anti_create (i j : Fin n) :
    create (k+1) i * create k j + create (k+1) j * create k i = 0 := by
  ext t s
  rw [Matrix.add_apply,mul_create,mul_create,Matrix.zero_apply]
  by_cases he : i = j
  · subst j
    by_cases h : i ∈ s.val <;> simp [h,create,raise]
  by_cases hi : i ∈ s.val <;> by_cases hj : j ∈ s.val
  · simp [hi,hj]
  · simp [hi,hj,create,raise]
  · simp [hi,hj,create,raise]
  rw [dite_eq_left hj,dite_eq_left hi]
  simp only [create,of_apply,raise,mem_insert,he,(Ne.symm he),hi,hj,sgn_add hi,sgn_add hj,
    insert_comm j i]
  rcases lt_or_gt_of_ne he with h|h <;> simp [h,h.not_gt,ite_mul] <;> split <;> ring

theorem degree_sum (n k : ℕ) :
    ∑ i : Fin n, create k i * contract k i = ((k+1 : ℕ) : ℂ) • (1 : Matrix (Blade n (k+1)) _ ℂ) := by
  ext t s
  rw [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply]
  simp only [number_entry]
  by_cases h : t = s
  · simp [h,s.property]
  · simp [h]

end SecantThreshold.Koszul
