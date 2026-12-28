import SecantDegree.Regroup

noncomputable section
namespace SecantDegree
open Finset
open scoped Classical ComplexConjugate

variable {ι T : Type} [Fintype ι] {d : ι → ℕ}

def cost (d : ι → ℕ) (a : ℕ) :=
  ∑ I ∈ (univ : Finset (Finset ι)).erase ∅, a ^ I.card * cut d I

def B (d : ι → ℕ) (a : ℕ) := a + cost d a

theorem B_mono (d : ι → ℕ) : Monotone (B d) := by
  intro a b h
  exact Nat.add_le_add h (sum_le_sum fun I _ =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h I.card))

@[simp] theorem B_zero (d : ι → ℕ) : B d 0 = 0 := by
  unfold B cost
  rw [zero_add]
  exact sum_eq_zero fun I h => by rw [zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp (mem_erase.mp h).1)),zero_mul]

variable [Fintype T] {S R A : Finset T} {f : Form d T}

private theorem coset_energy (hf : Sym S f) {j : T} (hj : j ∉ S) :
    energy (project (insert j S) f) * (S.card + 1 : ℝ) ^ Fintype.card ι =
      ∑ I : Finset ι, ∑ s : I → S, pair f (fun x => f (move (picks I s j) x)) := by
  rw [← project_energy]
  have e : pair f (fun x => project (insert j S) f x * (S.card + 1 : ℂ)^Fintype.card ι) =
      pair f (project (insert j S) f) * (S.card + 1 : ℝ)^Fintype.card ι := by
    let a : ℝ := (S.card + 1 : ℝ)^Fintype.card ι
    have ha : (S.card + 1 : ℂ)^Fintype.card ι = a := by simp [a]
    simp only [pair,dot,ha,mul_right_comm _ (a : ℂ) _,← sum_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  rw [← e]
  simp_rw [coset hj hf, pair_sum]

/-- Equation (3), with both positive denominators cleared. -/
theorem tail_average (hf : Sym S f) (hr : Diag R f) (h : Disjoint S R) :
    (R.card - (cost d S.card : ℝ)) * energy f ≤
      (∑ j : R, energy (project (insert j.val S) f)) * (S.card + 1 : ℝ)^Fintype.card ι := by
  rw [sum_mul]
  have e (j : R) := coset_energy hf (disjoint_right.mp h j.property)
  simp_rw [e]
  rw [sum_comm, ← sum_erase_add _ _ (mem_univ (∅ : Finset ι))]
  have e0 (j : R) (s : (↥(∅ : Finset ι)) → S) :
      pair f (fun x => f (move (picks ∅ s j.val) x)) = energy f := by
    have eq : picks ∅ s j.val = 1 := by funext i; simp [picks]
    rw [eq]; rfl
  simp_rw [e0]
  have he : (∑ _j : R, ∑ _s : (↥(∅ : Finset ι)) → S, energy f) = R.card * energy f := by
    simp
  rw [he,sub_mul,sub_eq_neg_add]
  apply add_le_add_left
  unfold cost
  rw [Nat.cast_sum, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun I _ => ?_
  rw [sum_comm]
  have lb := sum_le_sum (s := univ) (fun s : I → S => fun _ => regroup_bound I s h hr)
  apply le_trans _ lb
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem grow (ha : Diag A f) (hs : S ⊆ A) (hn : project S f ≠ 0)
    (hp : B d S.card < A.card) :
    ∃ j ∈ A, j ∉ S ∧ project (insert j S) f ≠ 0 := by
  let R := A \ S
  have dis : Disjoint S R := disjoint_left.mpr fun _ hs hr => (mem_sdiff.mp hr).2 hs
  have dr := (ha.mono (show R ⊆ A from sdiff_subset)).project dis
  have av := tail_average (project_sym S f) dr dis
  have lt : cost d S.card < R.card := by
    unfold R; rw [card_sdiff_of_subset hs]
    unfold B at hp
    omega
  have pos := mul_pos (sub_pos.mpr (show (cost d S.card : ℝ) < R.card by exact_mod_cast lt))
    (energy_pos hn)
  by_contra! h
  have vanish (j : R) : project (insert j.val S) (project S f) = 0 := by
    rw [project_absorb (subset_insert _ _)]
    exact h _ (mem_sdiff.mp j.property).1 (mem_sdiff.mp j.property).2
  simp [vanish] at av
  exact pos.not_ge av

/-- All other slots are unrestricted ancillary coordinates. -/
theorem cluster (ha : Diag A f) (hn : f ≠ 0) (a : ℕ) (hp : B d a < A.card) :
    ∃ S ⊆ A, S.card = a + 1 ∧ project S f ≠ 0 := by
  induction a with
  | zero =>
    obtain ⟨j,hj,_,hnj⟩ := grow ha (empty_subset _) (by rwa [project_empty]) hp
    exact ⟨_,insert_subset hj (empty_subset _), by simp, hnj⟩
  | succ a ih =>
    obtain ⟨S,hs,eq,ne⟩ := ih (lt_of_le_of_lt (B_mono d (Nat.le_succ a)) hp)
    obtain ⟨j,hj,hjs,hnj⟩ := grow ha hs ne (by rwa [eq])
    exact ⟨_,insert_subset hj hs, by rw [card_insert_of_notMem hjs,eq],hnj⟩

end SecantDegree
