import SecantDegree.Coset
import SecantDegree.Grouped

noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped Classical

variable {ι T : Type} {S R : Finset T} {d : ι → ℕ}

def tails (I : Finset ι) (j k : T) (i : ι) : Perm T :=
  if i ∈ I then swap j k else 1

private theorem braid {a b c : T} (hab : a ≠ b) (hbc : b ≠ c) (x : T) :
    swap a c (swap b c x) = swap a b (swap a c x) := by
  rw [← (swap a c).injective.swap_apply, swap_apply_right, swap_apply_of_ne_of_ne hab.symm hbc,
    swap_comm b a]

private theorem conjugate {a b c : T} (hab : a ≠ b) (hac : a ≠ c) (k x : T) :
    swap a k (swap b c x) = swap b c (swap a (swap b c k) x) := by
  rw [← (swap b c).injective.swap_apply, swap_apply_self, swap_apply_of_ne_of_ne hab hac]

/-- At each site in I the distinguished register uses its own chosen slot.
The remaining coordinates are untouched. -/
def regroup (I : Finset ι) (s : I → S) (h : Disjoint S R) : StarAction (Word d T) R where
  u j := shuffle (picks I s j.val)
  t j k := shuffle (tails I j.val k.val)
  inv j x := by
    funext i a
    by_cases hi : i ∈ I <;> simp [shuffle,move,picks,hi]
  shift j k hjk x := by
    funext i a
    by_cases hi : i ∈ I
    · simp only [shuffle,Equiv.coe_fn_mk,move,picks,tails,hi,dite_eq_left,ite_true]
      rw [braid (a := (s ⟨i,hi⟩).val) (b := j.val) (c := k.val)
        (fun e => disjoint_left.mp h (s ⟨i,hi⟩).property (e.symm ▸ j.property))
        (fun e => hjk (Subtype.ext e))]
    · simp [shuffle,move,picks,tails,hi]
  cov j k l x := by
    funext i a
    by_cases hi : i ∈ I
    · simp only [shuffle,Equiv.coe_fn_mk,move,picks,tails,hi,dite_eq_left,ite_true]
      rw [← Subtype.val_injective.swap_apply j k l, conjugate (a := (s ⟨i,hi⟩).val) (b := j.val) (c := k.val)
        (fun e => disjoint_left.mp h (s ⟨i,hi⟩).property (e.symm ▸ j.property))
        (fun e => disjoint_left.mp h (s ⟨i,hi⟩).property (e.symm ▸ k.property))]
    · simp [shuffle,move,picks,tails,hi]

def label (I : Finset ι) (x : Word d T) (j : R) (i : I) := x i.val j.val

private theorem same_swap {α : Type} (x : T → α) {j k : T} (e : x j = x k) (t : T) :
    x (swap j k t) = x t := by
  by_cases a : t = j
  · rw [a,swap_apply_left,e]
  by_cases b : t = k
  · rw [b,swap_apply_right,e]
  rw [swap_apply_of_ne_of_ne a b]

variable [Fintype ι]

def cut (d : ι → ℕ) (I : Finset ι) := min (∏ i ∈ I, d i) (∏ i ∈ Iᶜ, d i)

theorem cut_full (d : ι → ℕ) (hd : ∀ i, 0 < d i) : cut d univ = 1 := by
  simp only [cut,compl_univ,prod_empty]
  exact min_eq_right (prod_pos fun i _ => hd i)

omit [Fintype ι] in
theorem label_card (d : ι → ℕ) (I : Finset ι) :
    Fintype.card ((i : I) → Fin (d i.val)) = ∏ i ∈ I, d i := by
  rw [Fintype.card_pi, ← prod_attach I d]
  simp

variable [Fintype T]

theorem regroup_bound (I : Finset ι) (s : I → S) (h : Disjoint S R)
    {f : Form d T} (hf : Diag R f) :
    -(cut d I : ℝ) * energy f ≤
      ∑ j : R, pair f (fun x => f (move (picks I s j.val) x)) := by
  unfold cut
  rw [← label_card d I, ← label_card d Iᶜ, ← pair_sum]
  apply (regroup I s h).groupedJM (label I) (label Iᶜ)
  · intro x j k he
    funext i a
    by_cases hi : i ∈ I
    · simpa [regroup,shuffle,move,tails,hi] using
        same_swap (x i) (congrFun he ⟨i,hi⟩) a
    · simp [regroup,shuffle,move,tails,hi]
  · intro j x
    funext k i
    simp [label,regroup,shuffle,move,picks,mem_compl.mp i.property]
  · intro j k x
    funext l i
    simp [label,regroup,shuffle,move,tails,mem_compl.mp i.property]
  · intro j k x he
    have e : (regroup I s h).t j k x = move (fun _ => swap j.val k.val) x := by
      funext i a
      by_cases hi : i ∈ I
      · simp [regroup,shuffle,move,tails,hi]
      · simpa [regroup,shuffle,move,tails,hi] using
          (same_swap (x i) (congrFun he ⟨i,mem_compl.mpr hi⟩) a).symm
    rw [e]
    exact hf _ (fun t ht => swap_apply_of_ne_of_ne (fun e => ht (e.symm ▸ j.property))
      (fun e => ht (e.symm ▸ k.property))) x

end SecantDegree
