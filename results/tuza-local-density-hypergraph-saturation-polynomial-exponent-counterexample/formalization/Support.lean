import Saturation

namespace Tuza

open Finset

/-- Ordered bank of ordinary subsets from classes 1,...,k (in zero-based
notation for the original k+1 classes). Sizes are 2,...,k+1. -/
abbrev BankIndex (k : ℕ) := Σ i : Fin k, Fin (i.val+2)
abbrev Bank (k : ℕ) {n : ℕ} (C : Finset (Fin n)) := BankIndex k → ↥C
abbrev Pick (k : ℕ) := (i : Fin k) → Fin (i.val+2)

def bankSize (k : ℕ) : ℕ := Fintype.card (BankIndex k)

/-- Twice the bank size is r(r+1)-2, with r=k+1. -/
theorem bankSize_twice (k : ℕ) : 2 * bankSize k = (k+1)*(k+2)-2 := by
  have h : bankSize k = ∑ i ∈ Finset.range k, (i+2) := by
    rw [bankSize,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun i => i+2) k
  rw [h,Finset.sum_add_distrib,Finset.sum_range_id]
  simp
  have he := Nat.even_mul_pred_self k
  have hd : 2 * (k*(k-1)/2) = k*(k-1) := by
    rw [Nat.mul_comm]
    apply Nat.div_mul_cancel
    exact even_iff_two_dvd.mp he
  rw [Nat.mul_add, hd]
  cases k with
  | zero => simp
  | succ a =>
    symm
    have hb : 2 ≤ (a.succ+1)*(a.succ+2) := by nlinarith
    apply (Nat.sub_eq_iff_eq_add hb).2
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

/-- A bank transversal contains one vertex from each of its k classes. -/
noncomputable def bankEdge {k n : ℕ} {C : Finset (Fin n)} (b : Bank k C) (t : Pick k) : Finset (Fin n) :=
  Finset.univ.image (fun i : Fin k => (b ⟨i,t i⟩).val)

/-- Only injective banks count; their support consists of all outside vertices
incident with every transversal of the bank. -/
noncomputable def bankSupport {k n : ℕ} (H : Finset (Finset (Fin n))) {C : Finset (Fin n)} (b : Bank k C) : Finset (Fin n) := by
  classical
  exact if Function.Injective b then Finset.univ.filter (fun v =>
    (∀ a : BankIndex k, v ≠ (b a).val) ∧
    ∀ t : Pick k, insert v (bankEdge b t) ∈ H) else ∅

/-- All potential role-a_1 images using banks within C. -/
noncomputable def eligible {k n : ℕ} (H : Finset (Finset (Fin n))) (C : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (Finset.univ : Finset (Bank k C)).biUnion (bankSupport H)

/-- Fill the first k actual forbidden-pattern parts using the bank, and the
last part (size k+2) using k+2 selected support vertices. -/
noncomputable def fillMap {k n : ℕ} {C : Finset (Fin n)} (b : Bank k C) (g : Fin (k+2) → Fin n) : Vertex k → Fin n :=
  fun v => (Fin.lastCases (motive := fun i : Fin (k+1) => Fin (i.val+2) → Fin n)
    g (fun i j => (b ⟨i,j⟩).val) v.1) v.2

@[simp] theorem fillMap_cast {k n : ℕ} {C : Finset (Fin n)} (b : Bank k C) (g : Fin (k+2) → Fin n)
    (i : Fin k) (v : Fin (i.val+2)) : fillMap b g ⟨i.castSucc,v⟩ = (b ⟨i,v⟩).val := by
  simp [fillMap]

@[simp] theorem fillMap_last {k n : ℕ} {C : Finset (Fin n)} (b : Bank k C) (g : Fin (k+2) → Fin n)
    (v : Fin (k+2)) : fillMap b g ⟨Fin.last k,v⟩ = g v := by
  simp [fillMap]

theorem fillMap_injective {k n : ℕ} {C : Finset (Fin n)} (b : Bank k C) (g : Fin (k+2) → Fin n)
    (hb : Function.Injective b) (hg : Function.Injective g)
    (hdis : ∀ i a, g i ≠ (b a).val) : Function.Injective (fillMap b g) := by
  intro x y he
  cases x with
  | mk i x =>
    cases y with
    | mk j y =>
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i',hi⟩ | hi
      · subst i
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j',hj⟩ | hj
        · subst j
          simp only [fillMap_cast] at he
          have eq : (⟨i',x⟩ : BankIndex k) = ⟨j',y⟩ := hb (Subtype.ext he)
          have h := congrArg (fun v : BankIndex k => (⟨v.1.castSucc,v.2⟩ : Vertex k)) eq
          exact h
        · subst j
          simp only [fillMap_cast,fillMap_last] at he
          exact False.elim (hdis y ⟨i',x⟩ he.symm)
      · subst i
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j',hj⟩ | hj
        · subst j
          simp only [fillMap_last,fillMap_cast] at he
          exact False.elim (hdis x ⟨j',y⟩ he)
        · subst j
          simp only [fillMap_last] at he
          exact congrArg (fun a => (⟨Fin.last k,a⟩ : Vertex k)) (hg he)

theorem fillMap_edge {k n : ℕ} {C : Finset (Fin n)} (b : Bank k C) (g : Fin (k+2) → Fin n) (t : Transversal k) :
    (edgeOf t).image (fillMap b g) = insert (g (t (Fin.last k))) (bankEdge b (fun i => t i.castSucc)) := by
  classical
  ext v
  rw [edgeOf,Finset.image_image,Finset.mem_image,Finset.mem_insert,bankEdge,Finset.mem_image]
  constructor
  · rintro ⟨i,-,h⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · right
      exact ⟨j,mem_univ _,by simpa only [Function.comp_apply,fillMap_cast] using h⟩
    · left
      simpa only [Function.comp_apply,fillMap_last] using h.symm
  · rintro (h|⟨j,-,h⟩)
    · exact ⟨Fin.last k,mem_univ _,by simpa only [Function.comp_apply,fillMap_last] using h.symm⟩
    · exact ⟨j.castSucc,mem_univ _,by simpa only [Function.comp_apply,fillMap_cast] using h⟩

/-- A support of size k+2 makes an actual forbidden copy, with no induced or
   multipartite assumption on the host. -/
theorem bankSupport_card {k n : ℕ} {H : Finset (Finset (Fin n))}
    (hfree : ¬ @Contains k n H) {C : Finset (Fin n)} (b : Bank k C) :
    (bankSupport H b).card ≤ k+1 := by
  classical
  by_cases hb : Function.Injective b
  · by_contra hn
    have hbnd : k+2 ≤ (bankSupport H b).card := by omega
    obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hbnd
    let equiv : ↥S ≃ Fin (k+2) := Fintype.equivFinOfCardEq (by simpa using hcard)
    let g : Fin (k+2) → Fin n := fun i => (equiv.symm i).val
    have hg : Function.Injective g := fun a b he => equiv.symm.injective (Subtype.ext he)
    have hgm : ∀ j, g j ∈ bankSupport H b := fun j => hS (equiv.symm j).property
    have hg' (j : Fin (k+2)) := hgm j
    have hp : ∀ j, (∀ a : BankIndex k, g j ≠ (b a).val) ∧
        ∀ t : Pick k, insert (g j) (bankEdge b t) ∈ H := by
      intro j
      simpa [bankSupport,hb] using hg' j
    apply hfree
    refine ⟨fillMap b g,fillMap_injective b g hb hg (fun i a => (hp i).1 a),?_⟩
    intro e he
    obtain ⟨t,ht,rfl⟩ := (mem_pattern e).1 he
    rw [fillMap_edge]
    exact (hp (t (Fin.last k))).2 _
  · simp [bankSupport,hb]

theorem eligible_card {k n : ℕ} {H : Finset (Finset (Fin n))}
    (hfree : ¬ @Contains k n H) (C : Finset (Fin n)) :
    (@eligible k n H C).card ≤ (k+1) * C.card^(bankSize k) := by
  classical
  calc
    (@eligible k n H C).card ≤ ∑ b : Bank k C, (bankSupport H b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b : Bank k C, (k+1) := by
      apply Finset.sum_le_sum
      intro b hb
      exact bankSupport_card hfree b
    _ = _ := by
      simp [bankSize,Nat.mul_comm]

end Tuza
