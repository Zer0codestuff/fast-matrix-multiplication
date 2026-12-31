module

public import Reed.Mean

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed
variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Option C}
  {h y x z j : V} {W : Finset V} {D w t k : ℕ}

variable [Fintype C] {I : Finset V} {A : Family V C} {L : ℕ}

omit [Fintype C] in
lemma incidence (A : Family V C) (G : SimpleGraph V) (z : V) (W : Finset V) :
    ∑ c ∈ A, #(Hs G c W z) =
    ∑ h ∈ (nbr G z) \ W, #(A.filter fun c => free c W h) := by
  have eq : ∀ c ∈ A, Hs G c W z = ((nbr G z) \ W).filter (free c W) := by
    intro c _
    ext v
    simp [free]
    tauto
  rw [sum_congr rfl (fun c hc => congrArg card (eq c hc))]
  simp only [card_filter]
  rw [sum_comm]

omit [Fintype C] in
lemma remaining (f : free c W h) (a : G.Adj z h) :
    #(Hs G c (insert h W) z) + 1 = #(Hs G c W z) := by
  have eq : Hs G c (insert h W) z = (Hs G c W z).erase h := by
    ext v
    simp [free]
    tauto
  rw [eq]
  exact card_erase_add_one (mem_Hs.mpr ⟨a,f⟩)

variable (q : Params G C D t L)
include q

/-- Count a marked free neighbor, force it, and repeat. Each step costs
a factor of at most 1/16 above the half-threshold. -/
lemma decay (ih : Short G C t L (#I)) (far : Far G I z) (r : ℕ) (W : Finset V) :
    16^r * #(tail G W z (t/2+r) (pool G C t W I)) ≤ #(pool G C t W I) := by
  induction r generalizing W with
  | zero => simpa [tail] using
      (card_filter_le (pool G C t W I) (fun c => t/2 ≤ #(Hs G c W z)))
  | succ r ind =>
    let A := pool G C t W I
    let B := tail G W z (t/2+(r+1)) A
    have low : (t/2+(r+1)) * #B ≤ ∑ c ∈ B, #(Hs G c W z) := by
      rw [mul_comm, ← sum_const_nat (f := fun _ => t/2+(r+1)) (fun _ _ => rfl)]
      exact sum_le_sum (fun _ hc => (mem_filter.mp hc).2)
    have step : 16^r * ((t/2+(r+1)) * #B) ≤ ∑ c ∈ A, #(Hs G c W z) := by
      refine (Nat.mul_le_mul_left _ low).trans ?_
      rw [incidence, incidence, mul_sum]
      apply sum_le_sum
      intro h hh
      obtain ⟨adj,nh⟩ := mem_sdiff.mp hh
      have zh := mem_nbr.mp adj
      have eq := force (C := C) (t := t) far zh nh
      change _ ≤ #(pool G C t W I |>.filter fun c => free c W h)
      rw [← eq]
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (ind (insert h W))
      intro c hc
      obtain ⟨cb,f⟩ := mem_filter.mp hc
      obtain ⟨ca,hi⟩ := mem_filter.mp cb
      exact mem_filter.mpr ⟨by rw [eq]; exact mem_filter.mpr ⟨ca,f⟩, by
        have := remaining f zh
        omega⟩
    have ht : 0 < t := by have := q.large; omega
    apply Nat.le_of_mul_le_mul_left _ ht
    change t * (16^(r+1) * #B) ≤ t * #A
    calc
      _ = (t*16) * (16^r * #B) := by ring
      _ ≤ (64*(t/2+(r+1))) * (16^r * #B) := Nat.mul_le_mul_right _ (by omega)
      _ = 64 * (16^r * ((t/2+(r+1)) * #B)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ step).trans (mean q ih far W)

lemma distant (ih : Short G C t L (#I)) (far : Far G I z) (W : Finset V) :
    2 * L * #(tail G W z (t-1) (pool G C t W I)) ≤ #(pool G C t W I) := by
  let r := t-1-t/2
  have hl := q.large
  have pow : 2*L ≤ 16^r := by
    rw [show 16 = 2^4 by decide, ← pow_mul]
    calc
      _ ≤ 2 * 2^t := Nat.mul_le_mul_left _ q.growth
      _ = 2^(t+1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  have a := decay q ih far r W
  rw [show t/2+r = t-1 by unfold r; omega] at a
  exact (Nat.mul_le_mul_right _ pow).trans a

/-- Restore all nearby conditions in one union bound over the far pool.
The inequality also covers empty pools, without conditioning on a null event. -/
theorem conditional (W I : Finset V) (z : V) :
    L * #(tail G W z (t-1) (pool G C t W I)) ≤ #(pool G C t W I) := by
  suffices all : ∀ n, Short G C t L n from all (#I+1) W I (by omega) z
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ind =>
    intro W I le z
    have short : Short G C t L (#I) :=
      fun w j hj => ind w j (by omega)
    let J := I \ near G z
    have sub : J ⊆ I := sdiff_subset
    have sm := card_le_card sub
    have far : Far G J z := fun _ h => (mem_sdiff.mp h).2
    have sh : Short G C t L (#J) := fun w j hj => short w j (by omega)
    have main := distant q sh far W
    have inc := weaken (G := G) (C := C) (t := t) (W := W) sub
    have cover : #(pool G C t W J) ≤ 2 * #(pool G C t W I) := by
      by_cases eq : J = I
      · rw [eq]; omega
      have lt := card_lt_card (show J ⊂ I from ⟨sub, fun r => eq (Subset.antisymm sub r)⟩)
      let A := pool G C t W J
      let E := (I ∩ near G z).biUnion (fun b => tail G W b (t-1) A)
      have el : L * #E ≤ 2 * D^3 * #A := by
        refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
        rw [mul_sum]
        exact (sumBound (fun b _ => short W J lt b)).trans (Nat.mul_le_mul_right _
          ((card_le_card inter_subset_right).trans (near_bound q.deg z)))
      have d : 1 ≤ D := by have := q.small; have := q.large; omega
      have sl : 4 * D^3 ≤ L := by
        have := Nat.pow_le_pow_right d (show 3 ≤ 5 by decide)
        have := q.scale
        omega
      have e : 2 * #E ≤ #A := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D^3 by positivity)
        rw [← mul_assoc, show 2*D^3*2 = 4*D^3 by ring]
        exact (Nat.mul_le_mul_right _ sl).trans el
      refine restored inc ?_ e le_rfl
      intro c ca no
      by_contra miss
      obtain ⟨p,w,j⟩ := mem_pool.mp ca
      apply no
      refine mem_pool.mpr ⟨p,w, fun b bi => ?_⟩
      by_cases bn : b ∈ near G z
      · by_contra! h
        exact miss (mem_biUnion.mpr ⟨b,mem_inter.mpr ⟨bi,bn⟩,mem_filter.mpr ⟨ca,by omega⟩⟩)
      exact j b (mem_sdiff.mpr ⟨bi,bn⟩)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ inc))).trans
      (main.trans cover)

end Reed
