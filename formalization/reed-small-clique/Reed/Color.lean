module

public import Reed.Tail
public import Mathlib.Data.Nat.Log

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed
variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Option C}
  {h y x z j : V} {W : Finset V} {D w t k : ℕ}

lemma exists_mem_notMem_of_card_lt {α : Type*} {s u : Finset α} (e : #s < #u) :
    ∃ a ∈ u, a ∉ s := by
  by_contra! h
  exact e.not_ge (card_le_card h)

lemma best_exists (G : SimpleGraph V) (C : Type*) [Fintype C] : ∃ c : V → Option C, Best G c := by
  let A := univ.filter (Proper (C := C) G)
  have non : A.Nonempty := ⟨fun _ => none,by simp [A, Proper]⟩
  obtain ⟨c,hc,m⟩ := exists_min_image A (fun c => #(holes c)) non
  exact ⟨c,(mem_filter.mp hc).2,fun d hd => m d (mem_filter.mpr ⟨mem_univ _,hd⟩)⟩

lemma pool_nonempty [Fintype C] {L : ℕ} (q : Params G C D t L) (I : Finset V) :
    (pool G C t ∅ I).Nonempty := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨c,p⟩ := best_exists G C
    exact ⟨c, by simp [p]⟩
  | @insert b s _ ih =>
    have pos := card_pos.mpr ih
    have low := conditional q ∅ s b
    have a := (Nat.mul_le_mul_right _ q.pos).trans low
    obtain ⟨c,hc,h⟩ := exists_mem_notMem_of_card_lt
      (show #(tail G ∅ b (t-1) (pool G C t ∅ s)) < #(pool G C t ∅ s) by omega)
    obtain ⟨p,w,i⟩ := mem_pool.mp hc
    have lt : #(Hs G c ∅ b) < t-1 :=
      lt_of_not_ge (fun e => h (mem_filter.mpr ⟨hc,e⟩))
    exact ⟨c,mem_pool.mpr ⟨p,w,by rw [forall_mem_insert]; exact ⟨by omega,i⟩⟩⟩

lemma greedy (s : Finset V) (pos : 0 < t) (h : ∀ v, #(nbr G v ∩ s) < t) :
    ∃ d : V → Fin t, ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → d i ≠ d j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,pos⟩,by simp⟩
  | @insert v s vs ih =>
    have lt : ∀ i, #(nbr G i ∩ s) < t := fun i =>
      lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert _ _))) (h i)
    obtain ⟨d,hd⟩ := ih lt
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt
      (show #((nbr G v ∩ s).image d) < #(univ : Finset (Fin t)) by
        simpa using lt_of_le_of_lt card_image_le (lt v))
    have valid : ∀ j ∈ s, G.Adj v j → a ≠ d j := fun j js adj e =>
      ha (mem_image.mpr ⟨j,mem_inter.mpr ⟨mem_nbr.mpr adj,js⟩,e.symm⟩)
    refine ⟨fun i => if i = v then a else d i, ?_⟩
    intro i hi j hj ij
    rcases mem_insert.mp hi with rfl | si
    · simpa [ij.ne.symm] using valid j (mem_of_mem_insert_of_ne hj ij.ne.symm) ij
    rcases mem_insert.mp hj with rfl | sj
    · simpa [ij.ne] using (valid i si ij.symm).symm
    have iv : i ≠ v := by rintro rfl; contradiction
    have jv : j ≠ v := by rintro rfl; contradiction
    simpa [iv,jv] using hd i si j sj ij

lemma finish {L : ℕ} (q : Params G (Fin k) D t L) : G.Colorable (k+t) := by
  obtain ⟨c,hc⟩ := pool_nonempty q univ
  obtain ⟨p,_,i⟩ := mem_pool.mp hc
  have bound : ∀ v, #(nbr G v ∩ holes c) < t := by
    intro v
    rw [show nbr G v ∩ holes c = Hs G c ∅ v by ext; simp [free]]
    exact i v (mem_univ _)
  obtain ⟨d,hd⟩ := greedy (holes c) (by have := q.large; omega) bound
  let f : V → Fin k ⊕ Fin t := fun v => (c v).elim (Sum.inr (d v)) Sum.inl
  have valid : ∀ {i j}, G.Adj i j → f i ≠ f j := by
    intro i j ij
    cases a : c i with
    | none =>
      cases b : c j with
      | none => simpa [f,a,b] using hd i (mem_holes.mpr a) j (mem_holes.mpr b) ij
      | some => simp [f,a,b]
    | some u =>
      have ne := p.good ij (by simp [a])
      cases b : c j with
      | none => simp [f,a,b]
      | some => simpa [f,a,b] using ne
  simpa using (Coloring.mk (G := G) f valid).colorable

lemma degree_bound [DecidableRel G.Adj] (v : V) : #(nbr G v) ≤ G.maxDegree := by
  rw [show nbr G v = G.neighborFinset v by ext; simp, card_neighborFinset_eq_degree]
  exact G.degree_le_maxDegree v

theorem finite_bound (deg : ∀ v, #(nbr G v) ≤ D) (large : 8 ≤ t)
    (cube : 64 * D * (G.cliqueNum^2 + D) ≤ t^3) (growth : 16*D^5 ≤ 2^t) :
    G.Colorable (min (D+1) ((D+1)/2+2*t)) := by
  by_cases a : D+1 ≤ (D+1)/2+2*t
  · rw [min_eq_left a]
    obtain ⟨d,hd⟩ := greedy (G := G) (t := D+1) univ (by omega)
      (fun v => by simpa using Nat.lt_succ_of_le (deg v))
    exact ⟨Coloring.mk d (fun {i j} ij => hd i (mem_univ _) j (mem_univ _) ij)⟩
  rw [min_eq_right (by omega), show (D+1)/2+2*t = (D+1)/2+t+t by omega]
  exact finish (D := D) (L := 2^t) ⟨deg,large,by omega,by rw [Fintype.card_fin]; omega,
    by omega,le_rfl,cube⟩

end Reed
