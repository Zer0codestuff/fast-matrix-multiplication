import RectNoProportional
/-! A finite support form of the small full-support simple-pair relation
lemma, with the scalar coefficients absorbed in the first factor. -/
open scoped BigOperators
namespace M3Pointcap
variable {K P Q I : Type*} [Field K]

theorem finite_short_relation [DecidableEq I] (G : Finset I)
    (x : I→P→K) (y : I→Q→K)
    (hne : G.Nonempty) (h3 : G.card≤3)
    (hx : ∀ i∈G,x i≠0) (hy : ∀ i∈G,y i≠0)
    (hrel : ∀ p q,∑ i∈G,x i p*y i q=0) :
    (∃ i∈G,∀ j∈G,∃ c : K,y j=c • y i) ∨
      (G.card=3 ∧ ∃ i∈G,∀ j∈G,∃ c : K,x j=c • x i) := by
  classical
  obtain ⟨i,hi⟩ := hne
  by_cases hother : ∃ j∈G,j≠i
  · obtain ⟨j,hj,hji⟩ := hother
    by_cases hthird : ∃ k∈G,k≠i ∧ k≠j
    · obtain ⟨k,hk,hki,hkj⟩ := hthird
      have hsub : ({i,j,k} : Finset I)⊆G := by
        intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl|rfl|rfl <;> assumption
      have hcard : ({i,j,k} : Finset I).card=3 := by simp [hji,Ne.symm hji,hki,Ne.symm hki,hkj,Ne.symm hkj]
      have he : G=({i,j,k} : Finset I) := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have h : ∀ p q,x i p*y i q+x j p*y j q+x k p*y k q=0 := by
        intro p q
        have hh := hrel p q
        rw [he,Finset.sum_insert (by simp [Ne.symm hji,Ne.symm hki]),
          Finset.sum_insert (by simp [Ne.symm hkj]),Finset.sum_singleton] at hh
        simpa [add_assoc] using hh
      rcases three_simple_relation (x i) (x j) (x k) (y i) (y j) (y k)
        (hx i hi) (hy k hk) h with hleft|hright
      · right
        obtain ⟨c,d,hc,hd⟩ := hleft
        refine ⟨by rw [he,hcard],i,hi,?_⟩
        intro l hl
        rw [he] at hl
        simp only [Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with rfl|rfl|rfl
        · exact ⟨1,by simp⟩
        · exact ⟨c,funext hc⟩
        · exact ⟨d,funext hd⟩
      · left
        obtain ⟨c,d,hc,hd⟩ := hright
        refine ⟨k,hk,?_⟩
        intro l hl
        rw [he] at hl
        simp only [Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with rfl|rfl|rfl
        · exact ⟨c,funext hc⟩
        · exact ⟨d,funext hd⟩
        · exact ⟨1,by simp⟩
    · have he : G=({i,j} : Finset I) := by
        ext k
        constructor
        · intro hk
          by_contra hn
          exact hthird ⟨k,hk,by simpa [Finset.mem_insert,Finset.mem_singleton] using hn⟩
        · intro hk
          simp only [Finset.mem_insert,Finset.mem_singleton] at hk
          rcases hk with rfl|rfl <;> assumption
      have h : ∀ p q,x i p*y i q+x j p*y j q=0 := by
        intro p q
        have hh := hrel p q
        rwa [he,Finset.sum_insert (by simp [Ne.symm hji]),Finset.sum_singleton] at hh
      obtain ⟨_,d,hd⟩ := two_simple_relation (x i) (x j) (y i) (y j)
        (hx i hi) (hy j hj) h
      left
      refine ⟨j,hj,?_⟩
      intro k hk
      rw [he] at hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact ⟨d,funext hd⟩
      · exact ⟨1,by simp⟩
  · have he : G={i} := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_singleton.mpr (by by_contra hn; exact hother ⟨j,hj,hn⟩)
      · intro hj
        rwa [Finset.mem_singleton.mp hj]
    obtain ⟨p,hp⟩ := exists_nonzero_coord (hx i hi)
    obtain ⟨q,hq⟩ := exists_nonzero_coord (hy i hi)
    exfalso
    apply mul_ne_zero hp hq
    simpa [he] using hrel p q

#print axioms finite_short_relation
end M3Pointcap
