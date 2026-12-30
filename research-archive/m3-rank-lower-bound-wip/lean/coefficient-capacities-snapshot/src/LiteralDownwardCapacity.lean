import NativeFourSupport
/-! Pure counting/rank extension: an upper capacity at a fixed dimension
implies smaller-dimensional bounds when the tape has enough labels.
No tensor rank or nonzero label assumption is used. -/
namespace M3Native
variable {K I X : Type*} [Field K] [Fintype I]
  [AddCommGroup X] [Module K X] [Module.Finite K X]

theorem literal_span_cap_downward (v : I → X) (d c k : ℕ)
    (hk : k≤d) (ht : c+1≤Fintype.card I)
    (hcap : ∀ G : Finset I,
      Module.finrank K (labelSpan (K:=K) v G)≤d → G.card≤c)
    (G : Finset I)
    (hG : Module.finrank K (labelSpan (K:=K) v G)≤k) :
    G.card+(d-k)≤c := by
  classical
  by_contra! hbad
  have hGc : G.card≤c := hcap G (hG.trans hk)
  let J := Finset.univ \ G
  have hj : J.card=Fintype.card I-G.card := by
    simp [J,Finset.card_sdiff]
  have he : c+1-G.card≤J.card := by omega
  obtain ⟨H,hHJ,hH⟩ := Finset.exists_subset_card_eq he
  have hd : Disjoint G H := by
    rw [Finset.disjoint_left]
    intro i hi hh
    exact (Finset.mem_sdiff.mp (hHJ hh)).2 hi
  have htot : (G∪H).card=c+1 := by
    rw [Finset.card_union_of_disjoint hd,hH]
    omega
  have hgl : G⊆G∪H := Finset.subset_union_left
  have hr := labelSpan_rank_loss (K:=K) v (G∪H) G hgl
  have hsmall : Module.finrank K (labelSpan (K:=K) v (G∪H))≤d := by
    omega
  have hc := hcap (G∪H) hsmall
  omega

theorem literal_span_caps_of_four (v : I→X)
    (ht : 7≤Fintype.card I)
    (hcap : ∀ G : Finset I,
      Module.finrank K (labelSpan (K:=K) v G)≤4 → G.card≤6)
    (G : Finset I) :
    let d:=Module.finrank K (labelSpan (K:=K) v G)
    (d≤1→G.card≤3)∧(d≤2→G.card≤4)∧(d≤3→G.card≤5) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro h
    have hh := literal_span_cap_downward (K:=K) v 4 6 1 (by decide) ht hcap G h
    omega
  · intro h
    have hh := literal_span_cap_downward (K:=K) v 4 6 2 (by decide) ht hcap G h
    omega
  · intro h
    have hh := literal_span_cap_downward (K:=K) v 4 6 3 (by decide) ht hcap G h
    omega

#print axioms literal_span_cap_downward
#print axioms literal_span_caps_of_four
end M3Native
