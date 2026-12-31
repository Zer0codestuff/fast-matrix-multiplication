module

public import Reed.Clique

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed
variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Option C}
  {h y x z j : V} {W : Finset V} {D w t k : ℕ}

lemma sees (p : Best G c) (u : c h = none) (a : Option C) (ha : a ≠ none) :
    ∃ v ∈ nbr G h, c v = a := by
  by_contra! no
  obtain ⟨d,hd,lt⟩ := fresh p.good u ha (fun i hi => no i (mem_nbr.mpr hi))
  exact lt.not_ge (p.least d hd)

def palette (C : Type*) [Fintype C] := (univ : Finset C).image some

@[simp] lemma size_palette [Fintype C] : #(palette C) = Fintype.card C := by
  simp [palette, card_image_of_injective _ (@Option.some.inj _)]

lemma donor_count [Fintype C] (p : Best G c) (u : c h = none) :
    2 * Fintype.card C ≤ #(nbr G h) + #(Ds G c h) := by
  have a : ∑ _ ∈ palette C, 2 ≤ ∑ β ∈ palette C,
      (#((nbr G h).filter (fun i => c i = β)) + #((Ds G c h).filter (fun i => c i = β))) := by
    refine sum_le_sum (fun β hb => ?_)
    obtain ⟨b, _, rfl⟩ := mem_image.mp hb
    obtain ⟨i,hi,e⟩ := sees p u (some b) (by simp)
    let s := (nbr G h).filter (fun j => c j = some b)
    have si : i ∈ s := mem_filter.mpr ⟨hi,e⟩
    by_cases q : 1 < #s
    · exact le_add_right q
    have d : Gives G c i h :=
      ⟨mem_nbr.mp hi, by simp [e], fun j hj eq =>
        card_le_one.mp (le_of_not_gt q) j (mem_filter.mpr ⟨mem_nbr.mpr hj, eq.trans e⟩) i si⟩
    exact Nat.add_le_add (card_pos.mpr ⟨i,si⟩)
      (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_Ds.mpr d,e⟩⟩)
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter,
    sum_const, smul_eq_mul, size_palette, mul_comm] at a
  exact a.trans (Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _))

def other (G : SimpleGraph V) (c : V → Option C) (x h : V) :=
  (Ds G c h).filter (fun i => c i ≠ c x)

lemma other_count : #(Ds G c h) ≤ #(other G c x h) + 1 := by
  rw [← card_filter_add_card_filter_not (s := Ds G c h) (fun i => c i ≠ c x)]
  apply Nat.add_le_add_left
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨d,e⟩ := mem_filter.mp hj
  exact (mem_Ds.mp d).2.2 i (mem_Ds.mp a).1 ((not_ne_iff.mp b).trans (not_ne_iff.mp e).symm)

abbrev Family (V C : Type*) := Finset (V → Option C)

omit [Fintype V] in
/-- Count moves with a fixed recipient by injecting (coloring, donor) into
the corresponding reverse pairs, then sum over recipients. -/
lemma transport {A B : Family V C} {S T : (V → Option C) → Finset V}
    {F L : (V → Option C) → V → Finset V}
    (ok : ∀ c ∈ A, ∀ h ∈ S c, ∀ y ∈ F c h,
      c h = none ∧ h ≠ y ∧ move c h y ∈ B ∧ h ∈ T (move c h y) ∧ y ∈ L (move c h y) h) :
    ∑ c ∈ A, ∑ h ∈ S c, #(F c h) ≤ ∑ c ∈ B, ∑ h ∈ T c, #(L c h) := by
  let src := A.sigma (fun c => (S c).sigma (F c))
  let dst := B.sigma (fun c => (T c).sigma (L c))
  let f : (Σ _ : V → Option C, Σ _ : V, V) → (Σ _ : V → Option C, Σ _ : V, V) :=
    fun ⟨c,h,y⟩ => ⟨move c h y,h,y⟩
  have a : Set.MapsTo f ↑src ↑dst := by
    rintro ⟨c,h,y⟩ hs
    obtain ⟨ca,hh,hy⟩ := (show c ∈ A ∧ h ∈ S c ∧ y ∈ F c h by simpa [src] using hs)
    obtain ⟨_,_,mb,mt,ml⟩ := ok c ca h hh y hy
    simp [dst, f, mb, mt, ml]
  have b : Set.InjOn f ↑src := by
    apply Set.LeftInvOn.injOn (f₁' := fun ⟨c,h,y⟩ => ⟨move c y h,h,y⟩)
    rintro ⟨c,h,y⟩ hs
    obtain ⟨ca,hh,hy⟩ := (show c ∈ A ∧ h ∈ S c ∧ y ∈ F c h by simpa [src] using hs)
    obtain ⟨u,ne,_⟩ := ok c ca h hh y hy
    simp [f, undo u ne]
  simpa only [src, dst, card_sigma] using card_le_card_of_injOn f a b

end Reed
