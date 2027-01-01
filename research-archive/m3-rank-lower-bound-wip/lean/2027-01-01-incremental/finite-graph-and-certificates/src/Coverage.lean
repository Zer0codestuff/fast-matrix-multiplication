import Filters

namespace M3Graph

/-- Symmetric/transitive closure of the explicit finite relabeling operations.
This avoids any dependence on the implementation of canonicalization. -/
inductive RelabelEquiv (s : Counts) : Graph → Graph → Prop
  | refl (g) : RelabelEquiv s g g
  | step {g h} : h ∈ g.orbit s → RelabelEquiv s g h
  | symm {g h} : RelabelEquiv s g h → RelabelEquiv s h g
  | trans {g h k} : RelabelEquiv s g h → RelabelEquiv s h k → RelabelEquiv s g k

private theorem fold_choose_mem {α : Type*} (f : α → α → Prop) [DecidableRel f]
    (xs : List α) (z : α) :
    xs.foldl (fun x y => if f y x then y else x) z ∈ z :: xs := by
  induction xs generalizing z with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hy
      have h := ih y
      simp only [List.mem_cons] at h ⊢
      exact h.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e))
    · rename_i hy
      have h := ih z
      simp only [List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun e => Or.inr (Or.inr e))

theorem Graph.canon_equiv (s : Counts) (g : Graph) : RelabelEquiv s g (g.canon s) := by
  have hm := fold_choose_mem (fun x y : Graph => x.key s < y.key s) (g.orbit s) g
  change g.canon s ∈ g :: g.orbit s at hm
  rcases List.mem_cons.mp hm with h | h
  · rw [h]
    exact .refl _
  · exact .step h

theorem Graph.canon_eq_equiv (s : Counts) {g h : Graph}
    (hc : g.canon s = h.canon s) : RelabelEquiv s g h := by
  apply RelabelEquiv.trans (g.canon_equiv s)
  rw [hc]
  exact .symm (h.canon_equiv s)

theorem mem_allGraphs_of_bounded {s : Counts} {g : Graph} (h : g.bounded s = true) :
    g ∈ allGraphs s := by
  have hb : g.ab < 2^(s.a*s.b) ∧ g.bc < 2^(s.b*s.c) ∧ g.ca < 2^(s.c*s.a) :=
    of_decide_eq_true h
  apply List.mem_flatMap.mpr
  refine ⟨g.ab, List.mem_range.mpr hb.1, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨g.bc, List.mem_range.mpr hb.2.1, ?_⟩
  apply List.mem_map.mpr
  refine ⟨g.ca, List.mem_range.mpr hb.2.2, ?_⟩
  cases g
  rfl

theorem covered222_of_row {g : Graph} (hbound : g.bounded ns222 = true)
    (hcheck : check222Row g.ab = true) (hpass : lowProfile ns222 g = true) :
    ∃ h ∈ old222, RelabelEquiv ns222 g h := by
  have hb : g.ab < 16 ∧ g.bc < 16 ∧ g.ca < 16 := of_decide_eq_true hbound
  have h₁ := List.all_eq_true.mp hcheck g.bc (List.mem_range.mpr hb.2.1)
  have h₂ := List.all_eq_true.mp h₁ g.ca (List.mem_range.mpr hb.2.2)
  have hc : cases222.contains (g.canon ns222) = true := by
    cases g
    simp [hpass] at h₂ ⊢
    exact h₂
  have hm : g.canon ns222 ∈ cases222 := List.contains_iff_mem.mp hc
  obtain ⟨h, hh, he⟩ := List.mem_map.mp hm
  exact ⟨h, hh, Graph.canon_eq_equiv ns222 he.symm⟩

end M3Graph

