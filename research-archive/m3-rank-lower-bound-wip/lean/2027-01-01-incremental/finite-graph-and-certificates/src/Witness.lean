import Coverage

namespace M3Graph

/-- An explicit orbit witness: the tested mask is the certified relabeling
of a known residual representative. -/
structure Witness where
  raw : Graph
  old : Graph
  ax : List Nat
  ps : List Nat × List Nat × List Nat
  deriving Repr

def Witness.valid (s : Counts) (olds : List Graph) (w : Witness) : Bool :=
  olds.contains w.old && (axisPerms s).contains w.ax &&
    (permutations s).contains w.ps && w.raw == w.old.relabel s w.ax w.ps

theorem Witness.sound {s : Counts} {olds : List Graph} {w : Witness}
    (h : w.valid s olds = true) :
    ∃ g ∈ olds, RelabelEquiv s w.raw g := by
  simp only [Witness.valid, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  refine ⟨w.old,h.1.1.1,RelabelEquiv.symm ?_⟩
  rw [h.2]
  apply RelabelEquiv.step
  apply List.mem_flatMap.mpr
  refine ⟨w.ax,h.1.1.2,?_⟩
  apply List.mem_map.mpr
  exact ⟨w.ps,h.1.2,rfl⟩

def checkWitnessRow (s : Counts) (pass : Graph → Bool)
    (ab : Nat) (ws : List Witness) : Bool :=
  (List.range (2^(s.b*s.c))).all fun bc =>
    (List.range (2^(s.c*s.a))).all fun ca =>
      let g : Graph := ⟨ab,bc,ca⟩
      !pass g || ws.any fun w => w.raw == g

theorem covered_of_witness_row {s : Counts} {pass : Graph → Bool}
    {olds : List Graph} {ws : List Witness} {g : Graph}
    (hbound : g.bounded s = true) (hcheck : checkWitnessRow s pass g.ab ws = true)
    (hvalid : ws.all (Witness.valid s olds) = true) (hpass : pass g = true) :
    ∃ h ∈ olds, RelabelEquiv s g h := by
  have hb : g.ab < 2^(s.a*s.b) ∧ g.bc < 2^(s.b*s.c) ∧ g.ca < 2^(s.c*s.a) :=
    of_decide_eq_true hbound
  have h₁ := List.all_eq_true.mp hcheck g.bc (List.mem_range.mpr hb.2.1)
  have h₂ := List.all_eq_true.mp h₁ g.ca (List.mem_range.mpr hb.2.2)
  have hw : (ws.any fun w => w.raw == g) = true := by
    cases g
    simp [hpass] at h₂ ⊢
    exact h₂
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp hw
  have hv := List.all_eq_true.mp hvalid w hw
  simp only [beq_iff_eq] at he
  rw [← he]
  exact w.sound hv

end M3Graph

