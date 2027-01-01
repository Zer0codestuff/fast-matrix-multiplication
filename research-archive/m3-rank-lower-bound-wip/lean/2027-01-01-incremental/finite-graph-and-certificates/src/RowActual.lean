import RowNecessity
namespace M3Graph

private theorem pop_zero_bit (m c k : Nat) (h : pop m c=0) (hk:k<c) :
    m.testBit k=false := by
  have hnil := List.length_eq_zero_iff.mp h
  by_cases htrue : m.testBit k=true
  · have hm : k∈(List.range c).filter m.testBit :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hk,htrue⟩
    rw [hnil] at hm
    simp at hm
  · simpa using htrue

/-- Row-local data supplied by an actual station: labels have physical C/B
indices or no index; graph tests identify these shared labels; triangle
reciprocity supplies an actual common label; C-pair uniqueness holds.
These are the local incidence facts, not a row-capacity hypothesis. -/
structure ActualRow (T : Type*) [Fintype T] (c u : Nat) (B : List Nat) (m : Nat) where
  physC : T → Option Nat
  physB : T → Option Nat
  size : Fintype.card T≤3
  Cbound : ∀ t k, physC t=some k → k<c
  Chit : ∀ k<c, u.testBit k=true ↔ ∃ t, physC t=some k
  Bhit : ∀ j<B.length, m.testBit j=true ↔ ∃ t, physB t=some j
  BCedge : ∀ t j k, physB t=some j → physC t=some k → (B[j]?.getD 0).testBit k=true
  triangle : ∀ j<B.length, ∀ k<c, m.testBit j=true →
    u.testBit k=true → (B[j]?.getD 0).testBit k=true →
      ∃ t, physC t=some k ∧ physB t=some j
  uniqueC : ∀ k<c, ∀ x y, physC x=some k → physC y=some k → x=y
  cells : (List.range B.length).all (fun j =>
    (cellChoices c u (B[j]?.getD 0)).contains (m.testBit j))=true
  degree : ((List.range B.length).filter (fun j=>!(m.testBit j))).length≤2

theorem ActualRow.rowChoiceOK {T : Type*} [Fintype T] {c u : Nat} {B : List Nat} {m : Nat}
    (h : ActualRow T c u B m) : M3Graph.rowChoiceOK c u B m=true := by
  apply rowChoiceOK_of_witnesses c u B m h.physC h.physB h.size h.cells h.degree
  · intro k hk
    have hh := List.mem_filter.mp hk
    exact (h.Chit k (List.mem_range.mp hh.1)).mp hh.2
  · intro j hj
    have hh := List.mem_filter.mp hj
    have hj' : j<B.length := List.mem_range.mp hh.1
    have hp := hh.2
    simp only [Bool.and_eq_true,beq_iff_eq] at hp
    obtain ⟨t,ht⟩ := (h.Bhit j hj').mp hp.1
    refine ⟨t,?_,ht⟩
    cases hC : h.physC t with
    | none => rfl
    | some k =>
      exfalso
      have hk := h.Cbound t k hC
      have hu : u.testBit k=true := (h.Chit k hk).mpr ⟨t,hC⟩
      have hB := h.BCedge t j k ht hC
      have hz := pop_zero_bit _ _ k hp.2 hk
      simp [Nat.testBit_and,hu,hB] at hz
  · intro k hk j hj
    have hh := List.mem_filter.mp hj
    have hf := hh.2
    simp only [Bool.and_eq_true] at hf
    exact h.triangle j (List.mem_range.mp hh.1) k hk hf.1.1 hf.1.2 hf.2
  · exact h.uniqueC

end M3Graph
