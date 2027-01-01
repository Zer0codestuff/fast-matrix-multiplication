import IncidenceWitness
import HighPruned
import Mathlib.Data.List.Nodup
namespace M3Graph

theorem row_capacity_from_lists {T : Type*} [Fintype T]
    (c b : T → Option Nat) (C B : List Nat)
    (hC : C.Nodup) (hB : B.Nodup)
    (hc : ∀ x∈C, ∃ t, c t=some x)
    (hb : ∀ y∈B, ∃ t, c t=none ∧ b t=some y) :
    C.length+B.length ≤ Fintype.card T := by
  classical
  have he (i : Fin C.length) : ∃ t, c t=some (C.get i) :=
    hc _ (List.get_mem C i)
  have hg (i : Fin B.length) : ∃ t, c t=none ∧ b t=some (B.get i) :=
    hb _ (List.get_mem B i)
  let f : Fin C.length → T := fun i => Classical.choose (he i)
  let g : Fin B.length → T := fun i => Classical.choose (hg i)
  simpa using station_row_capacity c b C.get B.get hC.injective_get hB.injective_get f g
    (fun i => Classical.choose_spec (he i))
    (fun i => (Classical.choose_spec (hg i)).1)
    (fun i => (Classical.choose_spec (hg i)).2)

theorem row_triangle_from_list {T : Type*}
    (c b : T → Option Nat) (J : List Nat) (k : Nat)
    (hJ : J.Nodup) (hW : ∀ j∈J, ∃ t, c t=some k ∧ b t=some j)
    (unique : ∀ x y, c x=some k → c y=some k → x=y) :
    J.length≤1 := by
  classical
  have he (i : Fin J.length) : ∃ t, c t=some k ∧ b t=some (J.get i) :=
    hW _ (List.get_mem J i)
  let f : Fin J.length → T := fun i => Classical.choose (he i)
  simpa using station_triangle_capacity c b k J.get hJ.injective_get f
    (fun i => (Classical.choose_spec (he i)).1)
    (fun i => (Classical.choose_spec (he i)).2) unique

def pairOnlyCols (c u : Nat) (B : List Nat) (m : Nat) : List Nat :=
  (List.range B.length).filter fun j => m.testBit j &&
    pop (u &&& B[j]?.getD 0) c == 0
def triangleCols (u : Nat) (B : List Nat) (m k : Nat) : List Nat :=
  (List.range B.length).filter fun j => m.testBit j && u.testBit k && (B[j]?.getD 0).testBit k

/-- The extra row-pruning conditions used to make the high-count census
small follow from literal station support witnesses and uniqueness of an
A-C shared label. Cell admissibility and reciprocal-axis degree bounds
are the existing separate incidence hypotheses. -/
theorem rowChoiceOK_of_witnesses {T : Type*} [Fintype T]
    (c u : Nat) (B : List Nat) (m : Nat)
    (physC physB : T → Option Nat) (hT : Fintype.card T≤3)
    (hCell : (List.range B.length).all (fun j =>
      (cellChoices c u (B[j]?.getD 0)).contains (m.testBit j))=true)
    (hDegree : ((List.range B.length).filter (fun j=>!(m.testBit j))).length≤2)
    (hC : ∀ k∈(List.range c).filter u.testBit, ∃ t, physC t=some k)
    (hP : ∀ j∈pairOnlyCols c u B m, ∃ t, physC t=none ∧ physB t=some j)
    (hTr : ∀ k<c, ∀ j∈triangleCols u B m k, ∃ t, physC t=some k ∧ physB t=some j)
    (hUnique : ∀ k<c, ∀ x y, physC x=some k → physC y=some k → x=y) :
    rowChoiceOK c u B m=true := by
  have hpack := row_capacity_from_lists physC physB
    ((List.range c).filter u.testBit) (pairOnlyCols c u B m)
    (List.nodup_range.filter _) (List.nodup_range.filter _) hC hP
  have hpack' : pop u c+(pairOnlyCols c u B m).length≤3 := hpack.trans hT
  have htri : ∀ k<c, (triangleCols u B m k).length≤1 :=
    fun k hk => row_triangle_from_list physC physB _ k
      (List.nodup_range.filter _) (hTr k hk) (hUnique k hk)
  unfold rowChoiceOK
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨hCell,hDegree⟩,hpack'⟩,?_⟩
  apply List.all_eq_true.mpr
  intro k hk
  exact decide_eq_true (htri k (List.mem_range.mp hk))

end M3Graph
