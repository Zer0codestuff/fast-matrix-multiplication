import LiteralIncidence
import KeySemantics
import Mathlib.Data.Finset.Card
namespace M3Graph

def supportHit {I:Type*} [DecidableEq I] (F:Nat→Nat→Finset I)
    (a i b j:Nat):Bool := decide ((F a i ∩ F b j).Nonempty)

theorem supportHit_iff {I:Type*} [DecidableEq I] (F:Nat→Nat→Finset I) (a i b j:Nat):
    supportHit F a i b j=true ↔ ∃x,x∈F a i ∧ x∈F b j := by
  simp [supportHit,Finset.Nonempty,Finset.mem_inter]

theorem supportHit_symm {I:Type*} [DecidableEq I] (F:Nat→Nat→Finset I) (a i b j:Nat):
    supportHit F a i b j=supportHit F b j a i := by
  simp [supportHit,Finset.inter_comm]

/-- Support families supplied by the actual three cyclic atom banks.
Each field is a local physical theorem or elementary support fact.
They are invariant under reindexing all actual atom families. -/
structure StationFamilies (I:Type*) [Fintype I] [DecidableEq I] (s:Counts) where
  supports:Nat→Nat→Finset I
  size3:∀a i,a<3→i<s.size a→(supports a i).card=3
  disjoint:∀a i j,a<3→i<s.size a→j<s.size a→i≠j→Disjoint (supports a i) (supports a j)
  oppositeOne:∀a b i j,a<3→b<3→a≠b→i<s.size a→j<s.size b→
    (supports a i∩supports b j).card≤1
  triangle:∀a b c i j k,a<3→b<3→c<3→a≠b→a≠c→b≠c→
    i<s.size a→j<s.size b→k<s.size c→
    supportHit supports a i b j=true→supportHit supports a i c k=true→
    supportHit supports b j c k=true→∃x,x∈supports a i ∧ x∈supports b j ∧ x∈supports c k
  miss:∀a b i,a<3→b<3→a≠b→i<s.size a→
    ((vertices s b).filter (fun j=>!(supportHit supports a i b j))).length≤2
  twoMissUnique:∀a b i i' j k,a<3→b<3→a≠b→i<s.size a→i'<s.size a→
    j<s.size b→k<s.size b→j≠k→
    supportHit supports a i b j=false→supportHit supports a i b k=false→
    supportHit supports a i' b j=false→supportHit supports a i' b k=false→i=i'
  fullForce:∀a b c i j,a<3→b<3→c<3→a≠b→a≠c→b≠c→i<s.size a→j<s.size b→
    ((vertices s c).filter (fun k=>supportHit supports a i c k && supportHit supports b j c k)).length=1→
    (((vertices s c).filter (fun k=>supportHit supports a i c k)).length=3 ∨
      ((vertices s c).filter (fun k=>supportHit supports b j c k)).length=3)→
    supportHit supports a i b j=true

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}

def graph (F:StationFamilies I s):Graph :=
  ⟨relationMask s 0 1 (fun i j=>supportHit F.supports 0 i 1 j),
    relationMask s 1 2 (fun i j=>supportHit F.supports 1 i 2 j),
    relationMask s 2 0 (fun i j=>supportHit F.supports 2 i 0 j)⟩

theorem graph_edge (F:StationFamilies I s) (a b i j:Nat)
    (ha:a<3) (hb:b<3) (hne:a≠b) (hi:i<s.size a) (hj:j<s.size b):
    F.graph.edge s a i b j=supportHit F.supports a i b j := by
  have ha':a=0∨a=1∨a=2:=by omega
  have hb':b=0∨b=1∨b=2:=by omega
  rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;> try contradiction
  · change (relationMask s 0 1 (fun i j=>supportHit F.supports 0 i 1 j)).testBit (i*s.b+j)=_
    exact relationMask_bit s 0 1 i j (fun i j=>supportHit F.supports 0 i 1 j) hi hj
  · change (relationMask s 2 0 (fun i j=>supportHit F.supports 2 i 0 j)).testBit (j*s.a+i)=_
    exact (relationMask_bit s 2 0 j i (fun j i=>supportHit F.supports 2 j 0 i) hj hi).trans (supportHit_symm F.supports 2 j 0 i)
  · change (relationMask s 0 1 (fun i j=>supportHit F.supports 0 i 1 j)).testBit (j*s.b+i)=_
    exact (relationMask_bit s 0 1 j i (fun j i=>supportHit F.supports 0 j 1 i) hj hi).trans (supportHit_symm F.supports 0 j 1 i)
  · change (relationMask s 1 2 (fun i j=>supportHit F.supports 1 i 2 j)).testBit (i*s.c+j)=_
    exact relationMask_bit s 1 2 i j (fun i j=>supportHit F.supports 1 i 2 j) hi hj
  · change (relationMask s 2 0 (fun i j=>supportHit F.supports 2 i 0 j)).testBit (i*s.a+j)=_
    exact relationMask_bit s 2 0 i j (fun i j=>supportHit F.supports 2 i 0 j) hi hj
  · change (relationMask s 1 2 (fun i j=>supportHit F.supports 1 i 2 j)).testBit (j*s.c+i)=_
    exact (relationMask_bit s 1 2 j i (fun j i=>supportHit F.supports 1 j 2 i) hj hi).trans (supportHit_symm F.supports 1 j 2 i)

noncomputable def labelIndex (F:StationFamilies I s) (a:Nat) (x:I):Nat := by
  classical
  exact if h:∃ i:Fin (s.size a),x∈F.supports a i then (Classical.choose h).val else absent

theorem labelIndex_valid (F:StationFamilies I s) (a:Nat) (x:I):
    F.labelIndex a x<s.size a ∨ F.labelIndex a x=absent := by
  unfold labelIndex
  split
  · rename_i h
    exact Or.inl (Classical.choose h).isLt
  · exact Or.inr rfl

theorem labelIndex_eq_iff (F:StationFamilies I s) (a i:Nat) (x:I)
    (ha:a<3) (hi:i<s.size a) (hsize:s.size a≤5):
    F.labelIndex a x=i ↔ x∈F.supports a i := by
  classical
  unfold labelIndex
  split
  · rename_i h
    constructor
    · intro he
      simpa [he] using Classical.choose_spec h
    · intro hx
      by_contra hn
      have hh:=F.disjoint a (Classical.choose h).val i ha (Classical.choose h).isLt hi hn
      exact Finset.disjoint_left.mp hh (Classical.choose_spec h) hx
  · rename_i h
    constructor
    · intro he
      simp [absent] at he
      omega
    · intro hx
      exact False.elim (h ⟨⟨i,hi⟩,hx⟩)

noncomputable def label (F:StationFamilies I s) (x:I):Label :=
  (F.labelIndex 0 x,F.labelIndex 1 x,F.labelIndex 2 x)

theorem labAt_eq (F:StationFamilies I s) (a:Nat) (x:I) (ha:a<3):
    labAt (F.label x) a=F.labelIndex a x := by
  have h:a=0∨a=1∨a=2:=by omega
  rcases h with rfl|rfl|rfl <;> rfl

theorem label_mem (F:StationFamilies I s) (hs:∀a<3,s.size a≤5)
    (a i:Nat) (x:I) (ha:a<3) (hi:i<s.size a):
    labAt (F.label x) a=i ↔ x∈F.supports a i := by
  rw [F.labAt_eq a x ha]
  exact F.labelIndex_eq_iff a i x ha hi (hs a ha)

/-- Label the actual support families and derive the abstract literal
incidence interface used by all row and graph reconstruction lemmas. -/
noncomputable def literal (F:StationFamilies I s) (hs:∀a<3,s.size a≤5):
    LiteralIncidence I s F.graph := by
  classical
  refine ⟨F.label,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x a ha
    rw [F.labAt_eq a x ha]
    exact F.labelIndex_valid a x
  · intro a i ha hi
    have he:Finset.univ.filter (fun x:I=>labAt (F.label x) a=i)=F.supports a i:=by
      ext x
      simp [F.label_mem hs a i x ha hi]
    rw [he]
    exact F.size3 a i ha hi
  · intro a b i j ha hb hab hi hj
    rw [F.graph_edge a b i j ha hb hab hi hj,supportHit_iff]
    simp only [F.label_mem hs a i _ ha hi,F.label_mem hs b j _ hb hj]
  · intro a b i j ha hb hab hi hj x y hxA hxB hyA hyB
    have hx:x∈F.supports a i∩F.supports b j:=Finset.mem_inter.mpr
      ⟨(F.label_mem hs a i x ha hi).mp hxA,(F.label_mem hs b j x hb hj).mp hxB⟩
    have hy:y∈F.supports a i∩F.supports b j:=Finset.mem_inter.mpr
      ⟨(F.label_mem hs a i y ha hi).mp hyA,(F.label_mem hs b j y hb hj).mp hyB⟩
    exact Finset.card_le_one.mp (F.oppositeOne a b i j ha hb hab hi hj) x hx y hy
  · intro i hi j hj k hk hAB hAC hBC
    rw [F.graph_edge 0 1 i j (by decide) (by decide) (by decide) hi hj] at hAB
    rw [F.graph_edge 0 2 i k (by decide) (by decide) (by decide) hi hk] at hAC
    rw [F.graph_edge 1 2 j k (by decide) (by decide) (by decide) hj hk] at hBC
    obtain ⟨x,hxA,hxB,hxC⟩:=F.triangle 0 1 2 i j k (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hi hj hk hAB hAC hBC
    exact ⟨x,(F.label_mem hs 0 i x (by decide) hi).mpr hxA,
      (F.label_mem hs 1 j x (by decide) hj).mpr hxB,(F.label_mem hs 2 k x (by decide) hk).mpr hxC⟩
  · intro ab hab i hi
    have h:ab∈[(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]:=by simpa [orient,axes,pairs] using hab
    obtain ⟨a,b⟩:=ab
    simp at h
    have ha:a<3:=by omega
    have hb:b<3:=by omega
    have hne:a≠b:=by omega
    have he:((vertices s b).filter (fun j=>!(F.graph.edge s a i b j)))=
        (vertices s b).filter (fun j=>!(supportHit F.supports a i b j)):=by
      apply List.filter_congr
      intro j hj
      rw [F.graph_edge a b i j ha hb hne hi (List.mem_range.mp hj)]
    unfold missDegree
    rw [he]
    exact F.miss a b i ha hb hne hi
  · intro a b i i' j k ha hb hab hi hi' hj hk hjk h1 h2 h3 h4
    rw [F.graph_edge a b i j ha hb hab hi hj] at h1
    rw [F.graph_edge a b i k ha hb hab hi hk] at h2
    rw [F.graph_edge a b i' j ha hb hab hi' hj] at h3
    rw [F.graph_edge a b i' k ha hb hab hi' hk] at h4
    exact F.twoMissUnique a b i i' j k ha hb hab hi hi' hj hk hjk h1 h2 h3 h4
  · intro i hi j hj hc hcount
    have hAC:((List.range s.c).filter (fun k=>F.graph.edge s 0 i 2 k))=
        (vertices s 2).filter (fun k=>supportHit F.supports 0 i 2 k):=by
      apply List.filter_congr
      intro k hk
      exact F.graph_edge 0 2 i k (by decide) (by decide) (by decide) hi (List.mem_range.mp hk)
    have hBC:((List.range s.c).filter (fun k=>F.graph.edge s 1 j 2 k))=
        (vertices s 2).filter (fun k=>supportHit F.supports 1 j 2 k):=by
      apply List.filter_congr
      intro k hk
      exact F.graph_edge 1 2 j k (by decide) (by decide) (by decide) hj (List.mem_range.mp hk)
    have hC:((List.range s.c).filter (fun k=>F.graph.edge s 0 i 2 k && F.graph.edge s 1 j 2 k))=
        (vertices s 2).filter (fun k=>supportHit F.supports 0 i 2 k && supportHit F.supports 1 j 2 k):=by
      apply List.filter_congr
      intro k hk
      rw [F.graph_edge 0 2 i k (by decide) (by decide) (by decide) hi (List.mem_range.mp hk),
          F.graph_edge 1 2 j k (by decide) (by decide) (by decide) hj (List.mem_range.mp hk)]
    rw [hC] at hc
    unfold hitDegree at hcount
    change ((List.range s.c).filter (fun k=>F.graph.edge s 0 i 2 k)).length=3 ∨
      ((List.range s.c).filter (fun k=>F.graph.edge s 1 j 2 k)).length=3 at hcount
    rw [hAC,hBC] at hcount
    rw [F.graph_edge 0 1 i j (by decide) (by decide) (by decide) hi hj]
    exact F.fullForce 0 1 2 i j (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hi hj hc hcount

end StationFamilies
end M3Graph
