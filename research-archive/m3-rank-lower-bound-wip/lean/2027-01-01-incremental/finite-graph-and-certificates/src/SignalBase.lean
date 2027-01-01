import KeySemantics
import SharedBase
namespace M3Graph

def keyEdges (s:Counts) (g:Graph):EdgeVal Bool :=
  edgeVal Ops.bool s (g.key s).testBit

theorem tri_eval (s:Counts) (g:Graph) (hb:g.bounded s=true) (l:Label)
    (hl:l∈triples s):
    Signal.tri Ops.bool (keyEdges s g) l =
      (g.edge s 0 l.1 1 l.2.1 &&
      (g.edge s 1 l.2.1 2 l.2.2 && g.edge s 2 l.2.2 0 l.1)) := by
  obtain ⟨ha,hb',hc⟩:=(mem_triples_iff s l).mp hl
  change (keyEdges s g 0 l.1 1 l.2.1 &&
    (keyEdges s g 1 l.2.1 2 l.2.2 && keyEdges s g 2 l.2.2 0 l.1))=_
  unfold keyEdges
  rw [keyEdge_eq s g hb 0 l.1 1 l.2.1 (by decide) (by decide) ha hb',
      keyEdge_eq s g hb 1 l.2.1 2 l.2.2 (by decide) (by decide) hb' hc,
      keyEdge_eq s g hb 2 l.2.2 0 l.1 (by decide) (by decide) hc ha]

theorem tri_true_iff (s:Counts) (g:Graph) (hb:g.bounded s=true) (l:Label)
    (hl:l∈triples s):
    Signal.tri Ops.bool (keyEdges s g) l=true ↔ l∈g.triangleList s := by
  rw [tri_eval s g hb l hl]
  simp [Graph.triangleList,hl,Bool.and_eq_true,and_assoc]

theorem triOver_zero (s:Counts) (g:Graph) (hb:g.bounded s=true) (a i b j:Nat):
    Ops.bool.any (Signal.triOver s a i b j) (Signal.tri Ops.bool (keyEdges s g))=false
      ↔ edgeCount (g.triangleList s) a i b j=0 := by
  rw [Ops.any_bool,List.any_eq_false,edgeCount_eq_zero_iff]
  constructor
  · intro h l hl hh
    have htr: l∈triples s:=(List.mem_filter.mp hl).1
    have hl':l∈Signal.triOver s a i b j:=List.mem_filter.mpr ⟨htr,by simp [hh.1,hh.2]⟩
    have ht:Signal.tri Ops.bool (keyEdges s g) l=true:=(tri_true_iff s g hb l htr).mpr hl
    have hh:=h l hl'
    simp [ht] at hh
  · intro h l hl
    have htr: l∈triples s:=(List.mem_filter.mp hl).1
    have hp:labAt l a=i ∧ labAt l b=j:=by simpa using (List.mem_filter.mp hl).2
    by_cases ht:Signal.tri Ops.bool (keyEdges s g) l=true
    · exact False.elim (h l ((tri_true_iff s g hb l htr).mp ht) hp)
    · simpa using ht

theorem baseLive_triple (s:Counts) (g:Graph) (hb:g.bounded s=true) (l:Label)
    (hl:l∈triples s):
    Signal.baseLive Ops.bool s (keyEdges s g) l=true ↔ l∈g.triangleList s := by
  obtain ⟨ha,hb',hc⟩:=(mem_triples_iff s l).mp hl
  have hh:axes.all (fun a=>has s a l)=true:=by
    simp [axes,has,labAt,Counts.size,ha,hb',hc]
  unfold Signal.baseLive
  rw [if_pos hh]
  exact tri_true_iff s g hb l hl

theorem baseLive_pairAB (s:Counts) (g:Graph) (hb:g.bounded s=true) (hs:s.c≤5)
    (i j:Nat) (hi:i<s.a) (hj:j<s.b):
    Signal.baseLive Ops.bool s (keyEdges s g) (i,j,absent)=true ↔ (i,j,absent)∈pairAB s g := by
  have hno:¬absent<s.c:=by simp [absent]; omega
  have hh:axes.all (fun a=>has s a (i,j,absent))=false:=by
    simp [axes,has,labAt,Counts.size,hi,hj,hno]
  unfold Signal.baseLive
  rw [if_neg (by simp [hh])]
  unfold Signal.pairLive
  simp [has,labAt,Counts.size,hi,hj,hno]
  change (keyEdges s g 0 i 1 j && !Ops.bool.any (Signal.triOver s 0 i 1 j)
    (Signal.tri Ops.bool (keyEdges s g)))=true ↔ _
  rw [show keyEdges s g 0 i 1 j=g.edge s 0 i 1 j from keyEdge_eq s g hb 0 i 1 j (by decide) (by decide) hi hj]
  simp only [Bool.and_eq_true,mem_pairAB_iff,hi,hj,true_and]
  rw [←triOver_zero s g hb 0 i 1 j]
  cases Ops.bool.any (Signal.triOver s 0 i 1 j) (Signal.tri Ops.bool (keyEdges s g)) <;> simp

theorem baseLive_pairBC (s:Counts) (g:Graph) (hb:g.bounded s=true) (hs:s.a≤5)
    (i j:Nat) (hi:i<s.b) (hj:j<s.c):
    Signal.baseLive Ops.bool s (keyEdges s g) (absent,i,j)=true ↔ (absent,i,j)∈pairBC s g := by
  have hno:¬absent<s.a:=by simp [absent]; omega
  have hh:axes.all (fun a=>has s a (absent,i,j))=false:=by
    simp [axes,has,labAt,Counts.size,hi,hj,hno]
  unfold Signal.baseLive
  rw [if_neg (by simp [hh])]
  unfold Signal.pairLive
  simp [has,labAt,Counts.size,hi,hj,hno]
  change (keyEdges s g 1 i 2 j && !Ops.bool.any (Signal.triOver s 1 i 2 j)
    (Signal.tri Ops.bool (keyEdges s g)))=true ↔ _
  rw [show keyEdges s g 1 i 2 j=g.edge s 1 i 2 j from keyEdge_eq s g hb 1 i 2 j (by decide) (by decide) hi hj]
  simp only [Bool.and_eq_true,mem_pairBC_iff,hi,hj,true_and]
  rw [←triOver_zero s g hb 1 i 2 j]
  cases Ops.bool.any (Signal.triOver s 1 i 2 j) (Signal.tri Ops.bool (keyEdges s g)) <;> simp

theorem baseLive_pairCA (s:Counts) (g:Graph) (hb:g.bounded s=true) (hs:s.b≤5)
    (i j:Nat) (hi:i<s.c) (hj:j<s.a):
    Signal.baseLive Ops.bool s (keyEdges s g) (j,absent,i)=true ↔ (j,absent,i)∈pairCA s g := by
  have hno:¬absent<s.b:=by simp [absent]; omega
  have hh:axes.all (fun a=>has s a (j,absent,i))=false:=by
    simp [axes,has,labAt,Counts.size,hi,hj,hno]
  unfold Signal.baseLive
  rw [if_neg (by simp [hh])]
  unfold Signal.pairLive
  simp [has,labAt,Counts.size,hi,hj,hno]
  change (keyEdges s g 0 j 2 i && !Ops.bool.any (Signal.triOver s 0 j 2 i)
    (Signal.tri Ops.bool (keyEdges s g)))=true ↔ _
  rw [show keyEdges s g 0 j 2 i=g.edge s 0 j 2 i from keyEdge_eq s g hb 0 j 2 i (by decide) (by decide) hj hi]
  have he:edgeCount (g.triangleList s) 0 j 2 i=edgeCount (g.triangleList s) 2 i 0 j:=by
    unfold edgeCount
    congr 1
    apply List.filter_congr
    intro l hl
    exact Bool.and_comm _ _
  rw [Graph.edge_symm s g 0 j 2 i]
  simp only [Bool.and_eq_true,mem_pairCA_iff,hi,hj,true_and]
  rw [←he,←triOver_zero s g hb 0 j 2 i]
  cases Ops.bool.any (Signal.triOver s 0 j 2 i) (Signal.tri Ops.bool (keyEdges s g)) <;> simp

/-- Every base slot is live exactly when it is a literal shared graph
label. The ordered lists agree, not merely their cardinalities. -/
theorem live_base_eq (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (hs:∀a<3,s.size a≤5):
    (baseSlots s).filter (Signal.baseLive Ops.bool s (keyEdges s g))=baseLabels s g := by
  have ht:(triples s).filter (Signal.baseLive Ops.bool s (keyEdges s g))=g.triangleList s := by
    unfold Graph.triangleList
    apply List.filter_congr
    intro l hl
    apply Bool.eq_iff_iff.mpr
    rw [baseLive_triple s g hb l hl]
    simp [Graph.triangleList,hl]
  have hAB:(((pairs (vertices s 0) (vertices s 1)).map (fun ij:Nat×Nat=>(ij.1,ij.2,absent))).filter
      (Signal.baseLive Ops.bool s (keyEdges s g)))=pairAB s g := by
    unfold pairAB
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro ij hij
    have hh:=(mem_pairs_iff (vertices s 0) (vertices s 1) ij.1 ij.2).mp hij
    have hi:ij.1<s.a:=List.mem_range.mp hh.1
    have hj:ij.2<s.b:=List.mem_range.mp hh.2
    apply Bool.eq_iff_iff.mpr
    change Signal.baseLive Ops.bool s (keyEdges s g) (ij.1,ij.2,absent)=true ↔ _
    rw [baseLive_pairAB s g hb (hs 2 (by decide)) _ _ hi hj,mem_pairAB_iff]
    simp [hi,hj,Bool.and_eq_true,beq_iff_eq]
  have hBC:(((pairs (vertices s 1) (vertices s 2)).map (fun ij:Nat×Nat=>(absent,ij.1,ij.2))).filter
      (Signal.baseLive Ops.bool s (keyEdges s g)))=pairBC s g := by
    unfold pairBC
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro ij hij
    have hh:=(mem_pairs_iff (vertices s 1) (vertices s 2) ij.1 ij.2).mp hij
    have hi:ij.1<s.b:=List.mem_range.mp hh.1
    have hj:ij.2<s.c:=List.mem_range.mp hh.2
    apply Bool.eq_iff_iff.mpr
    change Signal.baseLive Ops.bool s (keyEdges s g) (absent,ij.1,ij.2)=true ↔ _
    rw [baseLive_pairBC s g hb (hs 0 (by decide)) _ _ hi hj,mem_pairBC_iff]
    simp [hi,hj,Bool.and_eq_true,beq_iff_eq]
  have hCA:(((pairs (vertices s 2) (vertices s 0)).map (fun ij:Nat×Nat=>(ij.2,absent,ij.1))).filter
      (Signal.baseLive Ops.bool s (keyEdges s g)))=pairCA s g := by
    unfold pairCA
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro ij hij
    have hh:=(mem_pairs_iff (vertices s 2) (vertices s 0) ij.1 ij.2).mp hij
    have hi:ij.1<s.c:=List.mem_range.mp hh.1
    have hj:ij.2<s.a:=List.mem_range.mp hh.2
    apply Bool.eq_iff_iff.mpr
    change Signal.baseLive Ops.bool s (keyEdges s g) (ij.2,absent,ij.1)=true ↔ _
    rw [baseLive_pairCA s g hb (hs 1 (by decide)) _ _ hi hj,mem_pairCA_iff]
    simp [hi,hj,Bool.and_eq_true,beq_iff_eq]
  unfold baseSlots pairSlots baseLabels
  rw [pairLabels_split]
  simp only [List.filter_append,ht,hAB,hBC,hCA]

end M3Graph
