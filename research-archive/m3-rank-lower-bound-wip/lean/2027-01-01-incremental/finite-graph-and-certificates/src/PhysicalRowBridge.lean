import LiteralIncidence
namespace M3Graph
namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}

private theorem length_le_one_of_pair_eq {α:Type*} (L:List α) (hn:L.Nodup)
    (h:∀x∈L,∀y∈L,x=y):L.length≤1 := by
  by_contra hn'
  have h0:0<L.length:=by omega
  have h1:1<L.length:=by omega
  have he:=h L[0] (List.getElem_mem h0) L[1] (List.getElem_mem h1)
  have hc:=hn.eq_of_getElem_eq h0 h1 he
  omega

theorem min_repeat (L:LiteralIncidence I s g) (hc:2≤s.c) (a:Nat)
    (ha:a∈[0,1]) (m:Nat) (he:pop m s.c=s.c-2):
    ((rowMasksFromGraph s g a 2).filter (·==m)).length≤1 := by
  let J:List Nat:=(List.range s.c).filter (fun j=>!(m.testBit j))
  have hJ:J.length=2 := by
    have hh:=pop_miss_partition m s.c
    change pop m s.c+J.length=s.c at hh
    omega
  have h0:0<J.length:=by omega
  have h1:1<J.length:=by omega
  let j:=J[0]'h0
  let k:=J[1]'h1
  have hj0:j∈J:=List.getElem_mem h0
  have hk0:k∈J:=List.getElem_mem h1
  have hj:=List.mem_filter.mp hj0
  have hk:=List.mem_filter.mp hk0
  have hjc:j<s.c:=List.mem_range.mp hj.1
  have hkc:k<s.c:=List.mem_range.mp hk.1
  have hjm:m.testBit j=false:=by simpa using hj.2
  have hkm:m.testBit k=false:=by simpa using hk.2
  have hn:J.Nodup:=List.nodup_range.filter _
  have hjk:j≠k:=by
    intro hz
    have hh:=hn.eq_of_getElem_eq h0 h1 hz
    omega
  let A:=rowMasksFromGraph s g a 2
  let B:=(List.range (s.size a)).filter (fun i=>rowAt A i==m)
  have heq:(A.filter (·==m)).length=B.length := by
    unfold A rowMasksFromGraph B
    rw [List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro i hi
    have hi':i<s.size a:=List.mem_range.mp hi
    simp [A,rowAt,rowMasksFromGraph,vertices,List.getElem?_range hi']
  change (A.filter (·==m)).length≤1
  rw [heq]
  apply length_le_one_of_pair_eq B (List.nodup_range.filter _)
  intro i hi i' hi'
  have hh:=List.mem_filter.mp hi
  have hh':=List.mem_filter.mp hi'
  have hiA:i<s.size a:=List.mem_range.mp hh.1
  have hiA':i'<s.size a:=List.mem_range.mp hh'.1
  have him:rowAt A i=m:=beq_iff_eq.mp hh.2
  have him':rowAt A i'=m:=beq_iff_eq.mp hh'.2
  have hia:a<3:=by simp at ha; omega
  have hab:a≠2:=by simp at ha; omega
  apply L.twoMissUnique a 2 i i' j k hia (by decide) hab hiA hiA' hjc hkc hjk
  · rw [←rowMasks_bit s g a 2 i j hiA hjc]
    change (rowAt A i).testBit j=false
    rw [him,hjm]
  · rw [←rowMasks_bit s g a 2 i k hiA hkc]
    change (rowAt A i).testBit k=false
    rw [him,hkm]
  · rw [←rowMasks_bit s g a 2 i' j hiA' hjc]
    change (rowAt A i').testBit j=false
    rw [him',hjm]
  · rw [←rowMasks_bit s g a 2 i' k hiA' hkc]
    change (rowAt A i').testBit k=false
    rw [him',hkm]

theorem rowPhysicalReady (L:LiteralIncidence I s g) (hc:2≤s.c)
    (hs:(g.labels s).isSome=true):RowPhysicalReady s g := by
  refine ⟨?_,L.miss,?_,L.rowChoiceOK,hs⟩
  · intro ab hab i hi
    have h:ab∈[(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]:=by simpa [orient,axes,pairs] using hab
    simp at h
    rcases h with h|h|h|h|h|h <;> subst ab <;>
      exact L.hit_le_three _ _ i (by decide) (by decide) (by decide) hi
  · intro a ha m hm he
    exact L.min_repeat hc a ha m he

end LiteralIncidence
end M3Graph
