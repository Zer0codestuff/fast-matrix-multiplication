import LabelPartition
import PhysicalRowBridge
namespace M3Graph

theorem mem_axes_iff (a:Nat):a∈axes ↔ a<3 := by
  simp [axes]
  omega

theorem mem_orient_iff (a b:Nat):(a,b)∈orient ↔ a<3 ∧ b<3 ∧ a≠b := by
  simp [orient,List.mem_filter,mem_pairs_iff,mem_axes_iff,beq_iff_eq,and_assoc]

theorem shared_assigned (s:Counts) (l:Label) (h:shared s l=true):assigned s l=true := by
  unfold shared assigned at *
  cases h0:has s 0 l <;> cases h1:has s 1 l <;> cases h2:has s 2 l <;> simp_all

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

theorem singlesPerm (hs:∀a<3,s.size a≤5):
    (singleCompletion s g).Perm L.actualSingleList := by
  have hp:=partition_keys_perm (singletonKeys s) L.actualSingleList
    (singletonKeys_nodup s hs) L.actualSingle_covered
  have he:((singletonKeys s).flatMap (fun k=>L.actualSingleList.filter (·==k)))=
      singleCompletion s g := by
    unfold singletonKeys singletonKeyPairs singleCompletion
    rw [List.flatMap_map,List.flatMap_assoc]
    apply List.flatMap_congr
    intro a ha
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro i hi
    have ha':a<3:=(mem_axes_iff a).mp ha
    have hi':i<s.size a:=List.mem_range.mp hi
    rw [filter_eq_replicate_length,L.singleCount_exact hs a i ha' hi']
  rwa [he] at hp

theorem shared_single_assigned_perm :
    (L.actualSharedList++L.actualSingleList).Perm L.actualAssignedList := by
  classical
  let S:Finset I:=Finset.univ.filter (fun x=>shared s (L.label x)=true)
  let A:Finset I:=Finset.univ.filter (fun x=>assigned s (L.label x)=true)
  let Q:Finset I:=Finset.univ.filter (fun x=>singleLabel s (L.label x)=true)
  have hS:S.toList.Perm (A.toList.filter (fun x=>shared s (L.label x))) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList S) ((Finset.nodup_toList A).filter _)).mpr
    intro x
    simp only [S,A, List.mem_filter,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h=>⟨shared_assigned s (L.label x) h,h⟩,fun h=>h.2⟩
  have hQ:Q.toList.Perm (A.toList.filter (fun x=>!(shared s (L.label x)))) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList Q) ((Finset.nodup_toList A).filter _)).mpr
    intro x
    simp [Q,A,singleLabel]
  have hp:=(hS.append hQ).trans (List.filter_append_perm (fun x=>shared s (L.label x)) A.toList)
  have hpm:=hp.map L.label
  simpa [S,Q,A,actualSharedList,actualSingleList,actualAssignedList,List.map_append] using hpm

theorem completeLabelPerm (hs:∀a<3,s.size a≤5):
    (baseLabels s g++singleCompletion s g).Perm L.actualAssignedList :=
  ((L.basePerm (hs 0 (by decide)) (hs 1 (by decide)) (hs 2 (by decide))).append
    (L.singlesPerm hs)).trans L.shared_single_assigned_perm

theorem triangle_edgeCount_le_one (L:LiteralIncidence I s g) (a b i j:Nat) (ha:a<3) (hb:b<3) (hab:a≠b)
    (hi:i<s.size a) (hj:j<s.size b):
    edgeCount (g.triangleList s) a i b j≤1 := by
  let J:=(g.triangleList s).filter (fun l=>labAt l a==i && labAt l b==j)
  change J.length≤1
  by_contra hn
  have h0:0<J.length:=by omega
  have h1:1<J.length:=by omega
  have hm0:=List.mem_filter.mp (List.getElem_mem (l:=J) h0)
  have hm1:=List.mem_filter.mp (List.getElem_mem (l:=J) h1)
  have hm0':labAt J[0] a=i ∧ labAt J[0] b=j := by simpa using hm0.2
  have hm1':labAt J[1] a=i ∧ labAt J[1] b=j := by simpa using hm1.2
  have he:=L.triangle_pair_unique a b i j ha hb hab hi hj J[0] J[1] hm0.1 hm1.1 hm0'.1 hm0'.2 hm1'.1 hm1'.2
  have hdup: J.Nodup := (triangle_nodup s g).filter _
  have hx:=hdup.eq_of_getElem_eq h0 h1 he
  omega

theorem labels_exact (L:LiteralIncidence I s g) (hs:∀a<3,s.size a≤5) (hcard:Fintype.card I≤21):
    g.labels s=some (baseLabels s g++singleCompletion s g) := by
  have htri:(orient.all fun ij=>(pairs (vertices s ij.1) (vertices s ij.2)).all
      fun ab=>decide (edgeCount (g.triangleList s) ij.1 ab.1 ij.2 ab.2≤1))=true := by
    apply List.all_eq_true.mpr
    intro ij hij
    rcases ij with ⟨a,b⟩
    obtain ⟨ha,hb,hab⟩:=(mem_orient_iff a b).mp hij
    apply List.all_eq_true.mpr
    intro ij hij
    rcases ij with ⟨i,j⟩
    obtain ⟨hi,hj⟩:=(mem_pairs_iff (vertices s a) (vertices s b) i j).mp hij
    exact decide_eq_true (L.triangle_edgeCount_le_one a b i j ha hb hab (List.mem_range.mp hi) (List.mem_range.mp hj))
  have hbase:(axes.all fun a=>(vertices s a).all fun i=>decide (count (baseLabels s g) a i≤3))=true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro i hi
    exact decide_eq_true (L.baseCount_le_three (hs 0 (by decide)) (hs 1 (by decide)) (hs 2 (by decide))
      a i ((mem_axes_iff a).mp ha) (List.mem_range.mp hi))
  have hlen:(baseLabels s g++singleCompletion s g).length≤21 := by
    rw [(L.completeLabelPerm hs).length_eq]
    unfold actualAssignedList
    rw [List.length_map,Finset.length_toList]
    exact (Finset.card_le_univ _).trans hcard
  unfold Graph.labels
  dsimp only
  rw [htri]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(axes.all fun i=>(vertices s i).all fun j=>decide (count (baseLabels s g) i j≤3)) then none else
    if (baseLabels s g++singleCompletion s g).length≤21 then some (baseLabels s g++singleCompletion s g) else none)=_
  rw [hbase]
  simp only [Bool.not_true,Bool.false_eq_true,if_false]
  rw [if_pos hlen]

theorem labels_permutation (hs:∀a<3,s.size a≤5) (hcard:Fintype.card I≤21):
    ∃ B, g.labels s=some B ∧ B.Perm L.actualAssignedList :=
  ⟨_,L.labels_exact hs hcard,L.completeLabelPerm hs⟩

theorem rowPhysicalReady_exact (L:LiteralIncidence I s g) (hs:∀a<3,s.size a≤5) (hc:2≤s.c) (hcard:Fintype.card I≤21):
    RowPhysicalReady s g :=
  L.rowPhysicalReady hc (by rw [L.labels_exact hs hcard]; rfl)

end LiteralIncidence
end M3Graph
