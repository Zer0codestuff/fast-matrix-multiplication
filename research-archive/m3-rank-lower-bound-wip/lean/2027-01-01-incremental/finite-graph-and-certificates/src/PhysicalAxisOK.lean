import PhysicalAnnCapacity
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

noncomputable def annIndices (fr:AnnPhysicalFrame (K:=K) F k d) (x:I):List Nat:=(vertices s d).filter (annTest s F.graph (F.label x) k d)

theorem annIndex_valid (x:I) (j:Nat) (hj:j∈fr.annIndices x):j<s.size d:=
  List.mem_range.mp (List.mem_filter.mp hj).1

theorem annIndex_test (x:I) (j:Nat) (hj:j∈fr.annIndices x):annTest s F.graph (F.label x) k d j=true:=
  (List.mem_filter.mp hj).2

theorem annIndex_nodup (x:I):(fr.annIndices x).Nodup:=List.nodup_range.filter _

theorem ann_count_le_two (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (x:I):
    (fr.annIndices x).length≤2:=by
  by_contra hn
  let J:=fr.annIndices x
  have h3:3≤J.length:=by change 3≤(fr.annIndices x).length;omega
  let e:Fin 3→Fin (s.size d):=fun u=>⟨J[u.val]'(by omega),fr.annIndex_valid x _ (List.getElem_mem (by omega))⟩
  have he:Function.Injective e:=by
    intro u v huv
    apply Fin.ext
    exact (fr.annIndex_nodup x).eq_of_getElem_eq (show u.val<J.length by omega) (show v.val<J.length by omega) (congrArg Fin.val huv)
  exact fr.no_three_ann hI hs x e he (fun j=>fr.annIndex_test x _ (List.getElem_mem (by omega)))

theorem mismatch_if_two (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (x:I)
    (hk:has s k (F.label x)=false) (h2:(fr.annIndices x).length=2) (i:Fin (s.size k)):
    Signal.annEq Ops.bool s (keyEdges s F.graph) (F.label x) k d i=false:=by
  by_contra hn
  have ht:Signal.annEq Ops.bool s (keyEdges s F.graph) (F.label x) k d i=true:=by simpa using hn
  let J:=fr.annIndices x
  have hj0:0<J.length:=by change 0<(fr.annIndices x).length;omega
  have hj1:1<J.length:=by change 1<(fr.annIndices x).length;omega
  have hm0:J[0]∈fr.annIndices x:=List.getElem_mem hj0
  have hm1:J[1]∈fr.annIndices x:=List.getElem_mem hj1
  let j:Fin (s.size d):=⟨J[0],fr.annIndex_valid x _ hm0⟩
  let j':Fin (s.size d):=⟨J[1],fr.annIndex_valid x _ hm1⟩
  have hne:j≠j':=by
    intro he
    have hh:=(fr.annIndex_nodup x).eq_of_getElem_eq hj0 hj1 (congrArg Fin.val he)
    omega
  have hx:x∉F.supports k i:=by
    intro hm
    have he:labAt (F.label x) k=i:=(F.label_mem hs k i x fr.hk i.isLt).mpr hm
    unfold has at hk
    rw [he] at hk
    simp [i.isLt] at hk
  have h1:=fr.annIndex_test x _ hm0
  have h1':=fr.annIndex_test x _ hm1
  unfold Signal.annEq at ht
  rw [Ops.all_bool] at ht
  have hget (u:Fin (s.size d)) (hu:annTest s F.graph (F.label x) k d u=true):keyEdges s F.graph k i d u=false:=by
    have hh:=List.all_eq_true.mp ht u (List.mem_range.mpr u.isLt)
    change Ops.bool.eq (Signal.ann Ops.bool s (keyEdges s F.graph) (F.label x) k d u) (!(keyEdges s F.graph k i d u))=true at hh
    change annTest s F.graph (F.label x) k d u=true at hu
    rw [show Signal.ann Ops.bool s (keyEdges s F.graph) (F.label x) k d u=true from hu] at hh
    cases he:keyEdges s F.graph k i d u <;> simp_all [Ops.eq,Ops.bool]
  exact fr.no_ann_outside_station hI hs x i j j' hne hx h1 h1' (hget j h1) (hget j' h1')

theorem slotAnnOK_actual (fr:AnnPhysicalFrame (K:=K) F k d) (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (x:I):
    Signal.slotAnnOK Ops.bool s (keyEdges s F.graph) (F.label x) k d=true:=by
  classical
  unfold Signal.slotAnnOK
  change (Ops.bool.le 2 (vertices s d) _ && (_ && _))=true
  simp only [Bool.and_eq_true]
  refine ⟨?_,?_,?_⟩
  · rw [Ops.le_bool]
    exact decide_eq_true (fr.ann_count_le_two hI hs x)
  · by_cases h:has s d (F.label x)=true
    · have hJ:labAt (F.label x) d<s.size d:=of_decide_eq_true h
      let j:Fin (s.size d):=⟨labAt (F.label x) d,hJ⟩
      have hz:=fr.d_no_ann hs x j ((F.label_mem hs d j x fr.hd hJ).mp rfl)
      simp only [h,ite_true]
      change !(annTest s F.graph (F.label x) k d j)=true
      rw [hz];rfl
    · simp [h,Ops.bool]
  · by_cases h:has s k (F.label x)=true
    · rw [if_pos h]
      rw [Ops.all_bool]
      apply List.all_eq_true.mpr
      intro j hj
      change (!(annTest s F.graph (F.label x) k d j) || !(keyEdges s F.graph k (labAt (F.label x) k) d j))=true
      by_cases ht:annTest s F.graph (F.label x) k d j=true
      · have hi:labAt (F.label x) k<s.size k:=of_decide_eq_true h
        let i:Fin (s.size k):=⟨labAt (F.label x) k,hi⟩
        let jj:Fin (s.size d):=⟨j,List.mem_range.mp hj⟩
        have hz:=fr.k_ann_miss hs x i jj ((F.label_mem hs k i x fr.hk hi).mp rfl) ht
        simpa [ht,i,jj] using hz
      · have ht':annTest s F.graph (F.label x) k d j=false:=by simpa using ht
        simp [ht']
    · rw [if_neg h]
      have hf:has s k (F.label x)=false:=by simpa using h
      unfold Ops.implies
      change (!(Ops.bool.exactly 2 (vertices s d) _) || Ops.bool.all (vertices s k) _)=true
      rw [Ops.exactly_bool]
      change (!(decide ((fr.annIndices x).length=2)) || Ops.bool.all (vertices s k) _)=true
      by_cases h2:(fr.annIndices x).length=2
      · simp only [h2,decide_true,Bool.not_true,Bool.false_or,Ops.all_bool]
        apply List.all_eq_true.mpr
        intro i hi
        change !(Signal.annEq Ops.bool s (keyEdges s F.graph) (F.label x) k d i)=true
        rw [fr.mismatch_if_two hI hs x hf h2 ⟨i,List.mem_range.mp hi⟩]
        rfl
      · simp [h2]

end AnnPhysicalFrame
end M3Graph
