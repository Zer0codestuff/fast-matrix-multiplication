import AxisTransfer
import FamilyOrbit
namespace M3Graph

def pairEntry (n v i j:Nat):Bool:=v.testBit (i*n+j)
def pairSmallOK (m n v:Nat):Bool:=
  ((List.range m).all fun i=>decide (((List.range n).filter (fun j=>!(pairEntry n v i j))).length≤2)) &&
  (((List.range n).all fun j=>decide (((List.range m).filter (fun i=>!(pairEntry n v i j))).length≤2)) &&
  ((choose2 (List.range m)).all fun ii=>(choose2 (List.range n)).all fun jj=>
    pairEntry n v ii.1 jj.1 || pairEntry n v ii.1 jj.2 || pairEntry n v ii.2 jj.1 || pairEntry n v ii.2 jj.2))
def pairMatch (m n v:Nat):Bool:=
  (Signal.matchLists (List.range m) (List.range n) (m+n-3)).any fun p=>p.all fun ij=>pairEntry n v ij.1 ij.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairSmallCover22: (List.range 16).all (fun v=> !(pairSmallOK 2 2 v) || pairMatch 2 2 v)=true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairSmallCover23: (List.range 64).all (fun v=> !(pairSmallOK 2 3 v) || pairMatch 2 3 v)=true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairSmallCover32: (List.range 64).all (fun v=> !(pairSmallOK 3 2 v) || pairMatch 3 2 v)=true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairSmallCover33: (List.range 512).all (fun v=> !(pairSmallOK 3 3 v) || pairMatch 3 3 v)=true := by decide

theorem pairSmallCover (m n v:Nat) (hm:2≤m) (hm':m≤3) (hn:2≤n) (hn':n≤3)
    (hv:v<2^(m*n)) (h:pairSmallOK m n v=true):pairMatch m n v=true:=by
  have hh:m=2∨m=3:=by omega
  have hh':n=2∨n=3:=by omega
  have he: (List.range (2^(m*n))).all (fun q=> !(pairSmallOK m n q) || pairMatch m n q)=true:=by
    rcases hh with rfl|rfl <;> rcases hh' with rfl|rfl
    · exact pairSmallCover22
    · exact pairSmallCover23
    · exact pairSmallCover32
    · exact pairSmallCover33
  have hq:=List.all_eq_true.mp he v (List.mem_range.mpr hv)
  simpa [h] using hq

/-- Entries in enumerated matchings stay in the supplied lists. -/
theorem matchLists_entries (R C:List Nat) (k:Nat) (L:List (Nat×Nat))
    (hL:L∈Signal.matchLists R C k):∀ij∈L,ij.1∈R∧ij.2∈C:=by
  induction k generalizing R C L with
  | zero=>simp [Signal.matchLists] at hL;subst L;simp
  | succ k ih=>
    simp only [Signal.matchLists,List.mem_flatMap,List.mem_map] at hL
    obtain ⟨i,hi,j,hj,M,hM,rfl⟩:=hL
    intro ij hij
    rcases List.mem_cons.mp hij with rfl|hMij
    · exact ⟨hi,hj⟩
    · have h:=ih (R.erase i) (C.erase j) M hM ij hMij
      exact ⟨List.mem_of_mem_erase h.1,List.mem_of_mem_erase h.2⟩

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}

theorem pairMask_good (F:StationFamilies I s) (a b:Nat) (ha:a<3) (hb:b<3) (hab:a≠b)
    (hs:∀a<3,s.size a≤5):
    pairSmallOK (s.size a) (s.size b) (relationMask s a b (fun i j=>F.graph.edge s a i b j))=true:=by
  let v:=relationMask s a b (fun i j=>F.graph.edge s a i b j)
  have he (i j:Nat) (hi:i<s.size a) (hj:j<s.size b):pairEntry (s.size b) v i j=F.graph.edge s a i b j:=
    relationMask_bit s a b i j _ hi hj
  unfold pairSmallOK
  simp only [Bool.and_eq_true]
  refine ⟨?_,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro i hi
    apply decide_eq_true
    have hfilter:((List.range (s.size b)).filter (fun j=>!(pairEntry (s.size b) v i j)))=
        (vertices s b).filter (fun j=>!(F.graph.edge s a i b j)):=by
      apply List.filter_congr
      intro j hj
      rw [he i j (List.mem_range.mp hi) (List.mem_range.mp hj)]
    rw [hfilter]
    exact (F.literal hs).miss (a,b) ((mem_orient_iff a b).mpr ⟨ha,hb,hab⟩) i (List.mem_range.mp hi)
  · apply List.all_eq_true.mpr
    intro j hj
    apply decide_eq_true
    have hfilter:((List.range (s.size a)).filter (fun i=>!(pairEntry (s.size b) v i j)))=
        (vertices s a).filter (fun i=>!(F.graph.edge s b j a i)):=by
      apply List.filter_congr
      intro i hi
      rw [he i j (List.mem_range.mp hi) (List.mem_range.mp hj),Graph.edge_symm]
    rw [hfilter]
    exact (F.literal hs).miss (b,a) ((mem_orient_iff b a).mpr ⟨hb,ha,hab.symm⟩) j (List.mem_range.mp hj)
  · apply List.all_eq_true.mpr
    intro ii hii
    apply List.all_eq_true.mpr
    intro jj hjj
    obtain ⟨hi1,hi2,hi⟩:=(mem_choose2_iff (List.range (s.size a)) ii.1 ii.2).mp hii
    obtain ⟨hj1,hj2,hj⟩:=(mem_choose2_iff (List.range (s.size b)) jj.1 jj.2).mp hjj
    have hi1':=List.mem_range.mp hi1;have hi2':=List.mem_range.mp hi2
    have hj1':=List.mem_range.mp hj1;have hj2':=List.mem_range.mp hj2
    rw [he _ _ hi1' hj1',he _ _ hi1' hj2',he _ _ hi2' hj1',he _ _ hi2' hj2']
    by_contra hn
    have hn': F.graph.edge s a ii.1 b jj.1=false ∧ F.graph.edge s a ii.1 b jj.2=false ∧
      F.graph.edge s a ii.2 b jj.1=false ∧ F.graph.edge s a ii.2 b jj.2=false:=by
      cases h1:F.graph.edge s a ii.1 b jj.1 <;>cases h2:F.graph.edge s a ii.1 b jj.2 <;>
        cases h3:F.graph.edge s a ii.2 b jj.1 <;>cases h4:F.graph.edge s a ii.2 b jj.2 <;> simp_all
    exact (Nat.ne_of_lt hi) ((F.literal hs).twoMissUnique a b ii.1 ii.2 jj.1 jj.2 ha hb hab hi1' hi2' hj1' hj2'
      (Nat.ne_of_lt hj) hn'.1 hn'.2.1 hn'.2.2.1 hn'.2.2.2)

theorem matchOK_small (F:StationFamilies I s) (hlo:∀a<3,2≤s.size a) (hhi:∀a<3,s.size a≤3):
    Signal.matchOK Ops.bool s (keyEdges s F.graph)=true:=by
  have hs:∀a<3,s.size a≤5:=fun a ha=>(hhi a ha).trans (by decide)
  unfold Signal.matchOK
  rw [Ops.all_bool]
  apply List.all_eq_true.mpr
  intro ab hab
  have hor:ab∈orient:=by simp [orient,axes,pairs] at *;tauto
  obtain ⟨ha,hb,hab'⟩:=(mem_orient_iff ab.1 ab.2).mp hor
  let v:=relationMask s ab.1 ab.2 (fun i j=>F.graph.edge s ab.1 i ab.2 j)
  have he:=pairSmallCover _ _ v (hlo _ ha) (hhi _ ha) (hlo _ hb) (hhi _ hb)
    (relationMask_bound s ab.1 ab.2 _) (F.pairMask_good ab.1 ab.2 ha hb hab' hs)
  unfold pairMatch at he
  obtain ⟨M,hM,hMgood⟩:=List.any_eq_true.mp he
  rw [Ops.any_bool]
  apply List.any_eq_true.mpr
  refine ⟨M,hM,?_⟩
  rw [Ops.all_bool]
  apply List.all_eq_true.mpr
  intro ij hij
  have hvalid:=matchLists_entries _ _ _ M hM ij hij
  have hi:=List.mem_range.mp hvalid.1;have hj:=List.mem_range.mp hvalid.2
  unfold keyEdges
  rw [keyEdge_eq s F.graph F.graph_bounded ab.1 ij.1 ab.2 ij.2 ha hb hi hj]
  have hq:=List.all_eq_true.mp hMgood ij hij
  rw [show pairEntry (s.size ab.2) v ij.1 ij.2=F.graph.edge s ab.1 ij.1 ab.2 ij.2 from relationMask_bit s ab.1 ab.2 _ _ _ hi hj] at hq
  exact hq

end StationFamilies
end M3Graph
