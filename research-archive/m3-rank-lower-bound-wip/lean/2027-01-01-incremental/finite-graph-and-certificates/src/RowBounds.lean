import NormalizedCoverage
import RowActual
import Mathlib.Data.List.Basic
namespace M3Graph

def hitDegree (s:Counts) (g:Graph) (a i b:Nat):Nat :=
  ((vertices s b).filter (fun j=>g.edge s a i b j)).length
def missDegree (s:Counts) (g:Graph) (a i b:Nat):Nat :=
  ((vertices s b).filter (fun j=>!(g.edge s a i b j))).length

theorem hit_miss_degree (s:Counts) (g:Graph) (a i b:Nat):
    hitDegree s g a i b+missDegree s g a i b=s.size b := by
  simpa [hitDegree,missDegree,vertices] using
    (List.length_eq_length_filter_add (l:=vertices s b) (fun j=>g.edge s a i b j)).symm

theorem rowMask_pop (s:Counts) (g:Graph) (a i b:Nat) (hi:i<s.size a):
    pop (rowAt (rowMasksFromGraph s g a b) i) (s.size b)=hitDegree s g a i b := by
  unfold pop hitDegree vertices
  congr 1
  apply List.filter_congr
  intro j hj
  exact rowMasks_bit s g a b i j hi (List.mem_range.mp hj)

theorem rowMask_hit_mem (s:Counts) (g:Graph) (a b:Nat)
    (hHit:∀i<s.size a,hitDegree s g a i b≤3)
    (hMiss:∀i<s.size a,missDegree s g a i b≤2):
    ∀ m∈rowMasksFromGraph s g a b,m∈hitMasks (s.size b) := by
  intro m hm
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hm
  have hil:i<s.size a := by simpa [rowMasks_length] using hi
  rw [←he,←rowAt_eq_getElem _ i hi]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (rowMasks_bound s g a b i hil),decide_eq_true ?_⟩
  rw [rowMask_pop s g a i b hil]
  have h:=hit_miss_degree s g a i b
  have h1:=hHit i hil
  have h2:=hMiss i hil
  omega

theorem colMiss_rowMasks (s:Counts) (g:Graph) (a b j:Nat) (hj:j<s.size b):
    ((rowMasksFromGraph s g a b).filter (fun m=>!(m.testBit j))).length=
      missDegree s g b j a := by
  unfold rowMasksFromGraph missDegree
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have hi':i<s.size a:=List.mem_range.mp hi
  have hb:((vertices s b).map (fun k=>g.edge s a i b k))[j]?=
      some (g.edge s a i b j) := by simp [vertices,List.getElem?_range hj]
  change Bool.not ((packBools ((vertices s b).map (fun k=>g.edge s a i b k))).testBit j)=_
  rw [packed_bools_bit,hb]
  simp [Graph.edge_symm s g a i b j]

private theorem filter_len_mono {α:Type*} (L:List α) (p q:α→Bool)
    (h:∀ x∈L,p x=true→q x=true): (L.filter p).length≤(L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hh:=ih (fun y hy=>h y (by simp [hy]))
    by_cases hp:p x=true
    · have hq:=h x (by simp) hp
      simp [hp,hq,hh]
    · have hp':p x=false:=by simpa using hp
      cases hq:q x <;> simp [hp',hq] <;> omega

theorem hitMasks_pop_bounds {c m:Nat} (hm:m∈hitMasks c):
    c-2≤pop m c ∧ pop m c≤3 :=
  of_decide_eq_true (List.mem_filter.mp hm).2

theorem pop_miss_partition (m c:Nat):
    pop m c+((List.range c).filter (fun j=>!(m.testBit j))).length=c := by
  simpa [pop] using (List.length_eq_length_filter_add (l:=List.range c) m.testBit).symm

theorem rowsOK_from_misses (L:List Nat) (c:Nat) (hc:4≤c)
    (hh:∀m∈L,m∈hitMasks c)
    (hcol:∀j<c,((L.filter (fun m=>!(m.testBit j))).length≤2))
    (hmin:∀m∈L,pop m c=c-2→((L.filter (·==m)).length≤1)) :
    rowsOK c L=true := by
  unfold rowsOK
  simp only [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro j hj
    exact decide_eq_true (hcol j (List.mem_range.mp hj))
  · apply List.all_eq_true.mpr
    intro m hm
    apply decide_eq_true
    by_cases he:pop m c=c-2
    · simpa [he] using hmin m hm he
    · simp [he]
      have hpop:pop m c≤3:=(hitMasks_pop_bounds (hh m hm)).2
      have hpart:=pop_miss_partition m c
      have hn:((List.range c).filter (fun j=>!(m.testBit j))).length≠0:=by omega
      have hpos:0<((List.range c).filter (fun j=>!(m.testBit j))).length := by omega
      let j:=((List.range c).filter (fun j=>!(m.testBit j)))[0]'hpos
      have hj:j∈(List.range c).filter (fun j=>!(m.testBit j)):=List.getElem_mem hpos
      have hj' := List.mem_filter.mp hj
      have hmj:m.testBit j=false:=by simpa using hj'.2
      have hle:=filter_len_mono L (·==m) (fun x=>!(x.testBit j)) (fun x _ hx=>by
        have hxm:x=m:=beq_iff_eq.mp hx
        simp [hxm,hmj])
      exact hle.trans (hcol j (List.mem_range.mp hj'.1))

theorem degreesOK_of_miss (s:Counts) (g:Graph)
    (h:∀ab∈orient,∀i<s.size ab.1,missDegree s g ab.1 i ab.2≤2):
    degreesOK s g=true := by
  unfold degreesOK
  apply List.all_eq_true.mpr
  intro ab hab
  apply List.all_eq_true.mpr
  intro i hi
  exact decide_eq_true (h ab hab i (List.mem_range.mp hi))

/-- Row incidence inputs: purely explicit hit/miss and repeated-two-miss
bounds, station-row validity (derived by ActualRow.rowChoiceOK), and
literal shape validity. These are geometric obligations, not a census. -/
structure RowPhysicalReady (s:Counts) (g:Graph) : Prop where
  hit : ∀ab∈orient,∀i<s.size ab.1,hitDegree s g ab.1 i ab.2≤3
  miss : ∀ab∈orient,∀i<s.size ab.1,missDegree s g ab.1 i ab.2≤2
  minRepeat : ∀a∈[0,1],∀m∈rowMasksFromGraph s g a 2,
    pop m s.c=s.c-2→((rowMasksFromGraph s g a 2).filter (·==m)).length≤1
  row : ∀i<s.a, rowChoiceOK s.c (rowAt (rowMasksFromGraph s g 0 2) i)
      (rowMasksFromGraph s g 1 2) (rowAt (rowMasksFromGraph s g 0 1) i)=true
  shape : (g.labels s).isSome=true

theorem RowPhysicalReady.hitRowsA {s:Counts} {g:Graph} (h:RowPhysicalReady s g) :
    ∀m∈rowMasksFromGraph s g 0 2,m∈hitMasks s.c := by
  apply rowMask_hit_mem s g 0 2
  · exact h.hit (0,2) (by decide)
  · exact h.miss (0,2) (by decide)

theorem RowPhysicalReady.hitRowsB {s:Counts} {g:Graph} (h:RowPhysicalReady s g) :
    ∀m∈rowMasksFromGraph s g 1 2,m∈hitMasks s.c := by
  apply rowMask_hit_mem s g 1 2
  · exact h.hit (1,2) (by decide)
  · exact h.miss (1,2) (by decide)

theorem RowPhysicalReady.rowsA {s:Counts} {g:Graph} (h:RowPhysicalReady s g) (hc:4≤s.c):
    rowsOK s.c (rowMasksFromGraph s g 0 2)=true := by
  apply rowsOK_from_misses _ _ hc h.hitRowsA
  · intro j hj
    rw [colMiss_rowMasks s g 0 2 j hj]
    exact h.miss (2,0) (by decide) j hj
  · exact h.minRepeat 0 (by decide)

theorem RowPhysicalReady.rowsB {s:Counts} {g:Graph} (h:RowPhysicalReady s g) (hc:4≤s.c):
    rowsOK s.c (rowMasksFromGraph s g 1 2)=true := by
  apply rowsOK_from_misses _ _ hc h.hitRowsB
  · intro j hj
    rw [colMiss_rowMasks s g 1 2 j hj]
    exact h.miss (2,1) (by decide) j hj
  · exact h.minRepeat 1 (by decide)

theorem highRowReady_of_physical (s:Counts) (g:Graph) (hc:4≤s.c)
    (h:RowPhysicalReady s g) (hor:∀j∈g.orbit s,RowPhysicalReady s j) : HighRowReady s g := by
  refine ⟨h.hitRowsA,h.rowsA hc,?_⟩
  intro j hj
  let r:=hor j hj
  exact ⟨r.hitRowsB,r.rowsB hc,degreesOK_of_miss s j r.miss,r.shape,r.row⟩

theorem cubeRowReady_of_physical (g:Graph)
    (h:RowPhysicalReady ns333 g) (hor:∀j∈g.orbit ns333,RowPhysicalReady ns333 j):
    CubeRowReady g := by
  have rowA (g:Graph) (r:RowPhysicalReady ns333 g):
      rows3OK (rowMasksFromGraph ns333 g 0 2)=true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hj':j<3:=List.mem_range.mp hj
    apply decide_eq_true
    rw [colMiss_rowMasks ns333 g 0 2 j hj']
    exact r.miss (2,0) (by decide) j hj'
  have rowB (g:Graph) (r:RowPhysicalReady ns333 g):
      rows3OK (rowMasksFromGraph ns333 g 1 2)=true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hj':j<3:=List.mem_range.mp hj
    apply decide_eq_true
    rw [colMiss_rowMasks ns333 g 1 2 j hj']
    exact r.miss (2,1) (by decide) j hj'
  refine ⟨h.hitRowsA,rowA g h,?_⟩
  intro j hj
  let r:=hor j hj
  exact ⟨r.hitRowsB,rowB j r,degreesOK_of_miss ns333 j r.miss,r.shape,r.row⟩

end M3Graph
