import RowBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
namespace M3Graph

/-- This data is supplied by the actual physical atom families: each tape
label has at most one station index in each orientation. Pairwise
intersection uniqueness, triangle reciprocity, miss capacity, and the
full-station forced-edge rule are explicit geometric obligations. -/
structure LiteralIncidence (I:Type*) [Fintype I] [DecidableEq I] (s:Counts) (g:Graph) where
  label : I→Label
  valid : ∀x a, a<3→labAt (label x) a<s.size a ∨ labAt (label x) a=absent
  station3 : ∀a i,a<3→i<s.size a→
    (Finset.univ.filter (fun x:I=>labAt (label x) a=i)).card=3
  edge : ∀a b i j,a<3→b<3→a≠b→i<s.size a→j<s.size b→
    (g.edge s a i b j=true ↔ ∃x,labAt (label x) a=i ∧ labAt (label x) b=j)
  pairUnique : ∀a b i j,a<3→b<3→a≠b→i<s.size a→j<s.size b→
    ∀x y,labAt (label x) a=i→labAt (label x) b=j→
      labAt (label y) a=i→labAt (label y) b=j→x=y
  triangle : ∀i<s.a,∀j<s.b,∀k<s.c,
    g.edge s 0 i 1 j=true→g.edge s 0 i 2 k=true→g.edge s 1 j 2 k=true→
      ∃x,labAt (label x) 0=i ∧ labAt (label x) 1=j ∧ labAt (label x) 2=k
  miss : ∀ab∈orient,∀i<s.size ab.1,missDegree s g ab.1 i ab.2≤2
  twoMissUnique : ∀a b i i' j k,a<3→b<3→a≠b→
    i<s.size a→i'<s.size a→j<s.size b→k<s.size b→j≠k→
    g.edge s a i b j=false→g.edge s a i b k=false→
    g.edge s a i' b j=false→g.edge s a i' b k=false→i=i'
  fullForce : ∀i<s.a,∀j<s.b,
    ((List.range s.c).filter (fun k=>g.edge s 0 i 2 k && g.edge s 1 j 2 k)).length=1→
    (hitDegree s g 0 i 2=3 ∨ hitDegree s g 1 j 2=3)→g.edge s 0 i 1 j=true

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}

def station (L:LiteralIncidence I s g) (a i:Nat) : Finset I :=
  Finset.univ.filter (fun x=>labAt (L.label x) a=i)

theorem mem_station (L:LiteralIncidence I s g) (a i:Nat) (x:I):
    x∈L.station a i ↔ labAt (L.label x) a=i := by simp [station]

theorem hit_le_three (L:LiteralIncidence I s g) (a b i:Nat)
    (ha:a<3) (hb:b<3) (hab:a≠b) (hi:i<s.size a) :
    hitDegree s g a i b≤3 := by
  classical
  let J := (vertices s b).filter (fun j=>g.edge s a i b j)
  let G := L.station a i
  have hG:G.card=3:=L.station3 a i ha hi
  have hJ (q:Fin J.length):∃x, x∈G ∧ labAt (L.label x) b=J.get q := by
    have hh:=List.mem_filter.mp (List.get_mem J q)
    obtain ⟨x,hx,hy⟩:=(L.edge a b i (J.get q) ha hb hab hi (List.mem_range.mp hh.1)).mp hh.2
    exact ⟨x,(L.mem_station a i x).mpr hx,hy⟩
  let f:Fin J.length→{x // x∈G}:=fun q=>⟨Classical.choose (hJ q),(Classical.choose_spec (hJ q)).1⟩
  have hn:J.Nodup:=List.nodup_range.filter _
  have hf:Function.Injective f:=by
    intro q r hqr
    have he:((f q):I)=((f r):I):=congrArg Subtype.val hqr
    apply hn.injective_get
    have hq:labAt (L.label ((f q):I)) b=J.get q:=(Classical.choose_spec (hJ q)).2
    have hr:labAt (L.label ((f r):I)) b=J.get r:=(Classical.choose_spec (hJ r)).2
    rw [he,hr] at hq
    exact hq.symm
  have hh:=Fintype.card_le_of_injective f hf
  simpa [J,G,hitDegree,Fintype.card_fin,Fintype.card_coe,hG] using hh

theorem rowMask_common (L:LiteralIncidence I s g) (i j:Nat)
    (hi:i<s.a) (hj:j<s.b):
    pop (rowAt (rowMasksFromGraph s g 0 2) i &&&
       rowAt (rowMasksFromGraph s g 1 2) j) s.c=
      ((List.range s.c).filter (fun k=>g.edge s 0 i 2 k && g.edge s 1 j 2 k)).length := by
  unfold pop
  congr 1
  apply List.filter_congr
  intro k hk
  have hk':k<s.c:=List.mem_range.mp hk
  rw [Nat.testBit_and,rowMasks_bit s g 0 2 i k hi hk',rowMasks_bit s g 1 2 j k hj hk']

private theorem list_length_le_one {α:Type*} (L:List α) (hn:L.Nodup)
    (h:∀x∈L,∀y∈L,x=y):L.length≤1 := by
  by_contra hn'
  have h0:0<L.length:=by omega
  have h1:1<L.length:=by omega
  have he:=h L[0] (List.getElem_mem h0) L[1] (List.getElem_mem h1)
  have hc:=hn.eq_of_getElem_eq h0 h1 he
  omega

theorem common_le_one_of_edge (L:LiteralIncidence I s g) (i j:Nat)
    (hi:i<s.a) (hj:j<s.b) (he:g.edge s 0 i 1 j=true):
    ((List.range s.c).filter (fun k=>g.edge s 0 i 2 k && g.edge s 1 j 2 k)).length≤1 := by
  apply list_length_le_one _ (List.nodup_range.filter _)
  intro k hk l hl
  have hk':=List.mem_filter.mp hk
  have hl':=List.mem_filter.mp hl
  have hkk:g.edge s 0 i 2 k=true ∧ g.edge s 1 j 2 k=true := by simpa using hk'.2
  have hll:g.edge s 0 i 2 l=true ∧ g.edge s 1 j 2 l=true := by simpa using hl'.2
  obtain ⟨x,hxA,hxB,hxC⟩:=L.triangle i hi j hj k (List.mem_range.mp hk'.1) he hkk.1 hkk.2
  obtain ⟨y,hyA,hyB,hyC⟩:=L.triangle i hi j hj l (List.mem_range.mp hl'.1) he hll.1 hll.2
  have hxy:=L.pairUnique 0 1 i j (by decide) (by decide) (by decide) hi hj x y hxA hxB hyA hyB
  rw [hxy,hyC] at hxC
  exact hxC.symm

theorem row_cellChoices (L:LiteralIncidence I s g) (i j:Nat)
    (hi:i<s.a) (hj:j<s.b) :
    (g.edge s 0 i 1 j)∈cellChoices s.c
      (rowAt (rowMasksFromGraph s g 0 2) i)
      (rowAt (rowMasksFromGraph s g 1 2) j) := by
  unfold cellChoices
  rw [L.rowMask_common i j hi hj]
  dsimp only
  have hp0:pop (rowAt (rowMasksFromGraph s g 0 2) i) s.c=hitDegree s g 0 i 2 :=
    rowMask_pop s g 0 i 2 hi
  have hp1:pop (rowAt (rowMasksFromGraph s g 1 2) j) s.c=hitDegree s g 1 j 2 :=
    rowMask_pop s g 1 j 2 hj
  rw [hp0,hp1]
  split
  · rename_i h
    have hf:g.edge s 0 i 1 j=false := by
      by_cases ht:g.edge s 0 i 1 j=true
      · have hh:=L.common_le_one_of_edge i j hi hj ht
        omega
      · simpa using ht
    simp [hf]
  · split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at h
      have hf:=L.fullForce i hi j hj (of_decide_eq_true h.1) h.2
      simp [hf]
    · cases g.edge s 0 i 1 j <;> simp

def physIndex (L:LiteralIncidence I s g) (a:Nat) (x:I):Option Nat :=
  if labAt (L.label x) a<s.size a then some (labAt (L.label x) a) else none

theorem physIndex_some (L:LiteralIncidence I s g) (a j:Nat) (x:I) (hj:j<s.size a):
    L.physIndex a x=some j ↔ labAt (L.label x) a=j := by
  unfold physIndex
  split <;> simp_all [Option.some.injEq]
  omega

theorem physIndex_bound (L:LiteralIncidence I s g) (a j:Nat) (x:I)
    (h:L.physIndex a x=some j):j<s.size a:=by
  unfold physIndex at h
  split at h
  · rename_i hc
    exact (Option.some.inj h) ▸ hc
  · simp at h

/-- A literal A station is exactly a three-label row witness for the pruned
high/cubic graph enumerator. -/
noncomputable def actualRow (L:LiteralIncidence I s g) (i:Nat) (hi:i<s.a):
    ActualRow {x // x∈L.station 0 i} s.c
      (rowAt (rowMasksFromGraph s g 0 2) i)
      (rowMasksFromGraph s g 1 2) (rowAt (rowMasksFromGraph s g 0 1) i) := by
  classical
  let G:=L.station 0 i
  have hG:G.card=3:=L.station3 0 i (by decide) hi
  have hB:(rowMasksFromGraph s g 1 2).length=s.b := by simp [rowMasks_length,Counts.size]
  refine ⟨fun x=>L.physIndex 2 x,fun x=>L.physIndex 1 x,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_coe,hG]
  · intro x k h
    exact L.physIndex_bound 2 k x h
  · intro k hk
    rw [rowMasks_bit s g 0 2 i k hi hk,L.edge 0 2 i k (by decide) (by decide) (by decide) hi hk]
    constructor
    · rintro ⟨x,hx,hk'⟩
      exact ⟨⟨x,(L.mem_station 0 i x).mpr hx⟩,(L.physIndex_some 2 k x hk).mpr hk'⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,(L.mem_station 0 i x).mp x.property,(L.physIndex_some 2 k x hk).mp hx⟩
  · intro j hj
    have hj':j<s.b:=by simpa [hB] using hj
    rw [rowMasks_bit s g 0 1 i j hi hj',L.edge 0 1 i j (by decide) (by decide) (by decide) hi hj']
    constructor
    · rintro ⟨x,hx,hxj⟩
      exact ⟨⟨x,(L.mem_station 0 i x).mpr hx⟩,(L.physIndex_some 1 j x hj').mpr hxj⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,(L.mem_station 0 i x).mp x.property,(L.physIndex_some 1 j x hj').mp hx⟩
  · intro x j k hj hk
    have hj':j<s.b:=L.physIndex_bound 1 j x hj
    have hk':k<s.c:=L.physIndex_bound 2 k x hk
    change (rowAt (rowMasksFromGraph s g 1 2) j).testBit k=true
    rw [rowMasks_bit s g 1 2 j k hj' hk']
    exact (L.edge 1 2 j k (by decide) (by decide) (by decide) hj' hk').mpr
      ⟨x,(L.physIndex_some 1 j x hj').mp hj,(L.physIndex_some 2 k x hk').mp hk⟩
  · intro j hj k hk hAB hAC hBC
    have hj':j<s.b:=by simpa [hB] using hj
    rw [rowMasks_bit s g 0 1 i j hi hj'] at hAB
    rw [rowMasks_bit s g 0 2 i k hi hk] at hAC
    change (rowAt (rowMasksFromGraph s g 1 2) j).testBit k=true at hBC
    rw [rowMasks_bit s g 1 2 j k hj' hk] at hBC
    obtain ⟨x,hxA,hxB,hxC⟩:=L.triangle i hi j hj' k hk hAB hAC hBC
    exact ⟨⟨x,(L.mem_station 0 i x).mpr hxA⟩,(L.physIndex_some 2 k x hk).mpr hxC,
      (L.physIndex_some 1 j x hj').mpr hxB⟩
  · intro k hk x y hx hy
    apply Subtype.ext
    apply L.pairUnique 0 2 i k (by decide) (by decide) (by decide) hi hk x y
      ((L.mem_station 0 i x).mp x.property) ((L.physIndex_some 2 k x hk).mp hx)
      ((L.mem_station 0 i y).mp y.property) ((L.physIndex_some 2 k y hk).mp hy)
  · apply List.all_eq_true.mpr
    intro j hj
    have hj':j<s.b:=by simpa [hB] using List.mem_range.mp hj
    rw [rowMasks_bit s g 0 1 i j hi hj',List.contains_iff_mem]
    exact L.row_cellChoices i j hi hj'
  · rw [hB]
    have he:((List.range s.b).filter (fun j=>!(rowAt (rowMasksFromGraph s g 0 1) i).testBit j)).length=
        missDegree s g 0 i 1 := by
      unfold missDegree vertices
      congr 1
      apply List.filter_congr
      intro j hj
      rw [rowMasks_bit s g 0 1 i j hi (List.mem_range.mp hj)]
    rw [he]
    exact L.miss (0,1) (by decide) i hi

theorem rowChoiceOK (L:LiteralIncidence I s g) (i:Nat) (hi:i<s.a):
    M3Graph.rowChoiceOK s.c (rowAt (rowMasksFromGraph s g 0 2) i)
      (rowMasksFromGraph s g 1 2) (rowAt (rowMasksFromGraph s g 0 1) i)=true :=
  (L.actualRow i hi).rowChoiceOK

end LiteralIncidence
end M3Graph
