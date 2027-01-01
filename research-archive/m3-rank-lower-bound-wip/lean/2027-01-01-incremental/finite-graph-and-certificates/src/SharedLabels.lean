import LiteralIncidence
import Mathlib.Data.List.Perm.Basic
namespace M3Graph

def shared (s:Counts) (l:Label):Bool :=
  (has s 0 l && has s 1 l) || (has s 1 l && has s 2 l) || (has s 2 l && has s 0 l)

theorem mem_pairs_iff (L R:List Nat) (i j:Nat): (i,j)∈pairs L R ↔ i∈L ∧ j∈R := by
  simp [pairs,List.mem_flatMap,List.mem_map]

theorem mem_triples_iff (s:Counts) (l:Label):
    l∈triples s ↔ l.1<s.a ∧ l.2.1<s.b ∧ l.2.2<s.c := by
  rcases l with ⟨a,b,c⟩
  simp [triples,vertices,Counts.size,List.mem_flatMap,List.mem_map]

theorem mem_triangle_iff (s:Counts) (g:Graph) (l:Label):
    l∈g.triangleList s ↔
      (l.1<s.a ∧ l.2.1<s.b ∧ l.2.2<s.c) ∧
      (g.edge s 0 l.1 1 l.2.1=true ∧
       g.edge s 1 l.2.1 2 l.2.2=true ∧
       g.edge s 2 l.2.2 0 l.1=true) := by
  simp [Graph.triangleList,mem_triples_iff,Bool.and_eq_true,and_assoc]

theorem edgeCount_eq_zero_iff (L:List Label) (a i b j:Nat):
    edgeCount L a i b j=0 ↔ ∀ l∈L, ¬(labAt l a=i ∧ labAt l b=j) := by
  unfold edgeCount
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp [Bool.and_eq_true,beq_iff_eq]

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

theorem actual_triangle (x:I)
    (ha:(L.label x).1<s.a) (hb:(L.label x).2.1<s.b) (hc:(L.label x).2.2<s.c):
    L.label x∈g.triangleList s := by
  apply (mem_triangle_iff s g _).mpr
  refine ⟨⟨ha,hb,hc⟩,?_⟩
  exact ⟨(L.edge 0 1 _ _ (by decide) (by decide) (by decide) ha hb).mpr ⟨x,rfl,rfl⟩,
    (L.edge 1 2 _ _ (by decide) (by decide) (by decide) hb hc).mpr ⟨x,rfl,rfl⟩,
    (L.edge 2 0 _ _ (by decide) (by decide) (by decide) hc ha).mpr ⟨x,rfl,rfl⟩⟩

theorem triangle_actual (l:Label) (hl:l∈g.triangleList s):∃x,L.label x=l := by
  rcases (mem_triangle_iff s g l).mp hl with ⟨⟨ha,hb,hc⟩,hab,hbc,hca⟩
  have hac:g.edge s 0 l.1 2 l.2.2=true:=by
    rw [Graph.edge_symm s g 0 l.1 2 l.2.2]
    exact hca
  obtain ⟨x,hxA,hxB,hxC⟩:=L.triangle l.1 ha l.2.1 hb l.2.2 hc hab hac hbc
  exact ⟨x,Prod.ext hxA (Prod.ext hxB hxC)⟩

theorem shared_injective (x y:I) (hx:shared s (L.label x)=true)
    (he:L.label x=L.label y):x=y := by
  have hh:=(show ((has s 0 (L.label x)=true ∧ has s 1 (L.label x)=true) ∨
      (has s 1 (L.label x)=true ∧ has s 2 (L.label x)=true)) ∨
      (has s 2 (L.label x)=true ∧ has s 0 (L.label x)=true) from by
        simpa [shared,Bool.and_eq_true,Bool.or_eq_true] using hx)
  rcases hh with (⟨ha,hb⟩|⟨hb,hc⟩)|⟨hc,ha⟩
  · have ha' := of_decide_eq_true ha
    have hb' := of_decide_eq_true hb
    exact L.pairUnique 0 1 _ _ (by decide) (by decide) (by decide) ha' hb'
      x y rfl rfl (by rw [←he]) (by rw [←he])
  · have hb' := of_decide_eq_true hb
    have hc' := of_decide_eq_true hc
    exact L.pairUnique 1 2 _ _ (by decide) (by decide) (by decide) hb' hc'
      x y rfl rfl (by rw [←he]) (by rw [←he])
  · have hc' := of_decide_eq_true hc
    have ha' := of_decide_eq_true ha
    exact L.pairUnique 2 0 _ _ (by decide) (by decide) (by decide) hc' ha'
      x y rfl rfl (by rw [←he]) (by rw [←he])

/-- An edge of a triangle has exactly its actual common label, hence no
other literal triangle can contain the same edge. -/
theorem triangle_pair_unique (L:LiteralIncidence I s g) (a b i j:Nat) (ha:a<3) (hb:b<3) (hab:a≠b)
    (hi:i<s.size a) (hj:j<s.size b) (l l':Label)
    (hl:l∈g.triangleList s) (hl':l'∈g.triangleList s)
    (h1:labAt l a=i) (h2:labAt l b=j)
    (h3:labAt l' a=i) (h4:labAt l' b=j) : l=l' := by
  obtain ⟨x,hx⟩:=L.triangle_actual l hl
  obtain ⟨y,hy⟩:=L.triangle_actual l' hl'
  have hxy:=L.pairUnique a b i j ha hb hab hi hj x y
    (by simpa [hx] using h1) (by simpa [hx] using h2) (by simpa [hy] using h3) (by simpa [hy] using h4)
  exact hx.symm.trans (hxy ▸ hy)

theorem no_triangle_same_pair (a b i j:Nat) (ha:a<3) (hb:b<3) (hab:a≠b)
    (hi:i<s.size a) (hj:j<s.size b) (x:I)
    (hx1:labAt (L.label x) a=i) (hx2:labAt (L.label x) b=j)
    (hx:¬((L.label x).1<s.a ∧ (L.label x).2.1<s.b ∧ (L.label x).2.2<s.c)):
    edgeCount (g.triangleList s) a i b j=0 := by
  apply (edgeCount_eq_zero_iff _ _ _ _ _).mpr
  intro l hl hh
  obtain ⟨y,hy⟩:=L.triangle_actual l hl
  have hxy:=L.pairUnique a b i j ha hb hab hi hj x y hx1 hx2
    (by simpa [hy] using hh.1) (by simpa [hy] using hh.2)
  have he:L.label x=l:=hxy ▸ hy
  exact hx (he.symm ▸ ((mem_triangle_iff s g l).mp hl).1)

end LiteralIncidence

def pairAB (s:Counts) (g:Graph) : List Label :=
  ((pairs (vertices s 0) (vertices s 1)).filter fun ij=>
    g.edge s 0 ij.1 1 ij.2 && edgeCount (g.triangleList s) 0 ij.1 1 ij.2==0).map
      (fun ij=>(ij.1,ij.2,absent))
def pairBC (s:Counts) (g:Graph) : List Label :=
  ((pairs (vertices s 1) (vertices s 2)).filter fun ij=>
    g.edge s 1 ij.1 2 ij.2 && edgeCount (g.triangleList s) 1 ij.1 2 ij.2==0).map
      (fun ij=>(absent,ij.1,ij.2))
def pairCA (s:Counts) (g:Graph) : List Label :=
  ((pairs (vertices s 2) (vertices s 0)).filter fun ij=>
    g.edge s 2 ij.1 0 ij.2 && edgeCount (g.triangleList s) 2 ij.1 0 ij.2==0).map
      (fun ij=>(ij.2,absent,ij.1))

theorem pairLabels_split (s:Counts) (g:Graph):
    g.pairLabels s (g.triangleList s)=pairAB s g++pairBC s g++pairCA s g := rfl

theorem mem_pairAB_iff (s:Counts) (g:Graph) (i j:Nat) :
    (i,j,absent)∈pairAB s g ↔ i<s.a ∧ j<s.b ∧
      g.edge s 0 i 1 j=true ∧ edgeCount (g.triangleList s) 0 i 1 j=0 := by
  simp [pairAB,List.mem_map,List.mem_filter,mem_pairs_iff,vertices,Counts.size,
    Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem mem_pairBC_iff (s:Counts) (g:Graph) (i j:Nat) :
    (absent,i,j)∈pairBC s g ↔ i<s.b ∧ j<s.c ∧
      g.edge s 1 i 2 j=true ∧ edgeCount (g.triangleList s) 1 i 2 j=0 := by
  simp [pairBC,List.mem_map,List.mem_filter,mem_pairs_iff,vertices,Counts.size,
    Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem mem_pairCA_iff (s:Counts) (g:Graph) (i j:Nat) :
    (j,absent,i)∈pairCA s g ↔ i<s.c ∧ j<s.a ∧
      g.edge s 2 i 0 j=true ∧ edgeCount (g.triangleList s) 2 i 0 j=0 := by
  simp [pairCA,List.mem_map,List.mem_filter,mem_pairs_iff,vertices,Counts.size,
    Bool.and_eq_true,beq_iff_eq,and_assoc]

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

/-- Recover the actual shared label from each nontriangle AB edge. -/
theorem pairAB_actual (hs:s.c≤5) (i j:Nat) (h:(i,j,absent)∈pairAB s g):
    ∃x,L.label x=(i,j,absent) := by
  obtain ⟨hi,hj,he,hzero⟩:=(mem_pairAB_iff s g i j).mp h
  obtain ⟨x,hxA,hxB⟩:=(L.edge 0 1 i j (by decide) (by decide) (by decide) hi hj).mp he
  change (L.label x).1=i at hxA
  change (L.label x).2.1=j at hxB
  have hC:(L.label x).2.2=absent:=by
    rcases L.valid x 2 (by decide) with hc|hc
    · have htr:=L.actual_triangle x (by rw [hxA]; exact hi)
        (by rw [hxB]; exact hj) hc
      exact False.elim ((edgeCount_eq_zero_iff _ _ _ _ _).mp hzero _ htr ⟨hxA,hxB⟩)
    · exact hc
  exact ⟨x,Prod.ext hxA (Prod.ext hxB hC)⟩

theorem pairBC_actual (hs:s.a≤5) (i j:Nat) (h:(absent,i,j)∈pairBC s g):
    ∃x,L.label x=(absent,i,j) := by
  obtain ⟨hi,hj,he,hzero⟩:=(mem_pairBC_iff s g i j).mp h
  obtain ⟨x,hxB,hxC⟩:=(L.edge 1 2 i j (by decide) (by decide) (by decide) hi hj).mp he
  change (L.label x).2.1=i at hxB
  change (L.label x).2.2=j at hxC
  have hA:(L.label x).1=absent:=by
    rcases L.valid x 0 (by decide) with ha|ha
    · have htr:=L.actual_triangle x ha (by rw [hxB]; exact hi)
        (by rw [hxC]; exact hj)
      exact False.elim ((edgeCount_eq_zero_iff _ _ _ _ _).mp hzero _ htr ⟨hxB,hxC⟩)
    · exact ha
  exact ⟨x,Prod.ext hA (Prod.ext hxB hxC)⟩

theorem pairCA_actual (hs:s.b≤5) (i j:Nat) (h:(j,absent,i)∈pairCA s g):
    ∃x,L.label x=(j,absent,i) := by
  obtain ⟨hi,hj,he,hzero⟩:=(mem_pairCA_iff s g i j).mp h
  obtain ⟨x,hxC,hxA⟩:=(L.edge 2 0 i j (by decide) (by decide) (by decide) hi hj).mp he
  change (L.label x).2.2=i at hxC
  change (L.label x).1=j at hxA
  have hB:(L.label x).2.1=absent:=by
    rcases L.valid x 1 (by decide) with hb|hb
    · have htr:=L.actual_triangle x (by rw [hxA]; exact hj) hb
        (by rw [hxC]; exact hi)
      exact False.elim ((edgeCount_eq_zero_iff _ _ _ _ _).mp hzero _ htr ⟨hxC,hxA⟩)
    · exact hb
  exact ⟨x,Prod.ext hxA (Prod.ext hB hxC)⟩

end LiteralIncidence
end M3Graph
