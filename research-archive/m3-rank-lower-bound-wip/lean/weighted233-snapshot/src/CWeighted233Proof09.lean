import CWeighted233Proof08
import AssignedReconstruction
import SupportFamily
import Profiles
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import TapeOperations
import PhysicalAxisFamily
import AtomAxes
import CapacityIntegration
import AtomReciprocity
import ExactPlaneEight

/-! Canonical source body: Weighted233Labels -/

/-! Exact designated support numbering for the old233 residual, independent
of the matrix chart. The graph is [29,238,27] in AB/BC/CA order. All
fourteen assigned labels occur exactly once; seven remaining labels are
unassigned. We adapt the proved reconstruction interface, without
assuming that assigned station labels identify tape indices automatically. -/
namespace M3Weighted233
open M3Graph
variable {I:Type*} [Fintype I] [DecidableEq I]

def graph233 : Graph := ⟨29,238,27⟩
def label233 : Fin 14→Label :=
  ![(0,0,2),(0,2,0),(1,0,1),(1,1,0),(5,1,2),(5,2,1),
    (0,5,5),(1,5,5),(5,0,5),(5,1,5),(5,2,5),(5,5,0),(5,5,1),(5,5,2)]
def label233List:List Label:=(List.finRange 14).map label233

theorem label233_inj:Function.Injective label233:=by decide
theorem label233_count:∀s:Fin 14,
    ((baseLabels ns233 graph233++singleCompletion ns233 graph233).filter (·==label233 s)).length=1:=by decide
theorem label233_cover:(baseLabels ns233 graph233++singleCompletion ns233 graph233).all
    (fun l=>label233List.contains l)=true:=by decide
theorem label233_old (g:Graph):g ∈ old233 ↔ g=graph233:=by simp [old233,graph233]

/-- Multiplicity one in the exact assigned label reconstruction. -/
theorem literal_unique_label {s:Counts} {g:Graph} (L:LiteralIncidence I s g)
    (hs:∀a<3,s.size a≤5) (d:Label)
    (hc:((baseLabels s g++singleCompletion s g).filter (·==d)).length=1):
    ∃!x:I,L.label x=d ∧ assigned s d=true:=by
  classical
  have hp:=(L.completeLabelPerm hs).filter (·==d)
  have hcount:(L.actualAssignedList.filter (·==d)).length=1:=hp.length_eq.symm.trans hc
  let G:=Finset.univ.filter fun z:I=>assigned s (L.label z)=true ∧ L.label z=d
  have hG:G.card=1:=by
    unfold LiteralIncidence.actualAssignedList at hcount
    rw [List.filter_map,List.length_map,filter_toList_card] at hcount
    have he:((Finset.univ.filter (fun x:I=>assigned s (L.label x)=true)).filter
        (fun x=>((·==d) ∘ L.label) x=true))=G:=by
      ext z
      simp [G,beq_iff_eq]
    rwa [he] at hcount
  obtain ⟨x,hx⟩:=Finset.card_eq_one.mp hG
  have hxG:x∈G:=by rw [hx];simp
  have hx':assigned s (L.label x)=true ∧ L.label x=d:=by simpa [G] using hxG
  refine ⟨x,⟨hx'.2,by simpa [hx'.2] using hx'.1⟩,?_⟩
  intro y hy
  have hyG:y∈G:=by simp [G,hy.1,hy.2]
  simpa [hx] using hyG

theorem literal_assigned_mem {s:Counts} {g:Graph} (L:LiteralIncidence I s g)
    (hs:∀a<3,s.size a≤5) {x:I}
    (hx:assigned s (L.label x)=true):
    L.label x∈baseLabels s g++singleCompletion s g:=by
  apply (L.completeLabelPerm hs).mem_iff.mpr
  apply List.mem_map.mpr
  exact ⟨x,by simp [hx],rfl⟩

structure Labeling233 (F:StationFamilies I ns233) where
  designated:Fin 14→I
  injective:Function.Injective designated
  correct:∀s,F.label (designated s)=label233 s
  covers:∀x,assigned ns233 (F.label x)=true→∃s,designated s=x

namespace Labeling233
noncomputable def ofGraph (F:StationFamilies I ns233) (hg:F.graph=graph233):Labeling233 F:=by
  classical
  have hs:∀a<3,ns233.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  let L:=F.literal hs
  have hu (s:Fin 14):∃!x:I,F.label x=label233 s∧assigned ns233 (label233 s)=true:=
    literal_unique_label L hs _ (by rw [hg];exact label233_count s)
  let d:Fin 14→I:=fun s=>Classical.choose (hu s)
  have hd:∀s,F.label (d s)=label233 s∧assigned ns233 (label233 s)=true:=
    fun s=>(Classical.choose_spec (hu s)).1
  refine ⟨d,fun a b he=>label233_inj ((hd a).1.symm.trans ((congrArg F.label he).trans (hd b).1)),
    fun s=>(hd s).1,?_⟩
  intro x hx
  have hm:=literal_assigned_mem L hs hx
  change F.label x∈baseLabels ns233 F.graph++singleCompletion ns233 F.graph at hm
  rw [hg] at hm
  have hc:=List.all_eq_true.mp label233_cover _ hm
  obtain ⟨s,hs0,he⟩:=List.mem_map.mp (List.contains_iff_mem.mp hc)
  refine ⟨s,?_⟩
  apply ((Classical.choose_spec (hu s)).2 x ⟨he.symm,by simpa [he] using hx⟩).symm

theorem assigned_iff {F:StationFamilies I ns233} (D:Labeling233 F) (x:I):
    assigned ns233 (F.label x)=true ↔ x∈Finset.univ.image D.designated:=by
  classical
  constructor
  · intro hx;obtain ⟨s,rfl⟩:=D.covers x hx;exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
  · intro hx;obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hx
    rw [D.correct]
    fin_cases s <;> decide

theorem unassigned_card {F:StationFamilies I ns233} (D:Labeling233 F) (hI:Fintype.card I=21):
    (Finset.univ.filter fun x:I=>assigned ns233 (F.label x)=false).card=7:=by
  classical
  have hA:(Finset.univ.filter fun x:I=>assigned ns233 (F.label x)=true).card=14:=by
    have he:Finset.univ.filter (fun x:I=>assigned ns233 (F.label x)=true)=Finset.univ.image D.designated:=by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact D.assigned_iff x
    rw [he,Finset.card_image_of_injective _ D.injective]
    decide
  have hsum:=Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun x:I=>assigned ns233 (F.label x)=true)
  simp only [Finset.card_univ,hI,hA,Bool.not_eq_true] at hsum
  omega

end Labeling233
#print axioms label233_inj
#print axioms label233_count
#print axioms label233_cover
#print axioms Labeling233.ofGraph
#print axioms Labeling233.unassigned_card
end M3Weighted233

/-! Canonical source body: Weighted233Reindex -/

/-! Explicit equivalence between the chart slots and every literal tape
index, not just the assigned part. This records the actual seven unknown
indices and separates the two old A solos from them. -/
namespace M3Weighted233
open M3Graph M3Foundation
variable {I:Type*} [Fintype I] [DecidableEq I]

def encodeSlot : Slots→Fin 14 ⊕ Fin 7
  | .inl j => .inl ⟨j.val, by omega⟩
  | .inr (.inl j) => if hj:j.val<2 then .inl ⟨j.val+6, by omega⟩ else .inr ⟨j.val-2, by omega⟩
  | .inr (.inr (.inl j)) => .inl ⟨j.val+8,by omega⟩
  | .inr (.inr (.inr j)) => .inl ⟨j.val+11,by omega⟩

theorem encodeSlot_bijective:Function.Bijective encodeSlot:=by decide

noncomputable def slotEquiv : Slots ≃ Fin 14 ⊕ Fin 7 :=
  Equiv.ofBijective encodeSlot encodeSlot_bijective

namespace Labeling233
variable {F:StationFamilies I ns233} (D:Labeling233 F)

noncomputable def assignedEquiv : Fin 14 ≃ {x:I // assigned ns233 (F.label x)=true} := by
  classical
  let f:Fin 14→{x:I // assigned ns233 (F.label x)=true}:=fun j=>⟨D.designated j,by
    rw [D.correct]; fin_cases j <;> decide⟩
  apply Equiv.ofBijective f
  refine ⟨fun j k he=>D.injective (congrArg Subtype.val he),?_⟩
  intro x
  obtain ⟨j,hj⟩:=D.covers x.val x.property
  exact ⟨j,Subtype.ext hj⟩

include D in
theorem assigned_card : Fintype.card {x:I // assigned ns233 (F.label x)=true}=14:=by
  rw [←Fintype.card_congr D.assignedEquiv]
  decide

include D in
noncomputable def unknownEquiv (hI:Fintype.card I=21):
    Fin 7 ≃ {x:I // ¬ assigned ns233 (F.label x)=true}:=by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_subtype_compl,D.assigned_card,hI]
  decide

noncomputable def indexEquiv (hI:Fintype.card I=21):Slots≃I:=
  slotEquiv.trans ((D.assignedEquiv.sumCongr (D.unknownEquiv hI)).trans
    (Equiv.sumCompl (fun x:I=>assigned ns233 (F.label x)=true)))

theorem indexEquiv_known (hI:Fintype.card I=21) (j:Slots) (k:Fin 14)
    (hj:encodeSlot j=Sum.inl k):D.indexEquiv hI j=D.designated k:=by
  change (Equiv.sumCompl _)
    ((D.assignedEquiv.sumCongr (D.unknownEquiv hI)) (encodeSlot j))=_
  rw [hj]
  rfl

theorem indexEquiv_unknown (hI:Fintype.card I=21) (j:Slots) (k:Fin 7)
    (hj:encodeSlot j=Sum.inr k):assigned ns233 (F.label (D.indexEquiv hI j))=false:=by
  change assigned ns233 (F.label ((Equiv.sumCompl _)
    ((D.assignedEquiv.sumCongr (D.unknownEquiv hI)) (encodeSlot j))))=false
  rw [hj]
  change assigned ns233 (F.label (D.unknownEquiv hI k).val)=false
  have hh:¬assigned ns233 (F.label (D.unknownEquiv hI k).val)=true:=(D.unknownEquiv hI k).property
  simpa using hh

end Labeling233
#print axioms encodeSlot_bijective
#print axioms Labeling233.indexEquiv_known
#print axioms Labeling233.indexEquiv_unknown
end M3Weighted233

/-! Canonical source body: Weighted233StationAxes -/

/-! Actual station supports in the exact residual orientation, with
literal axes retained. The complete B and C row/column banks are
independent by the proved point/plane capacities. -/
namespace M3Weighted233
open M3Graph M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

structure StationAxes (n:Nat) (T:Tape) (G:Fin n→Finset I) where
  col:Fin n→Fin 3→K
  row:Fin n→Fin 3→K
  colNZ:∀j,col j≠0
  rowNZ:∀j,row j≠0
  support:∀j,activeSlice T (Matrix.vecMulVec (col j) (row j))=G j

noncomputable def axesOfAtoms {n:Nat} (T:Tape) (G:Fin n→Finset I)
    (hG:∀j,CAtom T (G j)):StationAxes n T G:=by
  choose a r ha hr hs using fun j=>(hG j).2
  exact ⟨a,r,ha,hr,hs⟩

theorem station_pair_zero_iff {n m:Nat} {T:Tape} (h:T.BrentExact)
    {G:Fin n→Finset I} {H:Fin m→Finset I}
    (X:StationAxes n T G) (Y:StationAxes m T.rotate H)
    (hG:∀i,(G i).card=3) (i:Fin n) (j:Fin m):
    dotProduct (Y.row j) (X.col i)=0↔Disjoint (H j) (G i):=by
  have hh:=opposite_pairing_zero_iff_disjoint h (Y.col j) (Y.row j) (X.col i) (X.row i)
    (Y.colNZ j) (X.colNZ i) (X.rowNZ i) (by simp) (X.support i ▸ hG i)
  simpa only [X.support i,Y.support j] using hh

theorem station_complete_independent {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    {G:Fin 3→Finset I} (A:StationAxes 3 T G)
    (hG:∀j,(G j).card=3) (hinj:Function.Injective G):
    LinearIndependent K A.col ∧ LinearIndependent K A.row:=by
  constructor
  · exact three_atom_columns_independent h (by simp)
      (exact_point_capacity3 h.1 hI) (exact_plane_capacity8 h.1 hI)
      G hinj A.col A.row A.colNZ A.rowNZ hG A.support
  · exact three_atom_rows_independent h (by simp)
      (exact_point_capacity3 h.1.reverse.rotate hI)
      (exact_plane_capacity8 h.1.reverse.rotate hI)
      G hinj A.col A.row A.colNZ A.rowNZ hG A.support

structure Axes233 (F:StationFamilies I ns233) where
  S:Tape
  minimal:S.IsMinimal
  A:StationAxes 2 S.rotate (fun i=>F.supports 0 i)
  B:StationAxes 3 S.rotate.rotate (fun i=>F.supports 1 i)
  C:StationAxes 3 S (fun i=>F.supports 2 i)
  BcolLI:LinearIndependent K B.col
  BrowLI:LinearIndependent K B.row
  CcolLI:LinearIndependent K C.col
  CrowLI:LinearIndependent K C.row
  AC:∀i:Fin 2,∀j:Fin 3,dotProduct (A.row i) (C.col j)=0↔
      keyEdges ns233 F.graph 0 i 2 j=false
  BA:∀i:Fin 3,∀j:Fin 2,dotProduct (B.row i) (A.col j)=0↔
      keyEdges ns233 F.graph 1 i 0 j=false
  CB:∀i j:Fin 3,dotProduct (C.row i) (B.col j)=0↔
      keyEdges ns233 F.graph 2 i 1 j=false
  coverA:∀G:Finset I,CAtom S.rotate G→∃j:Fin 2,F.supports 0 j=G

noncomputable def axes233OfNumbering {T:Tape} (N:PhysicalNumbering T ns233)
    (h:T.IsMinimal) (hI:Fintype.card I≤21):Axes233 (K:=K) N.family:=by
  classical
  let fr:=N.axisFrame h 1 2 (by decide) (by decide) (by decide)
  let F:=N.family
  let GA:Fin 2→Finset I:=fun i=>F.supports 0 i
  let GB:Fin 3→Finset I:=fun i=>F.supports 1 i
  let GC:Fin 3→Finset I:=fun i=>F.supports 2 i
  have hBi:Function.Injective GB:=fun i j he=>fr.station_inj 1 (by decide) i j he
  have hCi:Function.Injective GC:=fun i j he=>fr.station_inj 2 (by decide) i j he
  have hA:∀i,CAtom fr.T.rotate (GA i):=fun i=>fr.atomA i i.isLt
  have hB:∀i,CAtom fr.T.rotate.rotate (GB i):=fun i=>fr.atomK i i.isLt
  have hC:∀i,CAtom fr.T (GC i):=fun i=>fr.atomD i i.isLt
  let A:=axesOfAtoms fr.T.rotate GA hA
  let B:=axesOfAtoms fr.T.rotate.rotate GB hB
  let C:=axesOfAtoms fr.T GC hC
  obtain ⟨hBc,hBr⟩:=station_complete_independent
    (minimal_rotate (minimal_rotate fr.minimal)) hI B (fun i=>(hB i).1) hBi
  obtain ⟨hCc,hCr⟩:=station_complete_independent fr.minimal hI C (fun i=>(hC i).1) hCi
  refine ⟨fr.T,fr.minimal,A,B,C,hBc,hBr,hCc,hCr,?_,?_,?_,?_⟩
  · intro i j
    rw [station_pair_zero_iff fr.minimal.1 C A (fun k=>(hC k).1) j i]
    exact (fr.edgeMiss 0 2 i j (by decide) (by decide) (by decide) i.isLt j.isLt).symm
  · intro i j
    rw [station_pair_zero_iff fr.minimal.1.rotate A B (fun k=>(hA k).1) j i]
    exact (fr.edgeMiss 1 0 i j (by decide) (by decide) (by decide) i.isLt j.isLt).symm
  · intro i j
    let C':StationAxes 3 fr.T.rotate.rotate.rotate GC:=C
    have hh:=station_pair_zero_iff fr.minimal.1.rotate.rotate B C' (fun k=>(hB k).1) j i
    change dotProduct (C.row i) (B.col j)=0↔Disjoint (GC i) (GB j) at hh
    rw [hh]
    exact (fr.edgeMiss 2 1 i j (by decide) (by decide) (by decide) i.isLt j.isLt).symm
  · intro G hG
    obtain ⟨j,hj,hEq⟩:=N.axisFrame_coverA h 1 2 (by decide) (by decide) (by decide) G hG
    exact ⟨⟨j,hj⟩,hEq⟩

#print axioms axesOfAtoms
#print axioms station_pair_zero_iff
#print axioms station_complete_independent
#print axioms axes233OfNumbering
end M3Weighted233

/-! Canonical source body: Weighted233NormalizeAxes -/

/-! Exact simultaneous physical normalization of the two incomplete and
two complete opposite station frames. The B-C interaction leaves one
parameter a, with a and 1+a units. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def liftA (j:Fin 2):Fin 3:=⟨j.val,by omega⟩
def aRowStd :Fin 2→Vec3 K:=![![1,0,1],![1,1,0]]
def aColStd (j:Fin 2):Vec3 K:=basisE (liftA j)

theorem normalizeP (c:Fin 3→Vec3 K) (p:Fin 2→Vec3 K)
    (hc:LinearIndependent K c)
    (h00:dotProduct (p 0) (c 0)≠0) (h01:dotProduct (p 0) (c 1)=0)
    (h02:dotProduct (p 0) (c 2)≠0)
    (h10:dotProduct (p 1) (c 0)≠0) (h11:dotProduct (p 1) (c 1)≠0)
    (h12:dotProduct (p 1) (c 2)=0):
    ∃P:Frame3 K,∃d:Vec3 K,∃s:Fin 2→K,(∀i,d i≠0)∧(∀i,s i≠0)∧
      (∀i,P.M.mulVec (d i • c i)=basisE i)∧
      ∀i,Matrix.vecMul (s i • p i) P.N=aRowStd i:=by
  let R:Fin 2→Vec3 K:=fun i j=>dotProduct (p i) (c j)
  obtain ⟨s0,s1,d,hs0,hs1,hd,h0,h1⟩:=two_row_gauge (R 0) (R 1)
    h00 h01 h02 h10 h11 h12
  let s:Fin 2→K:=![s0,s1]
  let X:Frame3 K:=(Frame3.ofCols c hc).mul (Frame3.diag d hd)
  refine ⟨X.symm,d,s,hd,?_,?_,?_⟩
  · intro j;fin_cases j <;>simp [s,hs0,hs1]
  · intro j
    have he:X.M.col j=d j • c j:=by
      funext i
      change ((show Mat3 K from fun i j=>c j i)*Matrix.diagonal d) i j=_
      rw [Matrix.mul_diagonal]
      simp [smul_eq_mul,mul_comm]
    change X.N.mulVec (d j • c j)=_
    rw [←he,frame_inverse_col X j]
  · intro j
    change Matrix.vecMul (s j • p j) ((show Mat3 K from fun i j=>c j i)*Matrix.diagonal d)=_
    rw [←Matrix.vecMul_vecMul,Matrix.smul_vecMul,Matrix.smul_vecMul]
    change s j • Matrix.vecMul (R j) (Matrix.diagonal d)=_
    fin_cases j
    · exact h0
    · exact h1

theorem normalizeQ (b:Fin 3→Vec3 K) (q:Fin 2→Vec3 K)
    (hb:LinearIndependent K b)
    (h00:dotProduct (b 0) (q 0)≠0) (h01:dotProduct (b 1) (q 0)=0)
    (h02:dotProduct (b 2) (q 0)≠0)
    (h10:dotProduct (b 0) (q 1)≠0) (h11:dotProduct (b 1) (q 1)≠0)
    (h12:dotProduct (b 2) (q 1)=0):
    ∃Q:Frame3 K,∃d:Vec3 K,∃s:Fin 2→K,(∀i,d i≠0)∧(∀i,s i≠0)∧
      (∀i,Q.M.mulVec (s i • q i)=aColStd i)∧
      ∀i,Matrix.vecMul (d i • b i) Q.N=Bmat.row i:=by
  let R:Fin 2→Vec3 K:=fun j i=>dotProduct (b i) (q j)
  obtain ⟨s0,s1,d,hs0,hs1,hd,h0,h1⟩:=two_col_gauge (R 0) (R 1)
    h00 h01 h02 h10 h11 h12
  let s:Fin 2→K:=![s0,s1]
  let X:Frame3 K:=(Frame3.diag d hd).mul (Frame3.ofRows b hb)
  let Q:Frame3 K:=(Bframe (K:=K)).symm.mul X
  refine ⟨Q,d,s,hd,?_,?_,?_⟩
  · intro j;fin_cases j <;>simp [s,hs0,hs1]
  · intro j
    change ((Binv:Mat3 K)*(Matrix.diagonal d*(show Mat3 K from fun i j=>b i j))).mulVec (s j • q j)=_
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.mulVec_smul]
    change (Binv:Mat3 K).mulVec ((Matrix.diagonal d).mulVec (s j • R j))=_
    have he:(Matrix.diagonal d).mulVec (s j • R j)=Bmat.col (liftA j):=by
      fin_cases j
      · exact h0
      · exact h1
    rw [he]
    exact frame_inverse_col (Bframe (K:=K)) (liftA j)
  · intro j
    have he:X.M.row j=d j • b j:=by
      funext i
      change (Matrix.diagonal d*(show Mat3 K from fun i j=>b i j)) j i=_
      rw [Matrix.diagonal_mul]
      simp [smul_eq_mul]
    change Matrix.vecMul (d j • b j) (X.N*Bmat)=_
    rw [←he,←Matrix.vecMul_vecMul,frame_inverse_row X j,frame_row_eval]

theorem normalizeS (c b:Fin 3→Vec3 K)
    (hc:LinearIndependent K c) (hb:LinearIndependent K b)
    (hz:∀i,dotProduct (c i) (b i)=0) (hn:∀i j,i≠j→dotProduct (c i) (b j)≠0):
    ∃S:Frame3 K,∃r d:Vec3 K,∃a:K,a≠0∧1+a≠0∧
      (∀i,r i≠0)∧(∀i,d i≠0)∧
      (∀i,S.M.mulVec (d i • b i)=(Tcol a).col i)∧
      ∀i,Matrix.vecMul (r i • c i) S.N=basisE i:=by
  let C:=Frame3.ofRows c hc
  let B:=Frame3.ofCols b hb
  let M:Mat3 K:=fun i j=>dotProduct (c i) (b j)
  have he:M=C.M*B.M:=rfl
  have hC:IsUnit C.M:=⟨⟨C.M,C.N,C.MN,C.NM⟩,rfl⟩
  have hB:IsUnit B.M:=⟨⟨B.M,B.N,B.MN,B.NM⟩,rfl⟩
  have hM:M.det≠0:=by
    rw [he]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (hC.mul hB)).ne_zero
  obtain ⟨r,d,a,hr,hd,ha,ha1,hg⟩:=offdiag_gauge M hz hn hM
  let S:Frame3 K:=(Frame3.diag r hr).mul C
  refine ⟨S,r,d,a,ha,ha1,hr,hd,?_,?_⟩
  · intro j
    funext i
    have hh:=congrArg (fun A:Mat3 K=>A i j) hg
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
    change r i*dotProduct (c i) (b j)*d j=(Tcol a) i j at hh
    change ((Matrix.diagonal r*C.M).mulVec (d j • b j)) i=_
    rw [←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,Matrix.mulVec_smul]
    change r i*(d j*dotProduct (c i) (b j))=_
    change r i*(d j*dotProduct (c i) (b j))=Tcol a i j
    rw [←hh];ring
  · intro j
    have he:S.M.row j=r j • c j:=by
      funext i
      change (Matrix.diagonal r*(show Mat3 K from fun i j=>c i j)) j i=_
      rw [Matrix.diagonal_mul]
      simp [smul_eq_mul]
    rw [←he,frame_inverse_row S j]

#print axioms normalizeP
#print axioms normalizeQ
#print axioms normalizeS
end M3Weighted233

/-! Canonical source body: Weighted233NormalTape -/

/-! The exact normalized actual tests of the sole residual graph.
Every support is carried through an actual physical gauge; exhaustion
of the two A atoms is preserved. The literal reciprocal factors will
be extracted from these tests in the next stage. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

structure Normal233 (F:StationFamilies I ns233) where
  T:Tape
  exact:T.BrentExact
  a:K
  aNZ:a≠0
  a1NZ:1+a≠0
  A_support:∀j:Fin 2,activeSlice T.rotate (dyad (aColStd j) (aRowStd j))=F.supports 0 j
  B_support:∀j:Fin 3,activeSlice T.rotate.rotate (dyad ((Tcol a).col j) (Bmat.row j))=F.supports 1 j
  C_support:∀j:Fin 3,activeSlice T (dyad (basisE j) (basisE j))=F.supports 2 j
  coverA:∀G:Finset I,CAtom T.rotate G→∃j:Fin 2,F.supports 0 j=G

theorem Axes233.exists_normal {F:StationFamilies I ns233} (D:Axes233 (K:=K) F)
    (hg:F.graph=graph233):Nonempty (Normal233 (K:=K) F):=by
  classical
  have hac00:dotProduct (D.A.row 0) (D.C.col 0)≠0:=by
    intro hz
    have he:=(D.AC 0 0).mp hz
    rw [hg] at he
    exact (by decide : ¬ keyEdges ns233 graph233 0 0 2 0=false) he
  have hac01:dotProduct (D.A.row 0) (D.C.col 1)=0:=by rw [D.AC 0 1,hg];decide
  have hac02:dotProduct (D.A.row 0) (D.C.col 2)≠0:=by
    intro hz
    have he:=(D.AC 0 2).mp hz
    rw [hg] at he
    exact (by decide : ¬ keyEdges ns233 graph233 0 0 2 2=false) he
  have hac10:dotProduct (D.A.row 1) (D.C.col 0)≠0:=by
    intro hz
    have he:=(D.AC 1 0).mp hz
    rw [hg] at he
    exact (by decide : ¬ keyEdges ns233 graph233 0 1 2 0=false) he
  have hac11:dotProduct (D.A.row 1) (D.C.col 1)≠0:=by
    intro hz
    have he:=(D.AC 1 1).mp hz
    rw [hg] at he
    exact (by decide : ¬ keyEdges ns233 graph233 0 1 2 1=false) he
  have hac12:dotProduct (D.A.row 1) (D.C.col 2)=0:=by rw [D.AC 1 2,hg];decide
  have hba00:dotProduct (D.B.row 0) (D.A.col 0)≠0:=by
    intro hz
    have he:=(D.BA 0 0).mp hz
    rw [hg] at he
    exact (by decide : ¬ keyEdges ns233 graph233 1 0 0 0=false) he
  have hba10:dotProduct (D.B.row 1) (D.A.col 0)=0:=by rw [D.BA 1 0,hg];decide
  have hba20:dotProduct (D.B.row 2) (D.A.col 0)≠0:=by
    intro hz
    have he:=(D.BA 2 0).mp hz
    rw [hg] at he
    exact (by decide : ¬ keyEdges ns233 graph233 1 2 0 0=false) he
  have hba01:dotProduct (D.B.row 0) (D.A.col 1)≠0:=by
    intro hz
    have he:=(D.BA 0 1).mp hz
    rw [hg] at he
    exact (by decide : ¬ keyEdges ns233 graph233 1 0 0 1=false) he
  have hba11:dotProduct (D.B.row 1) (D.A.col 1)≠0:=by
    intro hz
    have he:=(D.BA 1 1).mp hz
    rw [hg] at he
    exact (by decide : ¬ keyEdges ns233 graph233 1 1 0 1=false) he
  have hba21:dotProduct (D.B.row 2) (D.A.col 1)=0:=by rw [D.BA 2 1,hg];decide
  have hcb:∀i j:Fin 3,dotProduct (D.C.row i) (D.B.col j)=0↔i=j:=by
    intro i j
    rw [D.CB i j,hg]
    fin_cases i <;>fin_cases j <;>decide
  obtain ⟨P,cp,rp,hcp,hrp,hCP,hAP⟩:=normalizeP D.C.col D.A.row D.CcolLI
    hac00 hac01 hac02 hac10 hac11 hac12
  obtain ⟨Q,rq,cq,hrq,hcq,hAQ,hBQ⟩:=normalizeQ D.B.row D.A.col D.BrowLI
    hba00 hba10 hba20 hba01 hba11 hba21
  obtain ⟨S,rs,cs,a,ha,ha1,hrs,hcs,hBS,hCS⟩:=normalizeS D.C.row D.B.col D.CrowLI D.BcolLI
    (fun i=>(hcb i i).mpr rfl) (fun i j hne hz=>hne ((hcb i j).mp hz))
  let G:Gauge3 K:=⟨P.M,P.N,Q.M,Q.N,S.M,S.N,P.MN,P.NM,Q.MN,Q.NM,S.MN,S.NM⟩
  refine ⟨⟨G.applyTape D.S,G.exact D.minimal.1,a,ha,ha1,?_,?_,?_,?_⟩⟩
  · intro j
    calc
      _=activeSlice (G.applyTape D.S).rotate
          (dyad (G.Q.mulVec (cq j • D.A.col j)) (Matrix.vecMul (rp j • D.A.row j) G.Pi)):=by
        change _=activeSlice (G.applyTape D.S).rotate
          (dyad (Q.M.mulVec (cq j • D.A.col j)) (Matrix.vecMul (rp j • D.A.row j) P.N))
        rw [hAQ,hAP]
      _=activeSlice D.S.rotate (dyad (cq j • D.A.col j) (rp j • D.A.row j)):=G.matchedA ..
      _=F.supports 0 j:=(scaleOuter_support D.S.rotate _ _ _ _ (hcq j) (hrp j)).trans (D.A.support j)
  · intro j
    calc
      _=activeSlice (G.applyTape D.S).rotate.rotate
          (dyad (G.S.mulVec (cs j • D.B.col j)) (Matrix.vecMul (rq j • D.B.row j) G.Qi)):=by
        change _=activeSlice (G.applyTape D.S).rotate.rotate
          (dyad (S.M.mulVec (cs j • D.B.col j)) (Matrix.vecMul (rq j • D.B.row j) Q.N))
        rw [hBS,hBQ]
      _=activeSlice D.S.rotate.rotate (dyad (cs j • D.B.col j) (rq j • D.B.row j)):=G.matchedB ..
      _=F.supports 1 j:=(scaleOuter_support D.S.rotate.rotate _ _ _ _ (hcs j) (hrq j)).trans (D.B.support j)
  · intro j
    calc
      _=activeSlice (G.applyTape D.S)
          (dyad (G.P.mulVec (cp j • D.C.col j)) (Matrix.vecMul (rs j • D.C.row j) G.Si)):=by
        change _=activeSlice (G.applyTape D.S)
          (dyad (P.M.mulVec (cp j • D.C.col j)) (Matrix.vecMul (rs j • D.C.row j) S.N))
        rw [hCP,hCS]
      _=activeSlice D.S (dyad (cp j • D.C.col j) (rs j • D.C.row j)):=G.matchedC ..
      _=F.supports 2 j:=(scaleOuter_support D.S _ _ _ _ (hcp j) (hrs j)).trans (D.C.support j)
  · intro F0 hF0
    exact D.coverA F0 (G.Aatom_old D.S F0 hF0)

noncomputable def Axes233.normalize {F:StationFamilies I ns233} (D:Axes233 (K:=K) F)
    (hg:F.graph=graph233):Normal233 (K:=K) F:=Classical.choice (D.exists_normal hg)

#print axioms Axes233.exists_normal
#print axioms Axes233.normalize
end M3Weighted233

/-! Canonical source body: Weighted233AtomProducts -/

/-! Literal product orthogonality and own coefficient normalization
within a support-three atom. The formula is invariant under every
allowed term scaling and avoids choosing unrelated dyad scalar gauges. -/
namespace M3Weighted233
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem dyad_ne_zero (a b:Vec3 K) (ha:a≠0) (hb:b≠0):dyad a b≠0:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ha
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hb
  intro hz
  have he:=congrFun (congrFun hz i) j
  change a i*b j=0 at he
  exact mul_ne_zero hi hj he

theorem dyad_mul (a b c d:Vec3 K):
    dyad a b*dyad c d=dotProduct b c • dyad a d:=by
  rw [dyad,dyad,Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp [dyad,Matrix.vecMulVec_apply] <;> ring

theorem atom_held_product {T:Tape} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (i j:I) (hi:i∈activeSlice T (Matrix.vecMulVec a r)) (hj:j∈activeSlice T (Matrix.vecMulVec a r)):
    T.gamma (Matrix.vecMulVec a r) i • (T.U j*T.V i)=if i=j then Matrix.vecMulVec a r else 0:=by
  classical
  obtain ⟨b,d,hbd,hR⟩:=rankOne_support3_reciprocal h a r ha hr (by simp) h3
  let i':{i // i∈activeSlice T (Matrix.vecMulVec a r)}:=⟨i,hi⟩
  let j':{j // j∈activeSlice T (Matrix.vecMulVec a r)}:=⟨j,hj⟩
  have hU:T.U j=Matrix.vecMulVec a (b j'):=(hbd j').1
  have hV:T.V i=Matrix.vecMulVec (d i') r:=(hbd i').2
  have he:=hR i' j'
  change T.gamma (Matrix.vecMulVec a r) i * dotProduct (d i') (b j') = (if i'=j' then 1 else 0) at he
  have he':T.gamma (Matrix.vecMulVec a r) i*dotProduct (b j') (d i')=if i=j then 1 else 0:=by
    rw [dotProduct_comm]
    by_cases hij:i=j
    · have hsub:i'=j':=Subtype.ext hij
      simp only [if_pos hsub] at he
      simpa only [if_pos hij] using he
    · have hsub:i'≠j':=fun h=>hij (congrArg Subtype.val h)
      simp only [if_neg hsub] at he
      simpa only [if_neg hij] using he
  rw [hU,hV]
  change T.gamma (Matrix.vecMulVec a r) i • (dyad a (b j')*dyad (d i') r)=_
  rw [dyad_mul,smul_smul,he']
  by_cases hij:i=j <;>simp [hij,dyad]

theorem atom_held_cross_zero {T:Tape} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (dyad a r)).card=3)
    (i j:I) (hi:i∈activeSlice T (dyad a r)) (hj:j∈activeSlice T (dyad a r))
    (hne:i≠j):T.U j*T.V i=0:=by
  have he:=atom_held_product h a r ha hr h3 i j hi hj
  rw [if_neg hne] at he
  have hγ:T.gamma (dyad a r) i≠0:=by simpa [activeSlice] using hi
  exact (smul_eq_zero.mp he).resolve_left hγ

theorem atom_held_own {T:Tape} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (dyad a r)).card=3)
    (i:I) (hi:i∈activeSlice T (dyad a r)):
    T.gamma (dyad a r) i • (T.U i*T.V i)=dyad a r:=by
  change T.gamma (Matrix.vecMulVec a r) i • (T.U i*T.V i)=Matrix.vecMulVec a r
  simpa using atom_held_product h a r ha hr h3 i i hi hi

theorem atom_held_left_dyad {T:Tape} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (dyad a r)).card=3)
    (i:I) (hi:i∈activeSlice T (dyad a r)):
    ∃b:Vec3 K,T.U i=dyad a b:=by
  obtain ⟨b,d,hbd,hR⟩:=rankOne_support3_reciprocal h a r ha hr (by simp) h3
  exact ⟨b ⟨i,hi⟩,(hbd ⟨i,hi⟩).1⟩

theorem atom_held_right_dyad {T:Tape} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (dyad a r)).card=3)
    (i:I) (hi:i∈activeSlice T (dyad a r)):
    ∃d:Vec3 K,T.V i=dyad d r:=by
  obtain ⟨b,d,hbd,hR⟩:=rankOne_support3_reciprocal h a r ha hr (by simp) h3
  exact ⟨d ⟨i,hi⟩,(hbd ⟨i,hi⟩).2⟩

/-- Two prescribed nonzero physical outer directions force a nonzero
scalar times the corresponding dyad. -/
theorem dyad_intersection (M:Mat3 K) (a r:Vec3 K)
    (ha:a≠0) (hr:r≠0) (hM:M≠0)
    (hL:∃b:Vec3 K,M=dyad a b) (hR:∃d:Vec3 K,M=dyad d r):
    ∃c:K,c≠0∧M=c • dyad a r:=by
  obtain ⟨b,hb⟩:=hL
  obtain ⟨d,hd⟩:=hR
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ha
  change a i≠0 at hi
  let c:=d i/a i
  have hb':b=c • r:=by
    funext j
    have he:=congrFun (congrFun (hb.symm.trans hd) i) j
    change a i*b j=d i*r j at he
    change b j=c*r j
    dsimp [c]
    apply mul_left_cancel₀ hi
    rw [he]
    field_simp [hi]
  refine ⟨c,?_,?_⟩
  · intro hz
    apply hM
    rw [hb,hb',hz,zero_smul]
    simp [dyad]
  · rw [hb,hb']
    ext i j;simp [dyad,Matrix.vecMulVec_apply] <;> ring

theorem dyad_cross_dot_zero (a b c d:Vec3 K) (ha:a≠0) (hd:d≠0)
    (h:dyad a b*dyad c d=0):dotProduct b c=0:=by
  rw [dyad_mul] at h
  exact (smul_eq_zero.mp h).resolve_right (dyad_ne_zero a d ha hd)

#print axioms atom_held_product
#print axioms atom_held_cross_zero
#print axioms atom_held_own
#print axioms atom_held_left_dyad
#print axioms atom_held_right_dyad
#print axioms dyad_intersection
#print axioms dyad_cross_dot_zero
end M3Weighted233

/-! Canonical source body: Weighted233ReciprocalFacts -/

/-! Uniform literal station membership and reciprocal product APIs
for the fourteen specifically assigned residual233 labels. These
are consequences of the actual normalized tests, not additional
coordinate assumptions. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns233}

def ACtest (j:Fin 2):Mat3 K:=dyad (aColStd j) (aRowStd j)
def BCtest (a:K) (j:Fin 3):Mat3 K:=dyad ((Tcol a).col j) (Bmat.row j)
def CCtest (j:Fin 3):Mat3 K:=dyad (basisE j) (basisE j)

theorem basisE_ne (j:Fin 3):(basisE j:Vec3 K)≠0:=by
  intro h;have hh:=congrFun h j
  simp [basisE] at hh
theorem aCol_ne (j:Fin 2):(aColStd j:Vec3 K)≠0:=basisE_ne _
theorem aRow_ne (j:Fin 2):(aRowStd j:Vec3 K)≠0:=by
  intro h;have hh:=congrFun h (0:Fin 3)
  fin_cases j <;>simp [aRowStd] at hh
theorem BRow_ne (j:Fin 3):((Bmat:Mat3 K).row j)≠0:=by
  fin_cases j
  · intro h;have hh:=congrFun h (0:Fin 3);simp [Bmat,Matrix.row] at hh
  · intro h;have hh:=congrFun h (1:Fin 3);simp [Bmat,Matrix.row] at hh
  · intro h;have hh:=congrFun h (0:Fin 3);simp [Bmat,Matrix.row] at hh
theorem TColumn_ne (a:K) (j:Fin 3):((Tcol a).col j)≠0:=by
  fin_cases j
  · intro h;have hh:=congrFun h (1:Fin 3);simp [Tcol,Matrix.col] at hh
  · intro h;have hh:=congrFun h (0:Fin 3);simp [Tcol,Matrix.col] at hh
  · intro h;have hh:=congrFun h (0:Fin 3);simp [Tcol,Matrix.col] at hh

namespace Labeling233
variable (L:Labeling233 F)

theorem designated_mem (l:Fin 14) (b j:Nat) (hb:b<3) (hj:j<ns233.size b):
    L.designated l∈F.supports b j↔labAt (label233 l) b=j:=by
  have hs:∀a<3,ns233.size a≤5:=by
    intro a ha;have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;>decide
  rw [←F.label_mem hs b j (L.designated l) hb hj,L.correct]

end Labeling233
namespace Normal233
variable (N:Normal233 (K:=K) F) (L:Labeling233 F)
def U (l:Fin 14):Mat3 K:=N.T.U (L.designated l)
def V (l:Fin 14):Mat3 K:=N.T.V (L.designated l)
def W (l:Fin 14):Mat3 K:=N.T.W (L.designated l)

theorem card_A (j:Fin 2):(activeSlice N.T.rotate (ACtest (K:=K) j)).card=3:=by
  rw [ACtest,N.A_support]; exact F.size3 0 j (by decide) j.isLt
theorem card_B (j:Fin 3):(activeSlice N.T.rotate.rotate (BCtest N.a j)).card=3:=by
  rw [BCtest,N.B_support]; exact F.size3 1 j (by decide) j.isLt
theorem card_C (j:Fin 3):(activeSlice N.T (CCtest (K:=K) j)).card=3:=by
  rw [CCtest,N.C_support]; exact F.size3 2 j (by decide) j.isLt

theorem mem_A (l:Fin 14) (j:Fin 2) (h:labAt (label233 l) 0=j):
    L.designated l∈activeSlice N.T.rotate (ACtest (K:=K) j):=by
  rw [ACtest,N.A_support];exact (L.designated_mem l 0 j (by decide) j.isLt).mpr h
theorem mem_B (l:Fin 14) (j:Fin 3) (h:labAt (label233 l) 1=j):
    L.designated l∈activeSlice N.T.rotate.rotate (BCtest N.a j):=by
  rw [BCtest,N.B_support];exact (L.designated_mem l 1 j (by decide) j.isLt).mpr h
theorem mem_C (l:Fin 14) (j:Fin 3) (h:labAt (label233 l) 2=j):
    L.designated l∈activeSlice N.T (CCtest (K:=K) j):=by
  rw [CCtest,N.C_support];exact (L.designated_mem l 2 j (by decide) j.isLt).mpr h

theorem U_ne (hI:Fintype.card I≤21) (l:Fin 14):N.U L l≠0:=
  minimal_U_nonzero (exact_minimal21 N.exact hI) _
theorem V_ne (hI:Fintype.card I≤21) (l:Fin 14):N.V L l≠0:=
  minimal_U_nonzero (minimal_rotate (exact_minimal21 N.exact hI)) _
theorem W_ne (hI:Fintype.card I≤21) (l:Fin 14):N.W L l≠0:=
  minimal_U_nonzero (minimal_rotate (minimal_rotate (exact_minimal21 N.exact hI))) _

theorem U_C (l:Fin 14) (j:Fin 3) (h:labAt (label233 l) 2=j):
    ∃v:Vec3 K,N.U L l=dyad (basisE j) v:=
  atom_held_left_dyad N.exact _ _ (basisE_ne j) (basisE_ne j) (N.card_C j) _
    (N.mem_C L l j h)
theorem V_C (l:Fin 14) (j:Fin 3) (h:labAt (label233 l) 2=j):
    ∃v:Vec3 K,N.V L l=dyad v (basisE j):=
  atom_held_right_dyad N.exact _ _ (basisE_ne j) (basisE_ne j) (N.card_C j) _
    (N.mem_C L l j h)
theorem V_A (l:Fin 14) (j:Fin 2) (h:labAt (label233 l) 0=j):
    ∃v:Vec3 K,N.V L l=dyad (aColStd j) v:=
  atom_held_left_dyad N.exact.rotate _ _ (aCol_ne j) (aRow_ne j) (N.card_A j) _
    (N.mem_A L l j h)
theorem W_A (l:Fin 14) (j:Fin 2) (h:labAt (label233 l) 0=j):
    ∃v:Vec3 K,N.W L l=dyad v (aRowStd j):=
  atom_held_right_dyad N.exact.rotate _ _ (aCol_ne j) (aRow_ne j) (N.card_A j) _
    (N.mem_A L l j h)
theorem W_B (l:Fin 14) (j:Fin 3) (h:labAt (label233 l) 1=j):
    ∃v:Vec3 K,N.W L l=dyad ((Tcol N.a).col j) v:=
  atom_held_left_dyad N.exact.rotate.rotate _ _ (TColumn_ne N.a j) (BRow_ne j) (N.card_B j) _
    (N.mem_B L l j h)
theorem U_B (l:Fin 14) (j:Fin 3) (h:labAt (label233 l) 1=j):
    ∃v:Vec3 K,N.U L l=dyad v (Bmat.row j):=
  atom_held_right_dyad N.exact.rotate.rotate _ _ (TColumn_ne N.a j) (BRow_ne j) (N.card_B j) _
    (N.mem_B L l j h)

theorem Across (l m:Fin 14) (j:Fin 2) (hl:labAt (label233 l) 0=j)
    (hm:labAt (label233 m) 0=j) (hne:l≠m):
    N.V L m*N.W L l=0:=
  atom_held_cross_zero N.exact.rotate _ _ (aCol_ne j) (aRow_ne j) (N.card_A j) _ _
    (N.mem_A L l j hl) (N.mem_A L m j hm) (fun he=>hne (L.injective he))
theorem Bcross (l m:Fin 14) (j:Fin 3) (hl:labAt (label233 l) 1=j)
    (hm:labAt (label233 m) 1=j) (hne:l≠m):
    N.W L m*N.U L l=0:=
  atom_held_cross_zero N.exact.rotate.rotate _ _ (TColumn_ne N.a j) (BRow_ne j) (N.card_B j) _ _
    (N.mem_B L l j hl) (N.mem_B L m j hm) (fun he=>hne (L.injective he))
theorem Ccross (l m:Fin 14) (j:Fin 3) (hl:labAt (label233 l) 2=j)
    (hm:labAt (label233 m) 2=j) (hne:l≠m):
    N.U L m*N.V L l=0:=
  atom_held_cross_zero N.exact _ _ (basisE_ne j) (basisE_ne j) (N.card_C j) _ _
    (N.mem_C L l j hl) (N.mem_C L m j hm) (fun he=>hne (L.injective he))

theorem Aown (l:Fin 14) (j:Fin 2) (hl:labAt (label233 l) 0=j):
    N.T.alpha (ACtest (K:=K) j) (L.designated l) • (N.V L l*N.W L l)=ACtest j:=
  atom_held_own N.exact.rotate _ _ (aCol_ne j) (aRow_ne j) (N.card_A j) _
    (N.mem_A L l j hl)
theorem Bown (l:Fin 14) (j:Fin 3) (hl:labAt (label233 l) 1=j):
    N.T.beta (BCtest N.a j) (L.designated l) • (N.W L l*N.U L l)=BCtest N.a j:=
  atom_held_own N.exact.rotate.rotate _ _ (TColumn_ne N.a j) (BRow_ne j) (N.card_B j) _
    (N.mem_B L l j hl)
theorem Cown (l:Fin 14) (j:Fin 3) (hl:labAt (label233 l) 2=j):
    N.T.gamma (CCtest (K:=K) j) (L.designated l) • (N.U L l*N.V L l)=CCtest j:=
  atom_held_own N.exact _ _ (basisE_ne j) (basisE_ne j) (N.card_C j) _
    (N.mem_C L l j hl)

end Normal233
#print axioms Normal233.U_C
#print axioms Normal233.V_A
#print axioms Normal233.W_B
#print axioms Normal233.Across
#print axioms Normal233.Bcross
#print axioms Normal233.Ccross
#print axioms Normal233.Aown
#print axioms Normal233.Bown
#print axioms Normal233.Cown
end M3Weighted233
