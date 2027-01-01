import Chart730Core
import Chart730Table
import Labeling730
import Labeling730Reindex
import PhysicalNumbering
import Mathlib.Logic.Equiv.Fin.Basic
import RawStation730
import Weighted233StationAxes
import PhysicalAxisFamily
import Floor21Bridge
import HeldTriple730
import AtomPairAxes
import ExactPlaneEight


/- Exact body of Chart630Core.lean; imports hoisted. -/
/-! Explicit physical support order and normalized station tests for 630. -/
open scoped Matrix
namespace M3Low630
open M3Foundation M3Native M3Atoms M3PlaneFilter M3Low223
variable {K:Type*} [Field K]
def A0set630:Finset (Fin 21):={0,5,6}
def A1set630:Finset (Fin 21):={1,4,7}
def B0set630:Finset (Fin 21):={1,2,8}
def B1set630:Finset (Fin 21):={0,3,9}
def C0set630:Finset (Fin 21):={1,3,10}
def C1set630:Finset (Fin 21):={0,4,11}
def C2set630:Finset (Fin 21):={2,5,12}

structure Station630 (T:Tape730 (K:=K)):Prop where
  A0:activeSlice T.rotate (Matrix.vecMulVec vec0 ![0,1,1])=A0set630
  A1:activeSlice T.rotate (Matrix.vecMulVec vec1 ![1,1,0])=A1set630
  B0:activeSlice T.rotate.rotate (Matrix.vecMulVec vec0 vec1)=B0set630
  B1:activeSlice T.rotate.rotate (Matrix.vecMulVec vec1 vec0)=B1set630
  C0:activeSlice T (Matrix.vecMulVec vec0 vecJ)=C0set630
  C1:activeSlice T (Matrix.vecMulVec vec1 vec1)=C1set630
  C2:activeSlice T (Matrix.vecMulVec vec2 vec0)=C2set630
  allA:∀G,CAtom T.rotate G→G=A0set630∨G=A1set630
  allB:∀G,CAtom T.rotate.rotate G→G=B0set630∨G=B1set630
  allC:∀G,CAtom T G→G=C0set630∨G=C1set630∨G=C2set630
end M3Low630

/- Exact body of Labeling630.lean; imports hoisted. -/
/-! Unique assigned-literal indexing of the distinct 630 residual.
All thirteen labels have multiplicity one. -/
namespace M3Low630
open M3Graph
variable {I:Type*} [Fintype I] [DecidableEq I]

def graph630:Graph:=⟨6,29,30⟩
def label630:Fin 13→Label:=
  ![(0,1,1),(1,0,0),(5,0,2),(5,1,0),(1,5,1),(0,5,2),(0,5,5),
    (1,5,5),(5,0,5),(5,1,5),(5,5,0),(5,5,1),(5,5,2)]
def label630List:List Label:=(List.finRange 13).map label630

theorem label630_count_one:∀j:Fin 13,
    ((baseLabels ns223 graph630++singleCompletion ns223 graph630).filter (·==label630 j)).length=1:=by decide

theorem label630_cover:(baseLabels ns223 graph630++singleCompletion ns223 graph630).all
    (fun l=>label630List.contains l)=true:=by decide

theorem label630_injective:Function.Injective label630:=by decide

structure Labeling630 (F:StationFamilies I ns223) where
  designated : Fin 13→I
  injective : Function.Injective designated
  correct : ∀j,F.label (designated j)=label630 j
  covers : ∀x,assigned ns223 (F.label x)=true→∃j,designated j=x

namespace Labeling630

theorem ofGraph (F:StationFamilies I ns223) (hg:F.graph=graph630):Nonempty (Labeling630 F):=by
  classical
  have hs:∀a<3,ns223.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  let L:=F.literal hs
  have hu(j:Fin 13):∃!x:I,F.label x=label630 j ∧ assigned ns223 (label630 j)=true:=
    M3Weighted233.literal_unique_label L hs _ (by rw [hg];exact label630_count_one j)
  let d:Fin 13→I:=fun j=>Classical.choose (hu j)
  have hd(j:Fin 13):F.label (d j)=label630 j:=(Classical.choose_spec (hu j)).1.1
  refine ⟨⟨d,?_,hd,?_⟩⟩
  · intro j k he
    exact label630_injective ((hd j).symm.trans ((congrArg F.label he).trans (hd k)))
  · intro z hz
    have hm:=M3Weighted233.literal_assigned_mem L hs hz
    change F.label z∈baseLabels ns223 F.graph++singleCompletion ns223 F.graph at hm
    rw [hg] at hm
    have hc:=List.all_eq_true.mp label630_cover _ hm
    obtain ⟨j,hj,he⟩:=List.mem_map.mp (List.contains_iff_mem.mp hc)
    exact ⟨j,((Classical.choose_spec (hu j)).2 z ⟨he.symm,by simpa [he] using hz⟩).symm⟩

end Labeling630
#print axioms label630_count_one
#print axioms label630_cover
#print axioms label630_injective
#print axioms Labeling630.ofGraph
end M3Low630

/- Exact body of Labeling630Reindex.lean; imports hoisted. -/
/-! Extend the exact thirteen assigned labels to all twenty-one indices.
The remaining eight labels are the exact complement, not guessed slots. -/
open scoped BigOperators Matrix
namespace M3Low630
open M3Graph M3Foundation M3Native M3Atoms M3Low223
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem extend_designated630 {F:StationFamilies I ns223} (D:Labeling630 F)
    (hI:Fintype.card I=21):
    ∃ e:Fin 21≃I,∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j := by
  classical
  let R:Set I:=Set.range D.designated
  let eA:Fin 13≃R:=Equiv.ofInjective _ D.injective
  let eS:R⊕(Rᶜ:Set I)≃I:=Equiv.Set.sumCompl R
  have hc:=Fintype.card_congr eS
  have hR:=Fintype.card_congr eA
  rw [Fintype.card_fin] at hR
  rw [Fintype.card_sum,←hR,hI] at hc
  have hC:Fintype.card (Rᶜ:Set I)=8:=by omega
  let eC:Fin 8≃(Rᶜ:Set I):=Fintype.equivOfCardEq (by simpa using hC.symm)
  let e:Fin 21≃I:=finSumFinEquiv.symm.trans ((eA.sumCongr eC).trans eS)
  refine ⟨e,?_⟩
  intro j
  change eS ((eA.sumCongr eC) (finSumFinEquiv.symm (Fin.castAdd 8 j)))=D.designated j
  have hpos:(finSumFinEquiv : Fin 13⊕Fin 8 ≃ Fin (13+8)).symm (Fin.castAdd 8 j)=Sum.inl j:=
    finSumFinEquiv_symm_apply_castAdd j
  rw [hpos]
  rfl

def slotSet630 (a i:Nat):Finset (Fin 21):=
  Finset.univ.filter fun j=>if h:j.val<13 then labAt (label630 ⟨j.val,h⟩) a=i else False

theorem slot630A0:slotSet630 0 0=A0set630:=by decide
theorem slot630A1:slotSet630 0 1=A1set630:=by decide
theorem slot630B0:slotSet630 1 0=B0set630:=by decide
theorem slot630B1:slotSet630 1 1=B1set630:=by decide
theorem slot630C0:slotSet630 2 0=C0set630:=by decide
theorem slot630C1:slotSet630 2 1=C1set630:=by decide
theorem slot630C2:slotSet630 2 2=C2set630:=by decide

theorem support_reindex630 {F:StationFamilies I ns223} (D:Labeling630 F)
    (e:Fin 21≃I) (he:∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j)
    (a i:Nat) (ha:a<3) (hi:i<ns223.size a):
    (F.supports a i).map e.symm.toEmbedding=slotSet630 a i:=by
  classical
  have hs:∀a<3,ns223.size a≤5:=by
    intro b hb
    have hh:b=0∨b=1∨b=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  ext j
  have hMap:j∈(F.supports a i).map e.symm.toEmbedding↔e j∈F.supports a i:=by
    constructor
    · intro hm
      obtain ⟨x,hx,hxe⟩:=Finset.mem_map.mp hm
      have hh:e.symm x=j:=hxe
      rw [←hh]; simpa using hx
    · intro hj
      exact Finset.mem_map.mpr ⟨e j,hj,by simp⟩
  rw [hMap,←F.label_mem hs a i (e j) ha hi]
  by_cases hj:j.val<13
  · let jj:Fin 13:=⟨j.val,hj⟩
    have hcast:Fin.castAdd 8 jj=j:=Fin.ext rfl
    have hlabel:F.label (e j)=label630 jj:=by rw [←hcast,he,D.correct]
    simp [slotSet630,hj,hlabel,jj]
  · have hn:¬assigned ns223 (F.label (e j))=true:=by
      intro hx
      obtain ⟨q,hq⟩:=D.covers (e j) hx
      have heq:Fin.castAdd 8 q=j:=e.injective ((he q).trans hq)
      have hh:q.val=j.val:=congrArg Fin.val heq
      omega
    have hnot:labAt (F.label (e j)) a≠i:=by
      intro hEq
      apply hn
      -- assigned is the disjunction of membership in the three valid banks
      have hhas:has ns223 a (F.label (e j))=true:=by simp [has,hEq,hi]
      have hA:a=0∨a=1∨a=2:=by omega
      rcases hA with rfl|rfl|rfl <;> simp [assigned,hhas]
    simp [slotSet630,hj,hnot]


#print axioms extend_designated630
#print axioms support_reindex630
end M3Low630

/- Exact body of RawStation630.lean; imports hoisted. -/
/-! Full physical support normalization before choosing any physical
coordinate bases or rescaling the literal factors. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Graph M3Foundation M3Native M3Atoms M3Weighted233 M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def setsA630 : Fin 2→Finset (Fin 21):=![A0set630,A1set630]
def setsB630 : Fin 2→Finset (Fin 21):=![B0set630,B1set630]
def setsC630 : Fin 3→Finset (Fin 21):=![C0set630,C1set630,C2set630]

theorem slot630A (i:Fin 2):slotSet630 0 i.val=setsA630 i:=by fin_cases i <;> decide
theorem slot630B (i:Fin 2):slotSet630 1 i.val=setsB630 i:=by fin_cases i <;> decide
theorem slot630C (i:Fin 3):slotSet630 2 i.val=setsC630 i:=by fin_cases i <;> decide

theorem reindex630_bank {F:StationFamilies I ns223}
    (D:Labeling630 F) (e:Fin 21≃I) (he:∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (a n:Nat) (ha:a<3) (hn:n=ns223.size a)
    (G:Fin n→Finset (Fin 21)) (hG:∀j,slotSet630 a j.val=G j)
    (hm:∀i,i<ns223.size a→CAtom T (F.supports a i))
    (hc:∀H,CAtom T H→∃i,i<ns223.size a∧F.supports a i=H):
    (∀j,CAtom (reindex730 e T) (G j)) ∧
      ∀H,CAtom (reindex730 e T) H→∃j,G j=H:=by
  constructor
  · intro j
    have hj:j.val<ns223.size a:=hn ▸ j.isLt
    have hh:=reindex730_atom_forward e T _ (hm j.val hj)
    rw [support_reindex630 D e he a j.val ha hj,hG j] at hh
    exact hh
  · intro H hH
    obtain ⟨J,hJ,hje⟩:=reindex730_atom_backward e T H hH
    obtain ⟨i,hi,hF⟩:=hc J hJ
    let j:Fin n:=⟨i,by rwa [hn]⟩
    refine ⟨j,?_⟩
    rw [←hG j,hje,←hF, support_reindex630 D e he a i ha hi]

structure Raw630 (K:Type*) [Field K] where
  T : Tape730 (K:=K)
  exact : T.BrentExact
  A : StationAxes 2 T.rotate setsA630
  B : StationAxes 2 T.rotate.rotate setsB630
  C : StationAxes 3 T setsC630
  coverA : ∀H,CAtom T.rotate H→∃j,setsA630 j=H
  coverB : ∀H,CAtom T.rotate.rotate H→∃j,setsB630 j=H
  coverC : ∀H,CAtom T H→∃j,setsC630 j=H

theorem raw630OfNumbering
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=graph630):Nonempty (Raw630 K):=by
  classical
  have hcard:Fintype.card I=21:=by have hc:=h.1.length_ge_twenty_one;omega
  let D:=Classical.choice (Labeling630.ofGraph N.family hg)
  obtain ⟨e,he⟩:=extend_designated630 D hcard
  let fr:=N.axisFrameWithCover h 1 2 (by decide) (by decide) (by decide)
  let S:=reindex730 e fr.val.T
  obtain ⟨hA,hAc⟩:=reindex630_bank D e he fr.val.T.rotate 0 2 (by decide) rfl
    setsA630 slot630A (fun i hi=>fr.val.atomA i hi) fr.property.1
  obtain ⟨hB,hBc⟩:=reindex630_bank D e he fr.val.T.rotate.rotate 1 2 (by decide) rfl
    setsB630 slot630B (fun i hi=>fr.val.atomK i hi) fr.property.2.1
  obtain ⟨hC,hCc⟩:=reindex630_bank D e he fr.val.T 2 3 (by decide) rfl
    setsC630 slot630C (fun i hi=>fr.val.atomD i hi) fr.property.2.2
  exact ⟨⟨S,reindex730_exact fr.val.minimal.1 e,axesOfAtoms S.rotate setsA630 hA,
    axesOfAtoms S.rotate.rotate setsB630 hB,axesOfAtoms S setsC630 hC,hAc,hBc,hCc⟩⟩


theorem raw630_of_canonical
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=⟨6,30,27⟩):Nonempty (Raw630 K):=by
  have hm:graph630∈Graph.orbit ns223 N.family.graph:=by rw [hg]; decide
  obtain ⟨N',hN'⟩:=N.orbit_has_numbering graph630 hm
  exact raw630OfNumbering N' h hI hN'

#print axioms raw630_of_canonical

#print axioms raw630OfNumbering
end M3Low630

/- Exact body of RawGeometry630.lean; imports hoisted. -/
/-! Raw physical station frames and interaction trees in residual 730. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

structure RawGeometry630 (R:Raw630 K) : Prop where
  AcolLI : LinearIndependent K R.A.col
  ArowLI : LinearIndependent K R.A.row
  BcolLI : LinearIndependent K R.B.col
  BrowLI : LinearIndependent K R.B.row
  CcolLI : LinearIndependent K R.C.col
  CrowLI : LinearIndependent K R.C.row
  AC : ∀ i j,dotProduct (R.A.row i) (R.C.col j)=0 ↔ Disjoint (setsA630 i) (setsC630 j)
  BA : ∀ i j,dotProduct (R.B.row i) (R.A.col j)=0 ↔ Disjoint (setsB630 i) (setsA630 j)
  CB : ∀ i j,dotProduct (R.C.row i) (R.B.col j)=0 ↔ Disjoint (setsC630 i) (setsB630 j)

theorem raw630_geometry (R:Raw630 K):RawGeometry630 R:=by
  classical
  have hmin:=exact_minimal21 R.exact (by simp)
  have hAinj:Function.Injective setsA630:=by decide
  have hBinj:Function.Injective setsB630:=by decide
  have hCinj:Function.Injective setsC630:=by decide
  have hA3:∀j,(setsA630 j).card=3:=by decide
  have hB3:∀j,(setsB630 j).card=3:=by decide
  have hC3:∀j,(setsC630 j).card=3:=by decide
  have hAc:=two_atom_columns_independent (minimal_rotate hmin) (by simp)
    (exact_point_capacity3 R.exact.rotate (by simp)) setsA630 hAinj
    R.A.col R.A.row R.A.colNZ R.A.rowNZ hA3 R.A.support
  have hAr:=two_atom_rows_independent (minimal_rotate hmin) (by simp)
    (exact_point_capacity3 R.exact.rotate.reverse.rotate (by simp)) setsA630 hAinj
    R.A.col R.A.row R.A.colNZ R.A.rowNZ hA3 R.A.support
  have hBc:=two_atom_columns_independent (minimal_rotate (minimal_rotate hmin)) (by simp)
    (exact_point_capacity3 R.exact.rotate.rotate (by simp)) setsB630 hBinj
    R.B.col R.B.row R.B.colNZ R.B.rowNZ hB3 R.B.support
  have hBr:=two_atom_rows_independent (minimal_rotate (minimal_rotate hmin)) (by simp)
    (exact_point_capacity3 R.exact.rotate.rotate.reverse.rotate (by simp)) setsB630 hBinj
    R.B.col R.B.row R.B.colNZ R.B.rowNZ hB3 R.B.support
  obtain ⟨hCc,hCr⟩:=station_complete_independent hmin (by simp) R.C hC3 hCinj
  refine ⟨hAc,hAr,hBc,hBr,hCc,hCr,?_,?_,?_⟩
  · intro i j
    exact station_pair_zero_iff R.exact R.C R.A hC3 j i
  · intro i j
    exact station_pair_zero_iff R.exact.rotate R.A R.B hA3 j i
  · intro i j
    let C':StationAxes 3 R.T.rotate.rotate.rotate setsC630:=R.C
    exact station_pair_zero_iff R.exact.rotate.rotate R.B C' hB3 j i

theorem raw630_AB_tree (R:Raw630 K) (G:RawGeometry630 R):
    dotProduct (R.B.row 0) (R.A.col 0)=0 ∧
    dotProduct (R.B.row 0) (R.A.col 1)≠0 ∧
    dotProduct (R.B.row 1) (R.A.col 0)≠0 ∧
    dotProduct (R.B.row 1) (R.A.col 1)=0:=by
  exact ⟨(G.BA 0 0).mpr (by decide),
    fun h=>(show ¬Disjoint (setsB630 0) (setsA630 1) by decide) ((G.BA 0 1).mp h),
    fun h=>(show ¬Disjoint (setsB630 1) (setsA630 0) by decide) ((G.BA 1 0).mp h),
    (G.BA 1 1).mpr (by decide)⟩

theorem raw630_CA_tree (R:Raw630 K) (G:RawGeometry630 R):
    dotProduct (R.A.row 0) (R.C.col 0)=0 ∧
    dotProduct (R.A.row 0) (R.C.col 1)≠0 ∧
    dotProduct (R.A.row 0) (R.C.col 2)≠0 ∧
    dotProduct (R.A.row 1) (R.C.col 0)≠0 ∧
    dotProduct (R.A.row 1) (R.C.col 1)≠0 ∧
    dotProduct (R.A.row 1) (R.C.col 2)=0:=by
  exact ⟨(G.AC 0 0).mpr (by decide),
    fun h=>(show ¬Disjoint (setsA630 0) (setsC630 1) by decide) ((G.AC 0 1).mp h),
    fun h=>(show ¬Disjoint (setsA630 0) (setsC630 2) by decide) ((G.AC 0 2).mp h),
    fun h=>(show ¬Disjoint (setsA630 1) (setsC630 0) by decide) ((G.AC 1 0).mp h),
    fun h=>(show ¬Disjoint (setsA630 1) (setsC630 1) by decide) ((G.AC 1 1).mp h),
    (G.AC 1 2).mpr (by decide)⟩

theorem raw630_BC_tree (R:Raw630 K) (G:RawGeometry630 R):
    dotProduct (R.C.row 0) (R.B.col 0)≠0 ∧
    dotProduct (R.C.row 0) (R.B.col 1)≠0 ∧
    dotProduct (R.C.row 1) (R.B.col 0)=0 ∧
    dotProduct (R.C.row 1) (R.B.col 1)≠0 ∧
    dotProduct (R.C.row 2) (R.B.col 0)≠0 ∧
    dotProduct (R.C.row 2) (R.B.col 1)=0:=by
  exact ⟨fun h=>(show ¬Disjoint (setsC630 0) (setsB630 0) by decide) ((G.CB 0 0).mp h),
    fun h=>(show ¬Disjoint (setsC630 0) (setsB630 1) by decide) ((G.CB 0 1).mp h),
    (G.CB 1 0).mpr (by decide),
    fun h=>(show ¬Disjoint (setsC630 1) (setsB630 1) by decide) ((G.CB 1 1).mp h),
    fun h=>(show ¬Disjoint (setsC630 2) (setsB630 0) by decide) ((G.CB 2 0).mp h),
    (G.CB 2 1).mpr (by decide)⟩

#print axioms raw630_geometry
#print axioms raw630_AB_tree
#print axioms raw630_CA_tree
#print axioms raw630_BC_tree
end M3Low630
