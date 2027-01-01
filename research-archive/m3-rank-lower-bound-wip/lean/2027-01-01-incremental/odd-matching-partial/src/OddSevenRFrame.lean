import OddSevenRStationaryData
import OddSevenRStationaryCount
import OddFrameOldCCount

/-! Four exact relation-closed groups (three triples and one quartet)
carry two-dimensional literal selector planes. Unlike the plane-eight
frame, no equality of all group cardinalities is imposed. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OddSevenRStationaryData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)} {D:OddPlaneSevenData T r J} (E:OddSevenRStationaryData D)
noncomputable def tags:Finset K:=(M3PlaneFilter.fibreValues E.τ).erase E.fresh
noncomputable def group (l:K):Finset (Fin 21):=groupLabels J E.τ l
noncomputable def n (l:K):Nat:=Module.finrank K (exteriorBeta T r (E.group l)).range
end OddSevenRStationaryData

structure SevenFourRows666 {T:Tape} {r:V} {I₀:Finset (Fin 21)}
    {D:OddPlaneSevenData T r (Finset.univ\I₀)} (E:OddSevenRStationaryData D) where
  enum : Fin 4≃{l // l∈E.tags}
  w : Fin 4→V
  b : Fin 4→V
  wNZ : ∀j,w j≠0
  bNZ : ∀j,b j≠0
  groupCard : ∀j,3≤(E.group (enum j).val).card∧(E.group (enum j).val).card≤4
  group_Urank666 : ∀j,Module.finrank K (activeU T (E.group (enum j).val))=2
  rowLine : ∀j i,i∈E.group (enum j).val→wRow T r i∈K∙w j
  selSection : ∀j,alphaSection T (Finset.univ\I₀) E.τ (enum j).val=
    ((dotLin (b j)).ker).map (outerRightLin (P:=Fin 3) (w j))
  outsideLine : ∀j (i:{i // i∈Finset.univ\I₀}),E.τ i≠(enum j).val→
    Matrix.vecMul (w j) (T.U i.val)∈K∙b j

theorem seven_four_rows666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (D:OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀)) (E:OddSevenRStationaryData D)
    (hc:E.tags.card=4) (hn:∀l∈E.tags,E.n l≤2):
    Nonempty (SevenFourRows666 E):=by
  classical
  let T:=R.T
  let r:V:=basisE 2
  let J:=Finset.univ\I₀
  let e:Fin 4≃{l // l∈E.tags}:=(Fintype.equivFinOfCardEq (by simpa using hc)).symm
  have hr:r≠0:=oddBasisNZ _
  have hzero:∀i∉J,wRow T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  have hmass(l:K) (hl:l∈E.tags):Module.finrank K (activeU T (E.group l))=2:=by
    have hu:=map_fibre_rank (bankMap (K:=K) (fun i:{i // i∈J}=>T.U i)) E.τ l
    change Module.finrank K ((fibreSupported E.τ l).map (bankMap _))+
      Module.finrank K ↥(exteriorRelations T J⊓fibreSupported E.τ l)=Nat.card {j // E.τ j=l} at hu
    rw [fibre_U_image,←groupLabels_card J E.τ l] at hu
    -- Exact rank on the relation fibre is part of the checked mass
    -- construction; alternatively obtain through the stored equality.
    have he:=E.groupRankExact l hl
    have hm:=E.massBounds l hl
    change Module.finrank K (activeU T (E.group l))+Module.finrank K ↥(exteriorRelations T J⊓fibreSupported E.τ l)=(E.group l).card at hu
    change Module.finrank K ↥(exteriorRelations T J⊓fibreSupported E.τ l)=E.n l at he
    change (E.group l).card=E.n l+2 at hm
    omega
  have hsel (j:Fin 4):∃w b:V,w≠0∧b≠0∧
      (∀i∈E.group (e j).val,wRow T r i∈K∙w)∧
      alphaSection T J E.τ (e j).val=((dotLin b).ker).map (outerRightLin (P:=Fin 3) w)∧
      ∀i:{i // i∈J},E.τ i≠(e j).val→Matrix.vecMul w (T.U i.val)∈K∙b:=by
    let l:K:=(e j).val
    have hl:l∈E.tags:=(e j).property
    obtain ⟨w,hw,hLine⟩:=E.groupLine l hl
    have hsec:Module.finrank K (alphaSection T J E.τ l)=2:=by
      rw [alphaSection_rank R.exact r hr J hzero E.τ l (fun z hz=>E.relClosed l z hz)]
      exact hmass l hl
    obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
    have hsub:=alphaSection_common_row R.exact r s0 hs0 J hzero E.τ l w hLine
    obtain ⟨b,hb,hN,he⟩:=rowpoint_section_normal666 w hw _ hsub hsec
    exact ⟨w,b,hw,hb,hLine,he,fun i hi=>section_outside_row_line666 J E.τ l w b hN i hi⟩
  choose w b hw hb hLine hSec hOutside using hsel
  have hcard(j:Fin 4):3≤(E.group (e j).val).card∧(E.group (e j).val).card≤4:=by
    have he:=E.massBounds _ (e j).property
    have hp:=E.groupRankPositive _ (e j).property
    have hu:=hn _ (e j).property
    change (E.group (e j).val).card=E.n (e j).val+2 at he
    change 1≤E.n (e j).val at hp
    omega
  exact ⟨⟨e,w,b,hw,hb,hcard,fun j=>hmass _ (e j).property,hLine,hSec,hOutside⟩⟩

#print axioms seven_four_rows666
end M3Odd222
