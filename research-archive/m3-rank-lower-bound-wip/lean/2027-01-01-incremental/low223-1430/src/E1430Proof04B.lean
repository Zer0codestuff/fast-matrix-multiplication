import HighSplitSecond
import Chart730Core
import E1430Proof02B


/- Exact body of ExactEightSplit1430.lean; imports hoisted. -/
/-! Adapter from the already verified twin-plane split and the native
five-label rowbank containment. No duplicate stationary proof.
SOURCE-ONLY incremental, do not mix canonical diagnostic declarations. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [DecidableEq I] [DecidableEq K] [Nonempty P]

structure EightSplit1430 (T:MatrixTape K P Q S I) (r:S→K)
    (I₀ L₀:Finset I) where
  G:Fin 2→Finset I
  w:Fin 2→P→K
  card5:∀ j,(G j).card=5
  nonzero:∀ j,w j≠0
  partition:(G 0)∪(G 1)=(Finset.univ\I₀)\L₀
  separate:Disjoint (G 0) (G 1)
  dirs:∀j i,i∈G j→wRow T r i∈K∙w j
  distinct:w 0∉K∙w 1
  rank5:∀ j,Module.finrank K (activeV T (G j))=5
  rowbank:∀ j,rowOnlyBank (P:=Q) (K∙r)≤activeV T (G j)
  companion:∀ j i,i∉I₀→i∉G j→T.U i∈columnBank (dotLin (w j)).ker

theorem eight_split1430 {T:Tape730 (K:=K)} (h:T.IsMinimal)
    (hp:Fintype.card (Fin 3)=3) (hq:Fintype.card (Fin 3)=3) (hs:Fintype.card (Fin 3)=3)
    (hI:Fintype.card (Fin 21)=21)
    (hWcap:PlaneCapacity T.rotate.rotate)
    (hpoint:PointCapacity T.reverse.rotate) (hfull:FullRowFourCapacity T)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (I₀:Finset (Fin 21)) (h8:I₀.card=8)
    (hI₀:∀i∈I₀,wRow T r i=0):
    Nonempty (EightSplit1430 T r I₀ (activeSlice T (Matrix.vecMulVec a r))):=by
  classical
  obtain ⟨D⟩:=saturated_W_plane8_full_split h hp hq hs hI hWcap hpoint hfull
    a r ha hr h3 I₀ h8 hI₀
  have hpart:D.group 0∪D.group 1=(Finset.univ\I₀)\activeSlice T (Matrix.vecMulVec a r):=by
    ext i
    simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and] using D.exterior i
  have hbank:∀j,rowOnlyBank (P:=Fin 3) (K∙r)≤activeV T (D.group j):=by
    intro j
    fin_cases j
    · exact M3High222.group_V_rowbank h.1 ha hr h3 hI₀ D 0 1 (by decide)
    · exact M3High222.group_V_rowbank h.1 ha hr h3 hI₀ D 1 0 (by decide)
  have hdim:∀j,Module.finrank K (activeV T (D.group j))=5:=by
    intro j
    have he:=D.projectedFive j
    rw [sup_eq_right.mpr (hbank j)] at he
    exact he
  refine ⟨⟨D.group,D.normal,D.groupCard,D.normalNonzero,hpart,D.groupDisjoint,D.rowLine,
    D.normalDistinct 0 1 (by decide),hdim,hbank,?_⟩⟩
  intro j i hi hg
  by_cases hiL:i∈activeSlice T (Matrix.vecMulVec a r)
  · have hU:T.U i∈pointBank a:=by
      rw [←rankOne_support3_bank h.1 a r ha hr hq h3]
      exact activeU_mem T _ i hiL
    intro k
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU k)
    rw [←hc]
    exact Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr (D.normalStationZero j))
  · have hh:=Finset.mem_union.mp ((D.exterior i).mpr ⟨hi,hiL⟩)
    fin_cases j
    · exact D.companion 1 0 (by decide) i (hh.resolve_left hg)
    · exact D.companion 0 1 (by decide) i (hh.resolve_right hg)

#print axioms eight_split1430
end M3Low1430

/- Exact body of GroupRowBank1430.lean; imports hoisted. -/
/-! Specialize the verified stationary split adapter to the literal
rowbank and rank-five interfaces in this residual. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem rowbank_of_full_section1430 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:Fin 3→K) {L₀:Finset (Fin 21)} (I₀:Finset (Fin 21)) (hI₀:∀i∈I₀,wRow T r i=0)
    (E:EightSplit1430 T r I₀ L₀)
    (j:Fin 2):rowOnlyBank (P:=Fin 3) (K∙r)≤activeV T (E.G j):=E.rowbank j

theorem stationary_group_rank1430 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:Fin 3→K) (hr:r≠0) {L₀:Finset (Fin 21)} (I₀:Finset (Fin 21)) (hI₀:∀i∈I₀,wRow T r i=0)
    (E:EightSplit1430 T r I₀ L₀)
    (j:Fin 2):Module.finrank K (activeV T (E.G j))=5:=E.rank5 j

#print axioms rowbank_of_full_section1430
#print axioms stationary_group_rank1430
end M3Low1430
