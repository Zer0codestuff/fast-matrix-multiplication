import OneStationPhysicalChart
import SharpAllLowActiveCount

/-! The exact total active support of a one-station cubic chart is
its station union the active pair coordinates. In a fixed all-low
chart it therefore has 15 or 16 labels by the universal n17 theorem. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def stationChartSupport {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {eta:Fin 3→K}{G:Finset I}{j0:I}{Cstar:MatThree K}
    (D:StationCubicChart T eta G j0 Cstar):Finset I:=G∪Finset.univ.filter (fun i=>D.d0 i≠0∨D.d1 i≠0)

theorem station_chart_total_supported
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {eta:Fin 3→K}{j0:I}{Cstar:MatThree K}
    (D:StationCubicChart T eta (activeSlice T Cstar) j0 Cstar) :
    supported T (stationChartSupport D) (T.physicalE eta) := by
  intro C hC i hi
  let f:MatThree K→ₗ[K]K:=(LinearMap.proj i).comp T.gammaLin
  have hStar:T.gamma Cstar i=0:=by
    by_contra hn
    exact hi (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))
  have hpair:D.d0 i=0∧D.d1 i=0 := by
    by_contra hn
    have hh:D.d0 i≠0∨D.d1 i≠0:=by tauto
    exact hi (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)))
  have h0:Submodule.span K (Set.range D.C)≤f.ker:=Submodule.span_le.mpr
    (by rintro _ ⟨j,rfl⟩;exact D.zeroCoordinates i hpair.1 hpair.2 j)
  have h1:K∙Cstar≤f.ker:=(Submodule.span_singleton_le_iff_mem _ _).mpr hStar
  have hh:=sup_le h0 h1
  rw [D.nativeFive] at hh
  exact hh hC

theorem station_chart_allLow_count
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I=21)
    {eta:Fin 3→K}{j0:I}{a r:Fin 3→K} (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (D:StationCubicChart T eta (activeSlice T (Matrix.vecMulVec a r)) j0 (Matrix.vecMulVec a r))
    (he:Module.finrank K (T.conductorE eta)=5)
    (hLow:∀ i,i∉activeSlice T (Matrix.vecMulVec a r)→(D.d0 i≠0∨D.d1 i≠0)→
      ∃ (x y:Fin 3→K),T.U i=Matrix.vecMulVec x y) :
    (stationChartSupport D).card=15∨(stationChartSupport D).card=16 := by
  let G:=stationChartSupport D
  have hU(i:I):i∈G→∃ (x y:Fin 3→K),T.U i=Matrix.vecMulVec x y := by
    intro hi
    by_cases hstar:i∈activeSlice T (Matrix.vecMulVec a r)
    · have hbank:=rankOne_support3_bank h a r ha hr (by decide) h3
      have hm:T.U i∈pointBank a:=hbank ▸ activeU_mem T _ i hstar
      obtain ⟨b,hb⟩:=pointBank_outer_exists a (T.U i) hm
      exact ⟨a,b,hb⟩
    · have hpair: D.d0 i≠0∨D.d1 i≠0:=(Finset.mem_filter.mp ((Finset.mem_union.mp hi).resolve_left hstar)).2
      exact hLow i hstar hpair
  have hAll:∀ i:I,∃ x y:Fin 3→K,i∈G→T.U i=Matrix.vecMulVec x y := by
    intro i
    by_cases hiG:i∈G
    · obtain ⟨x,y,hxy⟩:=hU i hiG
      exact ⟨x,y,fun _=>hxy⟩
    · exact ⟨0,0,fun h=>False.elim (hiG h)⟩
  choose x y hxy using hAll
  exact exact_allLow_active_count_fifteen_or_sixteen T h hi (T.physicalE eta) ((h.finrank_physicalE eta).trans he) G
    (station_chart_total_supported D) x y hxy

set_option pp.fullNames true
#print axioms station_chart_total_supported
#print axioms station_chart_allLow_count
end M3Integration
