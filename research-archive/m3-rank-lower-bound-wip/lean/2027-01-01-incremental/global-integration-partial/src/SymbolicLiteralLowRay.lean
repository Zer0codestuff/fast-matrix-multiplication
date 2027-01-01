import RationalChartActive
import ZeroStationSevenGroupExclusion
import SymbolicInactiveBank

/-! At least one high literal must be present in the rational
zero-station chart; five distinct active low directions would force
every literal active U to be low. Hence at most four low directions,
and the exact seven-moment obstruction requires at least eight nodes. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3NoConic MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem literal_low_ray_at_symbolic
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I) (p:Fin 3→K)
    (hp:p≠0) (hU:T.U i∈pointBank p)
    (hnz:((symbolicTape T).U i).mulVec (symbolicSource K)≠0) :
    ∃ s:SourceField K,s≠0∧((symbolicTape T).U i).mulVec (symbolicSource K)=s • sourceConstVec p := by
  have hcol(j:Fin 3):(fun q=>((symbolicTape T).U i) q j)∈(SourceField K)∙sourceConstVec p:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU j)
    refine Submodule.mem_span_singleton.mpr ⟨sourceEmbedding K c,?_⟩
    funext q
    change sourceEmbedding K c*sourceEmbedding K (p q)=sourceEmbedding K (T.U i q j)
    rw [←map_mul]
    exact congrArg (sourceEmbedding K) (congrFun hc q)
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp
    (RationalConic.mulVec_mem_pointBank ((symbolicTape T).U i) (sourceConstVec p) hcol (symbolicSource K))
  exact ⟨s,fun hz=>hnz (by rw [←hs,hz,zero_smul]),hs.symm⟩

set_option pp.fullNames true
#print axioms literal_low_ray_at_symbolic
end M3Integration
