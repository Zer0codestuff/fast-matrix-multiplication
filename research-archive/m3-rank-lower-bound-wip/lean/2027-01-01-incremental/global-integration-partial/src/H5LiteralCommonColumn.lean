import H5ProjectedCommonColumn

/-! A common projected output line on ordinary full-evaluation
nodes reflects to a literal common columnbank. Projection of
fixed literal columns is projectively injective at the rational
generic source. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem literal_col_ne_zero_of_matrix (V:MatThree K) (hV:V≠0):∃q:Fin 3,V.col q≠0 := by
  by_contra! h
  apply hV
  ext p q
  exact congrFun (h q) p

theorem projected_output_line_literal_common_column
    (V:I→MatThree K) (G:Finset I) (hG:G.Nonempty) (hV:∀i∈G,V i≠0)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (hAnn:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (v:Fin 2→SourceField K) (hv:v≠0)
    (hline:∀i∈G,∀q:Fin 3,probeLin probe (sourceConstVec ((V i).col q))∈SourceField K∙v):
    ∃ c:Fin 3→K,c≠0∧∀i∈G,∃s:Fin 3→K,V i=Matrix.vecMulVec c s := by
  obtain ⟨i0,hi0⟩:=hG
  obtain ⟨q,hq⟩:=literal_col_ne_zero_of_matrix (V i0) (hV i0 hi0)
  let c:Fin 3→K:=(V i0).col q
  let F:=SourceField K
  let p:=probeLin probe (sourceConstVec c)
  have hc:c≠0:=hq
  have hp0:p≠0:=symbolic_projected_column_nonzero probe hp hAnn c hc
  have hpc:p∈F∙v:=hline i0 hi0 q
  have hEq:F∙p=F∙v:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hpc) (by rw [finrank_span_singleton hp0,finrank_span_singleton hv])
  refine ⟨c,hc,?_⟩
  intro i hi
  have hCol(j:Fin 3):(V i).col j∈K∙c:=by
    apply projected_column_literal_proportional probe hp hAnn _ c hc
    rw [hEq]
    exact hline i hi j
  choose s hs using fun j:Fin 3=>Submodule.mem_span_singleton.mp (hCol j)
  refine ⟨s,?_⟩
  ext p q
  have hh:=congrFun (hs q) p
  change s q*c p=V i p q at hh
  exact hh.symm.trans (mul_comm _ _)

set_option pp.fullNames true
#print axioms literal_col_ne_zero_of_matrix
#print axioms projected_output_line_literal_common_column
end M3Integration
