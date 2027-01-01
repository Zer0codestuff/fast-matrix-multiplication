import HinvProjectedResponseGroup
import HinvSymbolicCommonRow

/-! Projection along the rational generic source has exactly its
source line as kernel. Proportional projected literal matrices
therefore reflect to literal proportionality via the wedge minors. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor Module
variable {F:Type*} [Field F]

theorem probeLin_ker_eq_line (eta:Fin 3→F) (heta:eta≠0)
    (probe:Fin 2→Fin 3→F) (hP:LinearIndependent F probe)
    (he:∀j,dotProduct (probe j) eta=0):
    (probeLin probe).ker=F∙eta := by
  have hr:(probeLin probe).range=⊤:=LinearMap.range_eq_top.mpr (independent_probe_surjective probe hP)
  have hd:Module.finrank F (probeLin probe).ker=1:=by
    have hh:=(probeLin probe).finrank_range_add_finrank_ker
    rw [hr,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin,Fintype.card_fin] at hh
    omega
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply LinearMap.mem_ker.mpr
    funext j
    exact he j
  · rw [finrank_span_singleton heta,hd]

theorem projectedBank_col_eq (probe:Fin 2→Fin 3→F) (M:MatThree F) (j:Fin 3):
    (projectedVBank probe M).col j=probeLin probe (M.col j):=by rfl

theorem projectedBank_zero_wedge (eta:Fin 3→F) (heta:eta≠0)
    (probe:Fin 2→Fin 3→F) (hP:LinearIndependent F probe)
    (he:∀j,dotProduct (probe j) eta=0) (M:MatThree F)
    (hM:projectedVBank probe M=0):
    columnWedge eta M=0 := by
  funext k
  rcases k with ⟨p,q,j⟩
  have hz:probeLin probe (M.col j)=0:=by
    rw [←projectedBank_col_eq,hM]
    rfl
  have hK:M.col j∈F∙eta:=by rw [←probeLin_ker_eq_line eta heta probe hP he];exact LinearMap.mem_ker.mpr hz
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hK
  have hcell(q:Fin 3):M q j=c*eta q:=(congrFun hc q).symm
  change eta p*M q j-eta q*M p j=0
  rw [hcell,hcell]
  ring

theorem projectedBank_zero_columns (eta:Fin 3→F) (heta:eta≠0)
    (probe:Fin 2→Fin 3→F) (hP:LinearIndependent F probe)
    (he:∀j,dotProduct (probe j) eta=0) (M:MatThree F)
    (hM:projectedVBank probe M=0):
    ∃ c:Fin 3→F,M=Matrix.vecMulVec eta c := by
  have hex(j:Fin 3):∃ c:F,c • eta=M.col j:=by
    apply Submodule.mem_span_singleton.mp
    rw [←probeLin_ker_eq_line eta heta probe hP he]
    apply LinearMap.mem_ker.mpr
    rw [←projectedBank_col_eq,hM]
    rfl
  choose c hc using hex
  refine ⟨c,?_⟩
  ext p j
  change M p j=eta p*c j
  have hh:=congrFun (hc j) p
  change c j*eta p=M p j at hh
  rw [←hh,mul_comm]

variable {K:Type*} [Field K] [IsAlgClosed K]

theorem symbolic_projectedBank_nonzero
    (probe:Fin 2→Fin 3→SourceField K) (hP:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0) (M:MatThree K) (hM:M≠0):
    projectedVBank probe (M.map (sourceEmbedding K))≠0 := by
  intro hz
  exact symbolic_wedge_nonzero M hM (projectedBank_zero_wedge _ (symbolicSource_ne_zero K) probe hP he _ hz)

theorem symbolic_projectedBank_prop_literal
    (probe:Fin 2→Fin 3→SourceField K) (hP:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (A B:MatThree K) (hB:B≠0)
    (h:projectedVBank probe (A.map (sourceEmbedding K))∈
      (SourceField K)∙projectedVBank probe (B.map (sourceEmbedding K))):
    A∈K∙B := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  let M:=A.map (sourceEmbedding K)-c • B.map (sourceEmbedding K)
  have hM:projectedVBank probe M=0:=by
    rw [map_sub,map_smul,hc,sub_self]
  have hw:=projectedBank_zero_wedge _ (symbolicSource_ne_zero K) probe hP he M hM
  apply symbolic_wedge_prop_literal A B hB
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  funext j
  rcases j with ⟨p,q,r⟩
  have hh:=congrFun hw (p,q,r)
  change symbolicSource K p*(A.map (sourceEmbedding K)-c • B.map (sourceEmbedding K)) q r-
    symbolicSource K q*(A.map (sourceEmbedding K)-c • B.map (sourceEmbedding K)) p r=0 at hh
  change c*(symbolicSource K p*(B.map (sourceEmbedding K)) q r-
    symbolicSource K q*(B.map (sourceEmbedding K)) p r)=
    symbolicSource K p*(A.map (sourceEmbedding K)) q r-
    symbolicSource K q*(A.map (sourceEmbedding K)) p r
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hh
  linear_combination -hh

set_option pp.fullNames true
#print axioms probeLin_ker_eq_line
#print axioms projectedBank_zero_wedge
#print axioms projectedBank_zero_columns
#print axioms symbolic_projectedBank_nonzero
#print axioms symbolic_projectedBank_prop_literal
end M3Integration
