import HinvProjectedBankKernel
import SymbolicLowGroupCapacity

/-! A group whose projected V bank has rank one compresses to one
literal held pair. If a cost-three group survives, it consists of
three independent literal V factors and their projected rank-two
drop forces a full common-row bank. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_group_proj_rank_one_cost
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0) (hV:∀i,T.V i≠0)
    (G:Finset I) (hG:G.Nonempty)
    (hRank:Module.finrank (SourceField K)
      ((heldLiteralSpan (symbolicTape T).V G).map (projectedVBank probe))≤1):
    heldPairCost (symbolicTape T).U (symbolicTape T).V G≤1 := by
  obtain ⟨i0,hi0⟩:=hG
  let L:=(heldLiteralSpan (symbolicTape T).V G).map (projectedVBank probe)
  let v:=projectedVBank probe ((symbolicTape T).V i0)
  have hv:v≠0:=symbolic_projectedBank_nonzero probe hp he (T.V i0) (hV i0)
  have hvL:v∈L:=⟨_,Submodule.subset_span ⟨⟨i0,hi0⟩,rfl⟩,rfl⟩
  have hline:(SourceField K)∙v=L:=by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvL)
    rw [finrank_span_singleton hv]
    exact hRank
  apply (min_le_right _ _).trans
  apply heldLiteralSpan_le_one _ G ((symbolicTape T).V i0)
  intro i hi
  have hmem:projectedVBank probe ((symbolicTape T).V i)∈L:=
    ⟨_,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,rfl⟩
  rw [←hline] at hmem
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp
    (symbolic_projectedBank_prop_literal probe hp he (T.V i) (T.V i0) (hV i0) hmem)
  refine Submodule.mem_span_singleton.mpr ⟨sourceEmbedding K c,?_⟩
  change sourceEmbedding K c • (T.V i0).map (sourceEmbedding K)=(T.V i).map (sourceEmbedding K)
  rw [←hc]
  ext p q
  simp [Matrix.smul_apply,smul_eq_mul,map_mul]

theorem rank_three_projected_common_row
    (V:Fin 3→MatThree K) (hLI:LinearIndependent (SourceField K) (fun i=>(V i).map (sourceEmbedding K)))
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (hRank:Module.finrank (SourceField K)
      (Submodule.span (SourceField K) (Set.range fun i=>projectedVBank probe ((V i).map (sourceEmbedding K))))≤2):
    ∃ r:Fin 3→K,r≠0∧∀i,∃ v:Fin 3→K,V i=Matrix.vecMulVec v r := by
  let F:=SourceField K
  let P: (Fin 3→F)→ₗ[F]Matrix (Fin 2) (Fin 3) F := {
    toFun c:=∑i:Fin 3,c i • projectedVBank probe ((V i).map (sourceEmbedding K))
    map_add' c d:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' c d:=by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum] }
  have hle:P.range≤Submodule.span F (Set.range fun i=>projectedVBank probe ((V i).map (sourceEmbedding K))) := by
    rintro _ ⟨c,rfl⟩
    change (∑i:Fin 3,c i • projectedVBank probe ((V i).map (sourceEmbedding K)))∈Submodule.span F (Set.range fun i=>projectedVBank probe ((V i).map (sourceEmbedding K)))
    exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  have hr:Module.finrank F P.range≤2:=(Submodule.finrank_mono hle).trans hRank
  have hd:=P.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hk:P.ker≠⊥:=by intro hz;rw [hz,finrank_bot] at hd;omega
  obtain ⟨c,hc,hc0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
  let M:MatThree F:=∑i:Fin 3,c i • (V i).map (sourceEmbedding K)
  have hM:M≠0:=by
    intro hz
    exact hc0 (funext fun i=>Fintype.linearIndependent_iff.mp hLI c hz i)
  have hproj:projectedVBank probe M=0:=by
    rw [show M=∑i:Fin 3,c i • (V i).map (sourceEmbedding K) by rfl,map_sum]
    simp only [map_smul]
    exact LinearMap.mem_ker.mp hc
  obtain ⟨f,hf⟩:=projectedBank_zero_columns _ (symbolicSource_ne_zero K) probe hp he M hproj
  have hf0:f≠0:=by intro hz;apply hM;rw [hf,hz,Matrix.vecMulVec_zero]
  have hcols(j:Fin 3):((literalColumnMap V j).map (sourceEmbedding K)).mulVec c=f j • symbolicSource K:=by
    funext p
    have hh:=congrFun (congrFun hf p) j
    change (∑i:Fin 3,sourceEmbedding K (V i p j)*c i)=f j*symbolicSource K p
    simp only [M,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply] at hh
    simpa only [Matrix.map_apply,mul_comm] using hh
  obtain ⟨j,r,hr,hV⟩:=symbolic_common_row_bank V c f hf0 hcols
  exact ⟨r,hr,fun i=>⟨(V i).col j,hV i⟩⟩

theorem symbolic_group_cost_three_common_row
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (hG:G.card≤3)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (hRank:Module.finrank (SourceField K)
      ((heldLiteralSpan (symbolicTape T).V G).map (projectedVBank probe))≤2)
    (hc:3≤heldPairCost (symbolicTape T).U (symbolicTape T).V G):
    ∃ r:Fin 3→K,r≠0∧∀ i∈G,∃ v:Fin 3→K,T.V i=Matrix.vecMulVec v r := by
  let F:=SourceField K
  have hl:3≤Module.finrank F (heldLiteralSpan (symbolicTape T).V G):=hc.trans (min_le_right _ _)
  have hh:=heldLiteralSpan_le_card (symbolicTape T).V G
  change Module.finrank F (heldLiteralSpan (symbolicTape T).V G)≤G.card at hh
  have hGc:G.card=3:=by omega
  let e:Fin 3≃G:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hGc])
  let V:Fin 3→MatThree K:=fun j=>T.V (e j).val
  have hspan:Submodule.span F (Set.range fun j=>(V j).map (sourceEmbedding K))=
      heldLiteralSpan (symbolicTape T).V G:=by
    congr 1
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨e j,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,by change (T.V (e (e.symm i)).val).map (sourceEmbedding K)=(T.V i.val).map (sourceEmbedding K); rw [e.apply_symm_apply]⟩
  have hLI:LinearIndependent F (fun j=>(V j).map (sourceEmbedding K)):=by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    rw [Fintype.card_fin]
    change 3≤Module.finrank F (Submodule.span F (Set.range fun j=>(V j).map (sourceEmbedding K)))
    rw [hspan]
    exact hl
  have hR':Module.finrank F (Submodule.span F (Set.range fun j=>projectedVBank probe ((V j).map (sourceEmbedding K))))≤2:=by
    change Module.finrank F (Submodule.span F (Set.range ((projectedVBank probe) ∘ fun j=>(V j).map (sourceEmbedding K))))≤2
    rw [Set.range_comp,←Submodule.map_span,hspan]
    exact hRank
  obtain ⟨r,hr,hV⟩:=rank_three_projected_common_row V hLI probe hp he hR'
  refine ⟨r,hr,?_⟩
  intro i hi
  obtain ⟨v,hv⟩:=hV (e.symm ⟨i,hi⟩)
  refine ⟨v,?_⟩
  simpa [V] using hv

set_option pp.fullNames true
#print axioms symbolic_group_proj_rank_one_cost
#print axioms rank_three_projected_common_row
#print axioms symbolic_group_cost_three_common_row
end M3Integration
