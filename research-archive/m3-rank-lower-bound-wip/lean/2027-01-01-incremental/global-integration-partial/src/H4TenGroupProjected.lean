import H4SingletonProjected
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem ten_node_singleton_literal_columns_same_ray
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (B:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K))
    (g:I→Fin 10) (w sigma:I→SourceField K) (t:Fin 10→SourceField K) (ht:Function.Injective t)
    (v:Fin 10→Fin 2→SourceField K)
    (hv:∀j,v j=(fun p=>alignedGroupRow (symbolicTape T) (probe p) B g w sigma j 0))
    (hvn:v≠0) (hm:∀k:Fin 9,∑j:Fin 10,(t j)^k.val • v j=0)
    (G:Finset (Fin 10)) (hG:G.Nonempty) (i:Fin 10→I)
    (hSingle:∀j∈G,activeGroup g w j={i j}) (hs:∀j∈G,sigma (i j)≠0)
    (c r:Fin 10→Fin 3→K) (hc:∀j∈G,c j≠0)
    (tau:Fin 10→SourceField K) (htau:∀j∈G,tau j≠0)
    (hV:∀j∈G,T.V (i j)=Matrix.vecMulVec (c j) (r j))
    (hR:∀j∈G,B (sourceConstVec (r j))=tau j • affineQuad (t j)):
    ∃a:Fin 3→K,a≠0∧∀j∈G,c j∈K∙a := by
  obtain ⟨k,hk⟩:=hG
  obtain ⟨ω,z,hz,hω,hv'⟩:=ten_node_projected_vector_moments t ht v hvn hm
  let s:Fin 10→SourceField K:=fun j=>w (i j)*sigma (i j)*tau j
  have hs0(j:Fin 10)(hj:j∈G):s j≠0:=by
    have hmem:i j∈activeGroup g w j:=by rw [hSingle j hj];simp
    exact mul_ne_zero (mul_ne_zero ((activeGroup_mem g w j _).mp hmem).2 (hs j hj)) (htau j hj)
  have hvj(j:Fin 10)(hj:j∈G):v j=s j • probeLin probe (sourceConstVec (c j)):=by
    rw [hv]
    apply singleton_passive_reference_coefficient (symbolicTape T) probe B g w sigma j (i j)
      (hSingle j hj) (sourceConstVec (c j)) (sourceConstVec (r j)) (tau j) (t j) _ (hR j hj)
    change (T.V (i j)).map (sourceEmbedding K)=_
    rw [hV j hj]
    ext p q
    simp [sourceConstVec,Matrix.vecMulVec_apply,map_mul]
  refine ⟨c k,hc k hk,?_⟩
  intro j hj
  apply projected_column_literal_proportional probe hp he (c j) (c k) (hc k hk)
  have hEq(j:Fin 10)(hj:j∈G):probeLin probe (sourceConstVec (c j))=(ω j/s j) • z:=by
    exact eq_div_smul_of_smul_eq (s j) (ω j) (hs0 j hj) _ _ ((hvj j hj).symm.trans (hv' j))
  rw [hEq j hj,hEq k hk]
  have hq:ω k/s k≠0:=div_ne_zero (hω k) (hs0 k hk)
  refine Submodule.mem_span_singleton.mpr ⟨(ω j/s j)/(ω k/s k),?_⟩
  rw [smul_smul,div_mul_cancel₀ _ hq]

set_option pp.fullNames true
#print axioms ten_node_singleton_literal_columns_same_ray
end M3Integration
