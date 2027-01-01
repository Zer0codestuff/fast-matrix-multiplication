import HinvProjectedBankKernel
import H5RootNativeProjection

/-! Projectively proportional projected literal columns must
already be projectively proportional over the ground field.
Apply the actual symbolic matrix pair theorem to one-column
matrices. No dominance or separability result is needed. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem symbolic_projected_column_nonzero
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (a:Fin 3→K) (ha:a≠0):probeLin probe (sourceConstVec a)≠0 := by
  intro hz
  have hmem:sourceConstVec a∈(probeLin probe).ker:=LinearMap.mem_ker.mpr hz
  rw [probeLin_ker_eq_line _ (symbolicSource_ne_zero K) probe hp he] at hmem
  exact symbolic_constant_not_source_span a ha hmem

theorem projected_column_literal_proportional
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (a b:Fin 3→K) (hb:b≠0)
    (h:probeLin probe (sourceConstVec a)∈(SourceField K)∙probeLin probe (sourceConstVec b)):
    a∈K∙b := by
  let r:Fin 3→K:=Pi.single 0 1
  let A:=Matrix.vecMulVec a r
  let B:=Matrix.vecMulVec b r
  have hB:B≠0:=by
    intro hz
    apply hb
    funext p
    have hh:=congrFun (congrFun hz p) 0
    simpa [B,r,Matrix.vecMulVec_apply] using hh
  obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp h
  have hAB:projectedVBank probe (A.map (sourceEmbedding K))∈
      (SourceField K)∙projectedVBank probe (B.map (sourceEmbedding K)):=by
    refine Submodule.mem_span_singleton.mpr ⟨z,?_⟩
    ext p q
    have hh:=congrFun hz p
    change z*(probeLin probe (sourceConstVec b) p)=probeLin probe (sourceConstVec a) p at hh
    have hmap (x:Fin 3→K):(Matrix.vecMulVec x r).map (sourceEmbedding K)=
        Matrix.vecMulVec (sourceConstVec x) (sourceConstVec r):=by
      ext i j
      simp [sourceConstVec,Matrix.vecMulVec_apply,map_mul]
    change z*((Matrix.of probe)*(B.map (sourceEmbedding K))) p q=
      ((Matrix.of probe)*(A.map (sourceEmbedding K))) p q
    rw [show A=Matrix.vecMulVec a r from rfl,show B=Matrix.vecMulVec b r from rfl,hmap,hmap,
      Matrix.mul_vecMulVec,Matrix.mul_vecMulVec]
    simp only [Matrix.vecMulVec_apply]
    change z*(probeLin probe (sourceConstVec b) p*sourceConstVec r q)=
      probeLin probe (sourceConstVec a) p*sourceConstVec r q
    rw [←mul_assoc,hh]
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (symbolic_projectedBank_prop_literal probe hp he A B hB hAB)
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  funext p
  have hh:=congrFun (congrFun hc p) 0
  simpa [A,B,r,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] using hh

set_option pp.fullNames true
#print axioms symbolic_projected_column_nonzero
#print axioms projected_column_literal_proportional
end M3Integration
