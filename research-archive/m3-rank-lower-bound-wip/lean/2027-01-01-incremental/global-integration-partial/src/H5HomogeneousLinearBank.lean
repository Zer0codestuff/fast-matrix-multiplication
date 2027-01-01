import HinvHomogeneousDimension
import HinvProjectedBankKernel
import Mathlib.Algebra.Algebra.Tower

/-! The three source variables span the entire homogeneous
degree-one polynomial space, and each nonzero rational scalar
times this space has dimension three over the literal field. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

abbrev SourceLinearPolys (K:Type*) [Field K]:=homogeneousSubmodule (Fin 3) K 1

def sourcePolynomialEmbeddingLin (K:Type*) [Field K]:
    MvPolynomial (Fin 3) K→ₗ[K]SourceField K:=
  (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (SourceField K)).toLinearMap

theorem sourcePolynomialEmbeddingLin_injective (K:Type*) [Field K]:
    Function.Injective (sourcePolynomialEmbeddingLin K):=
  IsFractionRing.injective (MvPolynomial (Fin 3) K) (SourceField K)

def sourceLinearVariable (i:Fin 3):SourceLinearPolys K:=
  ⟨MvPolynomial.X i,isHomogeneous_X K i⟩

theorem sourceLinearVariable_independent (K:Type*) [Field K]:
    LinearIndependent K (sourceLinearVariable (K:=K)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hh:=congrArg (fun p:SourceLinearPolys K=>(p.val).coeff (Finsupp.single j 1)) hc
  change (∑i:Fin 3,c i • MvPolynomial.X i).coeff (Finsupp.single j 1)=0 at hh
  simp [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,MvPolynomial.coeff_X,Finsupp.single_eq_single_iff] at hh
  exact hh

theorem sourceLinearPolys_dim (K:Type*) [Field K]:
    Module.finrank K (SourceLinearPolys K)=3 := by
  rw [homogeneous_dimension]
  decide

theorem sourceLinearVariable_span (K:Type*) [Field K]:
    Submodule.span K (Set.range (sourceLinearVariable (K:=K)))=⊤ := by
  letI : Module.Finite K (SourceLinearPolys K):=homogeneous_finite 3 1
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (sourceLinearVariable_independent K),Fintype.card_fin,sourceLinearPolys_dim]

def sourceLinearProduct (f:SourceField K):SourceLinearPolys K→ₗ[K]SourceField K:=
  (LinearMap.mulLeft K f).comp ((sourcePolynomialEmbeddingLin K).comp (SourceLinearPolys K).subtype)

theorem sourceLinearProduct_apply (f:SourceField K) (p:SourceLinearPolys K):
    sourceLinearProduct f p=f*algebraMap (MvPolynomial (Fin 3) K) (SourceField K) p.val := rfl

theorem sourceLinearProduct_injective (f:SourceField K) (hf:f≠0):
    Function.Injective (sourceLinearProduct f) := by
  intro p q he
  apply Subtype.ext
  apply IsFractionRing.injective (MvPolynomial (Fin 3) K) (SourceField K)
  rw [sourceLinearProduct_apply,sourceLinearProduct_apply] at he
  exact mul_left_cancel₀ hf he

theorem sourceLinearProduct_dim (f:SourceField K) (hf:f≠0):
    Module.finrank K (sourceLinearProduct f).range=3 := by
  letI : Module.Finite K (SourceLinearPolys K):=homogeneous_finite 3 1
  rw [LinearMap.finrank_range_of_inj (sourceLinearProduct_injective f hf),sourceLinearPolys_dim]

theorem sourceLinearProduct_span (f:SourceField K):
    (sourceLinearProduct f).range=Submodule.span K (Set.range fun i:Fin 3=>f*symbolicSource K i) := by
  rw [←Submodule.map_top,←sourceLinearVariable_span K,Submodule.map_span,←Set.range_comp]
  rfl

end M3Integration
#print axioms M3Integration.sourcePolynomialEmbeddingLin_injective
#print axioms M3Integration.sourceLinearVariable_independent
#print axioms M3Integration.sourceLinearVariable_span
#print axioms M3Integration.sourceLinearProduct_dim
#print axioms M3Integration.sourceLinearProduct_span
