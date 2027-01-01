import PolynomialDyadFrameOpen
import GenericDyadGroups

/-! Projective group coverage transfers from a symbolic polynomial
bank to any rank-open specialization, and is unchanged by nonzero
per-label scaling. These statements require no algebraic geometry. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open MvPolynomial Module
variable {K σ I J:Type*} [Field K] [Finite σ] [Fintype I] [Fintype J] [DecidableEq I]

theorem polynomial_ground_dyad_cover
    (a b:Fin 3→I→MvPolynomial σ K) (eta:σ→K) (rep:J→I)
    (hRank:polynomialFamilyRankStable (polynomialDyadColumns a b) eta)
    (hAct:∀ j,Matrix.vecMulVec (symbolicColumns a (rep j)) (symbolicColumns b (rep j))≠0)
    (hCover:∀ i,Matrix.vecMulVec (symbolicColumns a i) (symbolicColumns b i)=0∨
      ∃ j,Matrix.vecMulVec (symbolicColumns a i) (symbolicColumns b i)∈
        (PolyFraction σ K)∙Matrix.vecMulVec (symbolicColumns a (rep j)) (symbolicColumns b (rep j))) :
    ∀ i,Matrix.vecMulVec (specializedColumns a eta i) (specializedColumns b eta i)=0∨
      ∃ j,Matrix.vecMulVec (specializedColumns a eta i) (specializedColumns b eta i)∈
        K∙Matrix.vecMulVec (specializedColumns a eta (rep j)) (specializedColumns b eta (rep j)) := by
  let W:=polynomialDyadColumns a b
  let w:I→MatThree K:=fun i=>Matrix.vecMulVec (specializedColumns a eta i) (specializedColumns b eta i)
  let ws:I→MatThree (PolyFraction σ K):=fun i=>Matrix.vecMulVec (symbolicColumns a i) (symbolicColumns b i)
  have hWsym(i:I):symbolicColumns W i=flattenThreeDyad (ws i):=polynomialDyad_symbolic_flat a b i
  have hWval(i:I):specializedColumns W eta i=flattenThreeDyad (w i):=polynomialDyad_specialized_flat a b eta i
  have hSAct(j:J):symbolicColumns W (rep j)≠0:=by
    rw [hWsym]
    exact fun hz=>hAct j (flattenThreeDyad.injective (hz.trans (map_zero flattenThreeDyad).symm))
  intro i
  rcases hCover i with hz|⟨j,hj⟩
  · left
    apply flattenThreeDyad.injective
    change flattenThreeDyad (w i)=flattenThreeDyad 0
    rw [←hWval,map_zero]
    apply (polynomial_rankStable_zero_iff W eta hRank i).mpr
    rw [hWsym,show ws i=0 from hz,map_zero]
  · right
    refine ⟨j,(flattenThreeDyad_line_iff _ _).mp ?_⟩
    change flattenThreeDyad (w i)∈K∙flattenThreeDyad (w (rep j))
    rw [←hWval,←hWval]
    apply (polynomial_rankStable_line_iff W eta hRank (rep j) i (hSAct j)).mpr
    rw [hWsym,hWsym]
    exact (flattenThreeDyad_line_iff _ _).mpr hj

theorem dyad_group_cover_card_le {F:Type*} [Field F] [IsAlgClosed F]
    (w:I→MatThree F) (rep:J→I)
    (hCover:∀ i,w i=0∨∃ j,w i∈F∙w (rep j)) : (projectiveGroups w).card≤Fintype.card J := by
  let A:Finset (Submodule F (MatThree F)):=Finset.univ.image (fun j:J=>F∙w (rep j))
  have hsub:projectiveGroups w⊆A:=by
    intro H hH
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hH
    have hi0:w i≠0:=(Finset.mem_filter.mp hi).2
    obtain ⟨j,hj⟩:=(hCover i).resolve_left hi0
    have hj0:w (rep j)≠0:=by intro hz;rw [hz,Submodule.span_zero_singleton,Submodule.mem_bot] at hj;exact hi0 hj
    have hline:F∙w i=F∙w (rep j):=Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hj)
      (by rw [finrank_span_singleton hi0,finrank_span_singleton hj0])
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hline.symm.trans he⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by rw [Finset.card_univ]))

theorem scaled_dyad_group_cover {F:Type*} [Field F]
    (w:I→MatThree F) (c:I→F) (hc:∀ i,c i≠0) (rep:J→I)
    (hCover:∀ i,w i=0∨∃ j,w i∈F∙w (rep j)) :
    ∀ i,c i • w i=0∨∃ j,c i • w i∈F∙(c (rep j) • w (rep j)) := by
  intro i
  rcases hCover i with hz|⟨j,hj⟩
  · left;rw [hz,smul_zero]
  · obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp hj
    right
    refine ⟨j,Submodule.mem_span_singleton.mpr ⟨c i*z/c (rep j),?_⟩⟩
    rw [←hz,smul_smul,smul_smul,div_mul_cancel₀ _ (hc _)]

theorem scaled_dyad_span_eq {F:Type*} [Field F]
    (w:I→MatThree F) (c:I→F) (hc:∀ i,c i≠0) :
    Submodule.span F (Set.range fun i=>c i • w i)=Submodule.span F (Set.range w) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hh:=Submodule.smul_mem (Submodule.span F (Set.range fun i=>c i • w i)) (c i)⁻¹
      (Submodule.subset_span ⟨i,rfl⟩)
    rwa [smul_smul,inv_mul_cancel₀ (hc i),one_smul] at hh

set_option pp.fullNames true
#print axioms polynomial_ground_dyad_cover
#print axioms dyad_group_cover_card_le
#print axioms scaled_dyad_group_cover
#print axioms scaled_dyad_span_eq
end M3Integration
