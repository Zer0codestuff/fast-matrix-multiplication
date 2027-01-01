import DefectNormalReduction
import PrimitiveLinearImage
import NormalEvalAffine

import Mathlib.Algebra.Polynomial.Roots

/-! Six distinct projected affine conic nodes force the normal
pencil evaluation minors to vanish identically. The primitive
linear factor proof then gives a constant physical image plane
for every nonzero normal of the enlarged test-space annihilator. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module Polynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem two_vector_relation_minors
    (a b:Fin 3→K) (c d:K) (hcd:c≠0∨d≠0)
    (h:c • a+d • b=0) :
    ∀ p q,a p*b q=b p*a q := by
  intro p q
  have hp:=congrFun h p
  have hq:=congrFun h q
  change c*a p+d*b p=0 at hp
  change c*a q+d*b q=0 at hq
  rcases hcd with hc|hd
  · apply (mul_left_cancel₀ hc)
    linear_combination hp*b q-hq*b p
  · apply (mul_left_cancel₀ hd)
    linear_combination hq*a p-hp*a q

theorem normalPencil_minors_from_six
    (N:Fin 2→MatThree K) (hN:LinearIndependent K N)
    (t:Fin 6→K) (ht:Function.Injective t)
    (hNode:∀ j:Fin 6,∃ c:Fin 2→K,c≠0∧
      (∑ k:Fin 2,c k • N k).transpose.mulVec (affineQuad (t j))=0) :
    ∀ p q i j,normalQuadraticColumns N p i*normalQuadraticColumns N q j=
      normalQuadraticColumns N p j*normalQuadraticColumns N q i := by
  have h01(p q:Fin 3):
      normalQuadraticColumns N p 0*normalQuadraticColumns N q 1=
        normalQuadraticColumns N p 1*normalQuadraticColumns N q 0 := by
    let f:=normalQuadraticColumns N p 0*normalQuadraticColumns N q 1-
      normalQuadraticColumns N p 1*normalQuadraticColumns N q 0
    by_contra hn
    have hf:f≠0:=sub_ne_zero.mpr hn
    have hdeg:f.natDegree≤4:=natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (quadraticPoly_degree_le _ _ _) (quadraticPoly_degree_le _ _ _))
      (natDegree_mul_le_of_le (quadraticPoly_degree_le _ _ _) (quadraticPoly_degree_le _ _ _))
    let S:=Finset.univ.image t
    have hS:S.card=6:=by rw [Finset.card_image_of_injective _ ht,Finset.card_univ,Fintype.card_fin]
    have hsub:S.val⊆f.roots := by
      intro z hz
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (show z∈S from hz)
      obtain ⟨c,hc,hcz⟩:=hNode j
      have hcd:c 0≠0∨c 1≠0:=by
        by_contra! h
        apply hc
        funext i
        fin_cases i <;> simp [h]
      rw [Fin.sum_univ_two,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec] at hcz
      have hh:=two_vector_relation_minors ((N 0).transpose.mulVec (affineQuad (t j)))
        ((N 1).transpose.mulVec (affineQuad (t j))) (c 0) (c 1) hcd hcz p q
      apply (Polynomial.mem_roots hf).mpr
      change f.eval (t j)=0
      simp only [f,Polynomial.eval_sub,Polynomial.eval_mul,normalQuadraticColumns_eval]
      exact sub_eq_zero.mpr hh
    have hh:=Polynomial.card_le_degree_of_subset_roots (Z:=S) hsub
    omega
  intro p q i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01 p q
  · exact (h01 p q).symm
  · rfl

theorem defect_enlarged_normal_commonImage
    (E E':Submodule K (MatThree K)) (hEE':E≤E')
    (hE':Module.finrank K E'=7)
    (F:MatThree K→ₗ[K]Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (t:Fin 6→K) (ht:Function.Injective t)
    (hNode:∀ j:Fin 6,∃ N:MatThree K,N∈frobNormalBank E'∧N≠0∧N.transpose.mulVec (affineQuad (t j))=0) :
    ∃ H:Submodule K (Fin 3→K),Module.finrank K H=2∧
      ∀ X:MatThree K,X∈transposeE (frobNormalBank E')→X≠0→X.mulVecLin.range=H := by
  let L:=frobNormalBank E'
  have hL:Module.finrank K L=2 := by
    have hh:=frobNormalBank_finrank_add E'
    change Module.finrank K L+Module.finrank K E'=9 at hh
    omega
  let B:=Module.finBasisOfFinrankEq K L hL
  let N:Fin 2→MatThree K:=fun j=>(B j).val
  have hN:LinearIndependent K N:=B.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  have hNE:∀ j,N j∈frobNormalBank E := by
    intro j
    apply (mem_frobNormalBank_iff _ _).mpr
    intro C hC
    exact (mem_frobNormalBank_iff E' (N j)).mp (B j).property C (hEE' hC)
  have hnodes:∀ j:Fin 6,∃ c:Fin 2→K,c≠0∧(∑ k:Fin 2,c k • N k).transpose.mulVec (affineQuad (t j))=0 := by
    intro j
    obtain ⟨Y,hY,hY0,hYa⟩:=hNode j
    let y:L:=⟨Y,hY⟩
    let c:Fin 2→K:=fun i=>B.repr y i
    have he:∑ i:Fin 2,c i • N i=Y := by
      have hh:=congrArg (fun z:L=>z.val) (B.sum_repr y)
      simpa only [N,c,Submodule.coe_sum,Submodule.coe_smul] using hh
    have hc:c≠0:=by intro hz;rw [hz] at he;simp at he;exact hY0 he.symm
    exact ⟨c,hc,by rw [he];exact hYa⟩
  have hminor:=normalPencil_minors_from_six N hN t ht hnodes
  obtain ⟨u,c,v,hu,hUV,hdu,hpu,hdv,hliv⟩:=normalPencil_primitive_linear (frobNormalBank E) F hF N hN hNE hminor
  let H:Submodule K (Fin 3→K):=(K∙polynomialCoefficientVector u 0)⊔(K∙polynomialCoefficientVector u 1)
  have hH:Module.finrank K H=2 := by
    have hh:=primitive_linear_product_image u c hu hdu hpu (v 0) (hdv 0) (hliv.ne_zero 0) (N 0)
      (fun p=>hUV p 0)
    exact hh.2
  refine ⟨H,hH,?_⟩
  intro X hX hX0
  obtain ⟨Y,hY,hYX⟩:=hX
  change Y.transpose=X at hYX
  let y:L:=⟨Y,hY⟩
  let z:Fin 2→K:=fun i=>B.repr y i
  have he:∑ i:Fin 2,z i • N i=Y := by
    have hh:=congrArg (fun z:L=>z.val) (B.sum_repr y)
    simpa only [N,z,Submodule.coe_sum,Submodule.coe_smul] using hh
  have hz:z≠0:=by
    intro hh
    rw [hh] at he
    simp at he
    exact hX0 (by rw [←hYX,←he,Matrix.transpose_zero])
  let f:K[X]:=∑ i:Fin 2,z i • v i
  have hf0:f≠0:=by
    intro hh
    apply hz
    exact funext (Fintype.linearIndependent_iff.mp hliv z hh)
  have hf:f.natDegree≤1 := by
    unfold f
    rw [Fin.sum_univ_two]
    exact natDegree_add_le_of_degree_le (natDegree_smul_le _ _ |>.trans (hdv 0)) (natDegree_smul_le _ _ |>.trans (hdv 1))
  have hYpoly(p:Fin 3):quadraticPoly (Y 0 p) (Y 1 p) (Y 2 p)=u p*f := by
    rw [←he,Fin.sum_univ_two]
    unfold f
    rw [Fin.sum_univ_two]
    change quadraticPoly (z 0*N 0 0 p+z 1*N 1 0 p) (z 0*N 0 1 p+z 1*N 1 1 p)
      (z 0*N 0 2 p+z 1*N 1 2 p)=u p*(z 0 • v 0+z 1 • v 1)
    have h0:=hUV p 0
    have h1:=hUV p 1
    change quadraticPoly (N 0 0 p) (N 0 1 p) (N 0 2 p)=_ at h0
    change quadraticPoly (N 1 0 p) (N 1 1 p) (N 1 2 p)=_ at h1
    calc
      _=Polynomial.C (z 0)*quadraticPoly (N 0 0 p) (N 0 1 p) (N 0 2 p)+Polynomial.C (z 1)*quadraticPoly (N 1 0 p) (N 1 1 p) (N 1 2 p) := by
        simp [quadraticPoly,map_add,map_mul]
        ring
      _=_:=by rw [h0,h1,Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul];ring
  have hh:=primitive_linear_product_image u c hu hdu hpu f hf hf0 Y hYpoly
  rw [←hYX]
  exact hh.1

set_option pp.fullNames true
#print axioms two_vector_relation_minors
#print axioms normalPencil_minors_from_six
#print axioms defect_enlarged_normal_commonImage
end M3Integration
