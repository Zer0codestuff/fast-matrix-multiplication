import QuotientPairBlockRank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A zero-free restriction to a fixed nonzero input line has an
invertible two-by-two scalar bottom block. Its entry transpose
is invertible too, giving the common surjectivity premise needed
by the quotient block rank formula. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation Module
variable {K V S:Type*} [Field K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K S]

theorem pairBlock_bottom_full_of_scalar_det
    (A B C D:V→ₗ[K]S) (x:V) (y:S) (a b c d:K)
    (hA:A x=a • y) (hB:B x=b • y) (hC:C x=c • y) (hD:D x=d • y)
    (hdet:a*d-b*c≠0) :
    (K∙y).prod (K∙y)≤(mixedPairBlock A B C D).range := by
  let M:Matrix (Fin 2) (Fin 2) K:=!![a,b;c,d]
  have hM:M.det≠0:=by rw [Matrix.det_fin_two];exact hdet
  have hInv:Function.Injective M.mulVecLin:=Matrix.mulVec_injective_of_det_ne_zero hM
  have hSurj:Function.Surjective M.mulVecLin:=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hInv
  rintro z ⟨hz0,hz1⟩
  obtain ⟨p,hp⟩:=Submodule.mem_span_singleton.mp hz0
  obtain ⟨q,hq⟩:=Submodule.mem_span_singleton.mp hz1
  obtain ⟨u,hu⟩:=hSurj ![p,q]
  have hu0:a*u 0+b*u 1=p:=by
    have hh:=congrFun hu 0
    simpa [M,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hh
  have hu1:c*u 0+d*u 1=q:=by
    have hh:=congrFun hu 1
    simpa [M,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hh
  refine ⟨(u 0 • x,u 1 • x),?_⟩
  apply Prod.ext
  · change A (u 0 • x)+B (u 1 • x)=z.1
    rw [map_smul,map_smul,hA,hB,smul_smul,smul_smul,←add_smul,←hp,show u 0*a+u 1*b=p by simpa [mul_comm] using hu0]
  · change C (u 0 • x)+D (u 1 • x)=z.2
    rw [map_smul,map_smul,hC,hD,smul_smul,smul_smul,←add_smul,←hq,show u 0*c+u 1*d=q by simpa [mul_comm] using hu1]

theorem mixedPairBlock_both_bottom_full
    (A B C D:V→ₗ[K]S) (x:V) (y:S) (hx:x≠0) (hy:y≠0)
    (hA:A x∈K∙y) (hB:B x∈K∙y) (hC:C x∈K∙y) (hD:D x∈K∙y)
    (hzero:∀ p q:K,p≠0∨q≠0→mixedPairBlock A B C D (p • x,q • x)≠0) :
    (K∙y).prod (K∙y)≤(mixedPairBlock A B C D).range ∧
    (K∙y).prod (K∙y)≤(mixedPairBlock A C B D).range := by
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hA
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hB
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hC
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hD
  have hdet:a*d-b*c≠0 := by
    intro hz
    let M:Matrix (Fin 2) (Fin 2) K:=!![a,b;c,d]
    have hM:M.det=0:=by rw [Matrix.det_fin_two];exact hz
    obtain ⟨v,hv,hv0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hM
    have h01:v 0≠0∨v 1≠0:=by
      by_contra! h
      apply hv
      funext i;fin_cases i <;> simp [h]
    have h0:a*v 0+b*v 1=0:=by
      simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun hv0 0
    have h1:c*v 0+d*v 1=0:=by
      simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun hv0 1
    apply hzero (v 0) (v 1) h01
    apply Prod.ext
    · change A (v 0 • x)+B (v 1 • x)=0
      rw [map_smul,map_smul,←ha,←hb,smul_smul,smul_smul,←add_smul,show v 0*a+v 1*b=0 by simpa [mul_comm] using h0,zero_smul]
    · change C (v 0 • x)+D (v 1 • x)=0
      rw [map_smul,map_smul,←hc,←hd,smul_smul,smul_smul,←add_smul,show v 0*c+v 1*d=0 by simpa [mul_comm] using h1,zero_smul]
  exact ⟨pairBlock_bottom_full_of_scalar_det A B C D x y a b c d ha.symm hb.symm hc.symm hd.symm hdet,
    pairBlock_bottom_full_of_scalar_det A C B D x y a c b d ha.symm hc.symm hb.symm hd.symm (by simpa [mul_comm] using hdet)⟩

set_option pp.fullNames true
#print axioms pairBlock_bottom_full_of_scalar_det
#print axioms mixedPairBlock_both_bottom_full
end M3Integration
