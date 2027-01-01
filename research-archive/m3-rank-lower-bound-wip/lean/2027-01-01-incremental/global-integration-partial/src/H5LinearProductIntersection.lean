import H5HomogeneousLinearBank
import FourFixedLowPolynomialFactors

/-! Two nonproportional rational multiples of the space of linear
forms intersect in at most one dimension. The exact UFD matching
of two linear factors is the only algebraic ingredient. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem sourceLinearProduct_inf_le_one (f g:SourceField K)
    (hf:f≠0) (hg:g≠0) (hfg:f∉K∙g):
    Module.finrank K ((sourceLinearProduct f).range⊓(sourceLinearProduct g).range:Submodule K (SourceField K))≤1 := by
  let R:=MvPolynomial (Fin 3) K
  let F:=SourceField K
  let e:R→+*F:=algebraMap R F
  let A:=(sourceLinearProduct f).range
  let B:=(sourceLinearProduct g).range
  let H:=A⊓B
  haveI : Module.Finite K (SourceLinearPolys K):=homogeneous_finite 3 1
  by_cases h0:H=⊥
  · rw [show (sourceLinearProduct f).range⊓(sourceLinearProduct g).range=H from rfl,h0,finrank_bot]
    omega
  obtain ⟨y,hy,hy0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hline:H≤K∙y:=by
    intro z hz
    by_cases hz0:z=0
    · rw [hz0];exact Submodule.zero_mem _
    obtain ⟨p,hp⟩:=hy.1
    obtain ⟨q,hq⟩:=hy.2
    obtain ⟨u,hu⟩:=hz.1
    obtain ⟨v,hv⟩:=hz.2
    change f*e p.val=y at hp
    change g*e q.val=y at hq
    change f*e u.val=z at hu
    change g*e v.val=z at hv
    have hp0:p.val≠0:=by intro he;exact hy0 (by rw [←hp,he,map_zero,mul_zero])
    have hq0:q.val≠0:=by intro he;exact hy0 (by rw [←hq,he,map_zero,mul_zero])
    have hu0:u.val≠0:=by intro he;exact hz0 (by rw [←hu,he,map_zero,mul_zero])
    have hv0:v.val≠0:=by intro he;exact hz0 (by rw [←hv,he,map_zero,mul_zero])
    have hcross:p.val*v.val=u.val*q.val:=by
      apply IsFractionRing.injective R F
      rw [map_mul,map_mul]
      apply mul_left_cancel₀ (mul_ne_zero hf hg)
      calc
        f*g*(e p.val*e v.val)=(f*e p.val)*(g*e v.val):=by ring
        _=y*z:=by rw [hp,hv]
        _=(g*e q.val)*(f*e u.val):=by rw [hq,hu]
        _=f*g*(e u.val*e q.val):=by ring
    have hprod:p.val*v.val=C (1:K)*u.val*q.val:=by simpa using hcross
    rcases linear_product_matching p.val v.val u.val q.val hp0 hv0 hu0 hq0
      p.property v.property u.property q.property 1 one_ne_zero hprod with h|h
    · obtain ⟨a,b,ha,hb,hp',hv'⟩:=h
      have hyz:y=a • z:=by
        rw [←hp,←hu,hp',map_mul]
        rw [Algebra.smul_def,IsScalarTower.algebraMap_eq K R F,MvPolynomial.algebraMap_eq]
        change f*(sourceEmbedding K a*e u.val)=sourceEmbedding K a*(f*e u.val)
        ring
      refine Submodule.mem_span_singleton.mpr ⟨a⁻¹,?_⟩
      rw [hyz,smul_smul,inv_mul_cancel₀ ha,one_smul]
    · obtain ⟨a,b,ha,hb,hp',hv'⟩:=h
      apply False.elim
      apply hfg
      refine Submodule.mem_span_singleton.mpr ⟨a⁻¹,?_⟩
      have heq:f*e p.val=g*e q.val:=hp.trans hq.symm
      rw [hp',map_mul] at heq
      change f*(sourceEmbedding K a*e q.val)=g*e q.val at heq
      have hq1:e q.val≠0:=fun h=>hq0 (IsFractionRing.injective R F (h.trans (map_zero e).symm))
      have heq':f*sourceEmbedding K a=g:=mul_right_cancel₀ hq1 (by rw [mul_assoc];exact heq)
      rw [Algebra.smul_def,IsScalarTower.algebraMap_eq K R F,MvPolynomial.algebraMap_eq]
      change sourceEmbedding K (a⁻¹)*g=f
      rw [map_inv₀]
      rw [←heq']
      field_simp [map_ne_zero (sourceEmbedding K) |>.mpr ha] <;> ring
  have hdim:=Submodule.finrank_mono hline
  rw [finrank_span_singleton hy0] at hdim
  exact hdim

theorem sourceLinearProduct_sup_ge_five (f g:SourceField K)
    (hf:f≠0) (hg:g≠0) (hfg:f∉K∙g):
    5≤Module.finrank K ((sourceLinearProduct f).range⊔(sourceLinearProduct g).range:Submodule K (SourceField K)) := by
  letI : Module.Finite K (SourceLinearPolys K):=homogeneous_finite 3 1
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (sourceLinearProduct f).range (sourceLinearProduct g).range
  rw [sourceLinearProduct_dim f hf,sourceLinearProduct_dim g hg] at hh
  have he:=sourceLinearProduct_inf_le_one f g hf hg hfg
  omega

end M3Integration
#print axioms M3Integration.sourceLinearProduct_inf_le_one
#print axioms M3Integration.sourceLinearProduct_sup_ge_five
