import H5JointRestriction
import MovingResponseFrame

/-! A one-dimensional nonzero joint restriction has a single
possible exceptional node. Every remaining active response lies
in one fixed kernel line (possibly zero). -/
noncomputable section
namespace M3Integration
open Classical Module
variable {F X Y J:Type*} [Field F] [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y]

theorem submodule_finrank_le_one_line (G:Submodule F X) (hG:Module.finrank F G≤1):
    ∃v:X,G=F∙v := by
  by_cases h0:G=⊥
  · exact ⟨0,by rw [h0,Submodule.span_zero_singleton]⟩
  · obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine ⟨v,?_⟩
    symm
    exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      (by rw [finrank_span_singleton hv0];exact hG)

def jointShortEval (A B:X→ₗ[F]Y):X→ₗ[F](Y×Y):=A.prod B

theorem scalar_joint_restriction_unique_node
    (A B:X→ₗ[F]Y) (hDim:Module.finrank F (jointShortEval A B).range=1)
    (x y:X) (t s:F)
    (hx:jointShortEval A B x≠0) (hy:jointShortEval A B y≠0)
    (ht:B x=t • A x) (hs:B y=s • A y):t=s := by
  let f:=jointShortEval A B
  have hline:F∙f x=f.range:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,rfl⟩) (by rw [finrank_span_singleton hx,hDim])
  have hy':f y∈F∙f x:=by rw [hline];exact ⟨y,rfl⟩
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hy'
  have hc0:c≠0:=by intro hz;apply hy;rw [←hc,hz,zero_smul]
  have hAx:A x≠0:=by intro hz;apply hx;change (A x,B x)=0;rw [ht,hz,smul_zero];rfl
  have heA:c • A x=A y:=congrArg Prod.fst hc
  have heB:c • B x=B y:=congrArg Prod.snd hc
  rw [ht,hs,←heA,smul_smul,smul_smul] at heB
  have hmul:(c*t-s*c) • A x=0:=by rw [sub_smul,heB,sub_self]
  have hEq:c*t=s*c:=sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right hAx)
  exact mul_left_cancel₀ hc0 (by simpa [mul_comm] using hEq)

theorem scalar_joint_restriction_exception
    (A B:X→ₗ[F]Y) (hX:Module.finrank F X≤2)
    (hDim:Module.finrank F (jointShortEval A B).range=1)
    (t:J→F) (ht:Function.Injective t):
    ∃ (g:X) (opt:Option J), (jointShortEval A B).ker=F∙g ∧
      ∀j:J, some j≠opt→∀x:X,B x=t j • A x→x∈F∙g := by
  let f:=jointShortEval A B
  have hd:=f.finrank_range_add_finrank_ker
  change Module.finrank F f.range=1 at hDim
  rw [hDim] at hd
  obtain ⟨g,hg⟩:=submodule_finrank_le_one_line f.ker (by omega)
  by_cases h:∃j:J,∃x:X,f x≠0∧B x=t j • A x
  · obtain ⟨j0,x0,hx0,hrel0⟩:=h
    refine ⟨g,some j0,hg,?_⟩
    intro j hj x hrel
    rw [←hg]
    apply LinearMap.mem_ker.mpr
    by_contra hn
    have he:=scalar_joint_restriction_unique_node A B hDim x x0 (t j) (t j0) hn hx0 hrel hrel0
    exact hj (congrArg some (ht he))
  · refine ⟨g,none,hg,?_⟩
    intro j hj x hrel
    rw [←hg]
    apply LinearMap.mem_ker.mpr
    by_contra hn
    exact h ⟨j,x,hn,hrel⟩

set_option pp.fullNames true
#print axioms submodule_finrank_le_one_line
#print axioms scalar_joint_restriction_unique_node
#print axioms scalar_joint_restriction_exception
end M3Integration
