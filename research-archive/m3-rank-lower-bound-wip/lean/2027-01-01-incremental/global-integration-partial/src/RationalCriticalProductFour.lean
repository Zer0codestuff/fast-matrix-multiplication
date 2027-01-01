import CriticalConductorPair

/-! The 3×2 zero-free coordinate product has dimension at least
four over the rational source field itself. No algebraic closure or
eigenvalue is needed: a common multiplication range would force an
injective linear combination to have zero evaluation at a coordinate
where the common range evaluates nontrivially. -/
noncomputable section
namespace M3Integration
open Classical Module M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I:Type*} [Field F] [Fintype I]

theorem coordinate_pair_product_ge_four
    (M:Submodule F (I→F)) (d0 d1:I→F) (hM:Module.finrank F M=3)
    (hd1:d1≠0) (hd0:d0∉F∙d1)
    (hnz:∀m∈M,∀d∈Submodule.span F {d0,d1},m≠0→d≠0→m*d≠0):
    4≤Module.finrank F (productSpan M (Submodule.span F {d0,d1})):=by
  let D:=Submodule.span F {d0,d1}
  let E:=productSpan M D
  let A: M→ₗ[F](I→F):=(diagMul d0).comp M.subtype
  let B: M→ₗ[F](I→F):=(diagMul d1).comp M.subtype
  have hd0n:d0≠0:=by intro hz;apply hd0;rw [hz];exact Submodule.zero_mem _
  have hm(d:I→F)(hd:d∈D)(hdn:d≠0):
      Function.Injective ((diagMul d).comp M.subtype):=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hn
    have hh: d*x.val=0:=LinearMap.mem_ker.mp hx
    exact hnz x.val x.property d hd (fun hz=>hn (Subtype.ext hz)) hdn (by rwa [mul_comm])
  have ha:=hm d0 (Submodule.subset_span (by simp)) hd0n
  have hb:=hm d1 (Submodule.subset_span (by simp)) hd1
  have hA:Module.finrank F A.range=3:=((LinearEquiv.ofInjective A ha).finrank_eq.symm.trans hM)
  have hB:Module.finrank F B.range=3:=((LinearEquiv.ofInjective B hb).finrank_eq.symm.trans hM)
  have hAE:A.range≤E:=by
    rintro x ⟨v,rfl⟩
    change d0*v.val∈E
    rw [mul_comm]
    exact mul_mem_productSpan v.property (Submodule.subset_span (by simp))
  have hBE:B.range≤E:=by
    rintro x ⟨v,rfl⟩
    change d1*v.val∈E
    rw [mul_comm]
    exact mul_mem_productSpan v.property (Submodule.subset_span (by simp))
  by_contra! hE
  have hEA:A.range=E:=Submodule.eq_of_le_of_finrank_le hAE (by change Module.finrank F E<4 at hE;omega)
  have hEB:B.range=E:=Submodule.eq_of_le_of_finrank_le hBE (by change Module.finrank F E<4 at hE;omega)
  have hE0:E≠⊥:=by intro hz;rw [hEA,hz,finrank_bot] at hA;omega
  obtain ⟨w,hw,hw0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hE0
  obtain ⟨i,hi⟩:∃i,w i≠0:=by by_contra! hn;exact hw0 (funext hn)
  have hd0i:d0 i≠0:=by
    obtain ⟨v,hv⟩:=hEA.symm ▸ hw
    intro hz;apply hi
    have hh:=congrFun hv i
    change d0 i*v.val i=w i at hh
    rw [hz,zero_mul] at hh
    exact hh.symm
  let d:=d1 i • d0-d0 i • d1
  have hd:d∈D:=Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hdn:d≠0:=by
    intro hz
    have h1i:d1 i≠0:=by
      obtain ⟨v,hv⟩:=hEB.symm ▸ hw
      intro hz;apply hi
      have hh:=congrFun hv i
      change d1 i*v.val i=w i at hh
      rw [hz,zero_mul] at hh
      exact hh.symm
    apply hd0
    refine Submodule.mem_span_singleton.mpr ⟨d0 i/d1 i,?_⟩
    funext j
    have hh:=congrFun hz j
    change d1 i*d0 j-d0 i*d1 j=0 at hh
    change (d0 i/d1 i)*d1 j=d0 j
    field_simp [h1i]
    <;> linear_combination -hh
  let C:M→ₗ[F](I→F):=(diagMul d).comp M.subtype
  have hCr:Module.finrank F C.range=3:=((LinearEquiv.ofInjective C (hm d hd hdn)).finrank_eq.symm.trans hM)
  have hCE:C.range≤E:=by
    rintro x ⟨v,rfl⟩
    change d*v.val∈E
    rw [mul_comm]
    exact mul_mem_productSpan v.property hd
  have hEq:C.range=E:=Submodule.eq_of_le_of_finrank_le hCE (by change Module.finrank F E<4 at hE;omega)
  obtain ⟨v,hv⟩:=hEq.symm ▸ hw
  have hh:=congrFun hv i
  change (d1 i*d0 i-d0 i*d1 i)*v.val i=w i at hh
  rw [mul_comm (d1 i),sub_self,zero_mul] at hh
  exact hi hh.symm

set_option pp.fullNames true
#print axioms coordinate_pair_product_ge_four
end M3Integration
