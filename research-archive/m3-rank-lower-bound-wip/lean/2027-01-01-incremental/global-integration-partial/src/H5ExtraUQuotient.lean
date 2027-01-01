import H5RootNativeProjection

/-! Deleting one optional ordinary U group preserves the entire
native rank-one column-bank response. Low groups have distinct
fixed column rays; high groups lie on a non-rank-one literal line. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem rootColumnBankLin_injective (a:Fin 3→F) (ha:a≠0):Function.Injective (rootColumnBankLin a) := by
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ha
  intro x y he
  funext j
  have hh:=congrFun (congrFun he i) j
  change a i*x j=a i*y j at hh
  exact mul_left_cancel₀ hi hh

theorem extraU_quotient_injective (a:Fin 3→F) (ha:a≠0) (E:Submodule F (MatThree F))
    (hDisj:E⊓(rootColumnBankLin a).range=⊥):
    Function.Injective (E.mkQ.comp (rootColumnBankLin a)) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hmem:rootColumnBankLin a x∈E:=by
    have he:=LinearMap.mem_ker.mp hx
    simpa [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using he
  have hh:rootColumnBankLin a x∈E⊓(rootColumnBankLin a).range:=⟨hmem,⟨x,rfl⟩⟩
  rw [hDisj,Submodule.mem_bot] at hh
  exact rootColumnBankLin_injective a ha (hh.trans (map_zero _).symm)

theorem extraU_distinct_columns_disjoint (a b:Fin 3→F)
    (ha:a≠0) (hAB:b∉F∙a):
    (rootColumnBankLin b).range⊓(rootColumnBankLin a).range=⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro M hM
  obtain ⟨x,hx⟩:=hM.1
  obtain ⟨y,hy⟩:=hM.2
  by_contra hn
  have hx0:x≠0:=by intro hz;apply hn;rw [←hx,hz,map_zero]
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hx0
  have he:b∈F∙a:=by
    refine Submodule.mem_span_singleton.mpr ⟨y q/x q,?_⟩
    funext p
    have hh:=congrFun (congrFun (hx.trans hy.symm) p) q
    change b p*x q=a p*y q at hh
    change (y q/x q)*a p=b p
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hq).mpr
    rw [mul_comm]
    exact hh.symm
  exact hAB he

theorem extraU_high_line_disjoint (a:Fin 3→F) (U:MatThree F)
    (hU:∀x:Fin 3→F,U≠rootColumnBankLin a x):
    (F∙U)⊓(rootColumnBankLin a).range=⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro M hM
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hM.1
  obtain ⟨x,hx⟩:=hM.2
  by_cases hc0:c=0
  · rw [←hc,hc0,zero_smul]
  · apply False.elim
    apply hU (c⁻¹ • x)
    rw [map_smul,hx,←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]

set_option pp.fullNames true
#print axioms rootColumnBankLin_injective
#print axioms extraU_quotient_injective
#print axioms extraU_distinct_columns_disjoint
#print axioms extraU_high_line_disjoint
end M3Integration
