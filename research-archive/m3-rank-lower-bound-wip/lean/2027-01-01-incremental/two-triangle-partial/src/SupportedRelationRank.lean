import DualMatroidRestriction

/-! A rank-two coefficient relation subspace supported on K costs
at least two dimensions in the actual literal held-bank span on K.
This is the exact common-STAR rank budget, not generic rank counting. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem relation_on_supported (u:I→X) (J:Finset I):
    ((restrictedBankMap (K:=K) u J).ker).map (extendWord J)=
      coeffRelation (K:=K) u⊓coordinateSupport J:=by
  classical
  apply le_antisymm
  · rintro w ⟨f,hf,rfl⟩
    refine ⟨?_,⟨f,rfl⟩⟩
    apply LinearMap.mem_ker.mpr
    rw [bankMap_extendWord]
    exact LinearMap.mem_ker.mp hf
  · intro w hw
    obtain ⟨f,hf⟩:=hw.2
    refine ⟨f,?_,hf⟩
    apply LinearMap.mem_ker.mpr
    rw [←bankMap_extendWord,hf]
    exact LinearMap.mem_ker.mp hw.1

theorem support_relation_rank_budget (u:I→X) (J:Finset I) (D:Submodule K (I→K))
    (hD:D≤coeffRelation (K:=K) u) (hs:D≤coordinateSupport J):
    Module.finrank K (labelSpan (K:=K) u J)+Module.finrank K D≤J.card:=by
  have hle:D≤coeffRelation (K:=K) u⊓coordinateSupport J:=le_inf hD hs
  have hr:=Submodule.finrank_mono hle
  rw [←relation_on_supported] at hr
  have he:Module.finrank K (((restrictedBankMap (K:=K) u J).ker).map (extendWord J))=
      Module.finrank K (restrictedBankMap (K:=K) u J).ker:=
    (Submodule.equivMapOfInjective _ (extendWord_injective J) _).finrank_eq.symm
  rw [he] at hr
  have hd:=LinearMap.finrank_range_add_finrank_ker (restrictedBankMap (K:=K) u J)
  have hrange:(restrictedBankMap (K:=K) u J).range=labelSpan (K:=K) u J:=by
    unfold restrictedBankMap labelSpan
    rw [bankMap_range]
  rw [hrange,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hd
  change Module.finrank K (labelSpan (K:=K) u J)+_=_ at hd
  omega

#print axioms relation_on_supported
#print axioms support_relation_rank_budget
end M3TwoTriangle
