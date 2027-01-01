import H5ShortFrame

/-! Rank-five exceptional fibres have dimension exactly two;
ordinary fibres have dimension one.  This supplies the physical
H5 response chart's exact rank-two/three evaluation. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F X Y:Type*} [Field F] [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y]

theorem preimage_nonzero_line_split (f:X→ₗ[F]Y) (u:Y) (hu:u≠0)
    (x:X) (hx:f x=u):
    ((F∙u).comap f)=f.ker⊔F∙x ∧ f.ker⊓F∙x=⊥ := by
  constructor
  · apply le_antisymm
    · intro v hv
      obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hv
      refine Submodule.mem_sup.mpr ⟨v-a • x,?_,a • x,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),?_⟩
      · apply LinearMap.mem_ker.mpr
        rw [map_sub,map_smul,hx,ha,sub_self]
      · abel
    · apply sup_le
      · intro v hv
        change f v∈F∙u
        rw [LinearMap.mem_ker.mp hv]
        exact Submodule.zero_mem _
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        change f x∈F∙u
        rw [hx]
        exact Submodule.mem_span_singleton_self _
  · apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hv.2
    have hz:a • u=0:=by rw [←hx,←map_smul,ha,LinearMap.mem_ker.mp hv.1]
    have ha0:a=0:=(smul_eq_zero.mp hz).resolve_right hu
    rw [←ha,ha0,zero_smul]

theorem preimage_nonzero_line_finrank (f:X→ₗ[F]Y) (u:Y) (hu:u≠0)
    (huR:u∈f.range):
    Module.finrank F ((F∙u).comap f)=Module.finrank F f.ker+1 := by
  obtain ⟨x,hx⟩:=huR
  have hx0:x≠0:=fun hz=>hu (by rw [←hx,hz,map_zero])
  obtain ⟨he,hI⟩:=preimage_nonzero_line_split f u hu x hx
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq f.ker (F∙x)
  rw [hI,finrank_bot,add_zero,finrank_span_singleton hx0] at hh
  rw [he]
  exact hh

theorem rank_five_exceptional_fibre (r:Fin 7→Fin 3→F) (hr:(movingHankel6 r).rank=5)
    (t:F) (ht:veronese6 t∈(movingHankel6 r).mulVecLin.range):
    Module.finrank F ↥((movingHankel5 r).mulVecLin.ker⊓(evalLong t).ker)=2 := by
  have hv:veronese6 t≠0:=by intro hz;have he:=congrFun hz 0;simp [veronese6] at he
  rw [normal_fibre_exact,
    ←(Submodule.equivMapOfInjective _ (rootFactorLin_injective t) ((F∙veronese6 t).comap (movingHankel6 r).mulVecLin)).finrank_eq,
    preimage_nonzero_line_finrank _ _ hv ht]
  exact congrArg (·+1) (rank_five_short_dim r hr)

theorem rank_five_eval_rank (r:Fin 7→Fin 3→F) (hr:(movingHankel6 r).rank=5)
    (hN:Module.finrank F (movingHankel5 r).mulVecLin.ker=4) (t:F):
    Module.finrank F ((evalLong t).domRestrict (movingHankel5 r).mulVecLin.ker).range =
      if veronese6 t∈(movingHankel6 r).mulVecLin.range then 2 else 3 := by
  let N:=(movingHankel5 r).mulVecLin.ker
  let Q:=N⊓(evalLong t).ker
  let f: N→ₗ[F](Fin 3→F):=(evalLong t).domRestrict N
  have hQ:Q≤N:=inf_le_left
  have hk:f.ker=Q.comap N.subtype:=by
    ext x
    change evalLong t x.val=0 ↔ x.val∈Q
    constructor
    · intro hx;exact ⟨x.property,LinearMap.mem_ker.mpr hx⟩
    · intro hx;exact LinearMap.mem_ker.mp hx.2
  have he:Module.finrank F f.ker=Module.finrank F Q:=by
    rw [hk]
    exact (Submodule.comapSubtypeEquivOfLe hQ).finrank_eq
  have hdim:=f.finrank_range_add_finrank_ker
  rw [he] at hdim
  change Module.finrank F f.range+Module.finrank F Q=Module.finrank F N at hdim
  rw [show Module.finrank F N=4 from hN] at hdim
  change Module.finrank F f.range=_
  by_cases ht:veronese6 t∈(movingHankel6 r).mulVecLin.range
  · rw [if_pos ht]
    have hh:Module.finrank F Q=2:=rank_five_exceptional_fibre r hr t ht
    omega
  · rw [if_neg ht]
    have hh:Module.finrank F Q=1:=nonexceptional_normal_fibre_dim r hr t ht
    omega

set_option pp.fullNames true
#print axioms preimage_nonzero_line_split
#print axioms preimage_nonzero_line_finrank
#print axioms rank_five_exceptional_fibre
#print axioms rank_five_eval_rank
end M3Integration
