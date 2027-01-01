import RegularLiteralPairDependence
import RegularPartialCount
/-! Projectively dependent row probes modulo one fixed line control their
combined literal response bank.  The proof works in any characteristic. -/
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K V Y:Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem pair_maps_combined_rank_le_three (P Q:V→ₗ[K]Y) (t:Y)
    (hQ:Module.finrank K Q.range≤2)
    (hzero:(K∙t).mkQ.comp Q=0→(K∙t).mkQ.comp P=0)
    (hdep:∀ x,¬LinearIndependent K ![(K∙t).mkQ (P x),(K∙t).mkQ (Q x)]):
    Module.finrank K ↥(P.range⊔Q.range)≤3:=by
  let L:Submodule K Y:=K∙t
  let P':V→ₗ[K]Y⧸L:=L.mkQ.comp P
  let Q':V→ₗ[K]Y⧸L:=L.mkQ.comp Q
  have hL:Module.finrank K L≤1:=by
    change Module.finrank K (K∙t)≤1
    by_cases ht:t=0
    · rw [ht,Submodule.span_zero_singleton,finrank_bot];omega
    · rw [finrank_span_singleton ht]
  let E:=P.range⊔Q.range
  let F:=L.mkQ.domRestrict E
  have he:↥(E⊓L.mkQ.ker)≃ₗ[K]F.ker:= {
    toFun x:=⟨⟨x.val,x.property.1⟩,x.property.2⟩
    invFun x:=⟨x.val.val,x.val.property,x.property⟩
    left_inv x:=rfl
    right_inv x:=rfl
    map_add' x y:=rfl
    map_smul' a x:=rfl }
  have hdim:=F.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,←he.finrank_eq] at hdim
  have hk:Module.finrank K ↥(E⊓L.mkQ.ker)≤1:=by
    rw [Submodule.ker_mkQ]
    exact (Submodule.finrank_mono inf_le_right).trans hL
  have hQR:Q'.range=Q.range.map L.mkQ:=LinearMap.range_comp _ _
  have hQR':Module.finrank K Q'.range≤2:=by
    rw [hQR]
    exact (Submodule.finrank_map_le _ _).trans hQ
  have hEq:E.map L.mkQ=P'.range⊔Q'.range:=by
    rw [Submodule.map_sup,←LinearMap.range_comp,←LinearMap.range_comp]
  have hImage:Module.finrank K ↥(P'.range⊔Q'.range)≤2:=by
    by_cases hQ0:Q'=0
    · have hP0:P'=0:=hzero hQ0
      rw [hP0,hQ0,LinearMap.range_zero,sup_idem,finrank_bot];omega
    · rcases pair_maps_pointwise_dependent P' Q' hQ0 hdep with h|h
      · obtain ⟨c,hc⟩:=h
        have he:P'.range≤Q'.range:=by
          rintro _ ⟨x,rfl⟩
          rw [hc,LinearMap.smul_apply]
          exact Submodule.smul_mem _ _ ⟨x,rfl⟩
        rwa [sup_eq_right.mpr he]
      · obtain ⟨H,hH,hp,hq⟩:=h
        exact (Submodule.finrank_mono (sup_le hp hq)).trans (hH.trans (by decide))
  rw [hEq] at hdim
  change Module.finrank K E≤3
  omega
#print axioms pair_maps_combined_rank_le_three
end M3Atoms
