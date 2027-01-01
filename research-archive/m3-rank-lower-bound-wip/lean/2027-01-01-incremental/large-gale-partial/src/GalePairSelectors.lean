import NormalizedCorners

/-! Pair-supported selectors in a genuine full-support rank-one Gale
group. Exact normalized lifting is established from the dual word
range and the coordinate support annihilator identity. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native M3Conductor
open scoped Matrix BigOperators
variable {K X I:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {b:X→ₗ[K](I→K)} (N:TestNormalizer b)
variable (D:Submodule K (I→K)) (hD:b.range=laneAnnihilator D)

include hD in
theorem supported_coeff_lift (J:Finset I) (d:{i // i∈J}→K)
    (hd:d∈laneAnnihilator (D.map (restrictWord J))):
    ∃ B:N.normalSpace,N.normalMap B=extendWord J d:=by
  have he:extendWord J d∈(laneAnnihilator (D.map (restrictWord J))).map (extendWord J):=
    ⟨d,hd,rfl⟩
  rw [supported_annihilator_map] at he
  have hr:extendWord J d∈N.normalMap.range:=by
    rw [N.normalMap_range,hD]
    exact he.2
  exact hr

def inversePairWord {J:Finset I} (w:{i // i∈J}→K) (i j:{i // i∈J}):{i // i∈J}→K:=
  Pi.single i (w i)⁻¹-Pi.single j (w j)⁻¹

theorem inversePair_annihilates {J:Finset I} (w:{i // i∈J}→K)
    (i j:{i // i∈J}) (hi:w i≠0) (hj:w j≠0):
    inversePairWord w i j∈laneAnnihilator (K∙w):=by
  apply (laneAnnihilator_iff _ _).mpr
  intro d hd
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hd
  rw [dotProduct_smul,smul_eq_mul]
  have he:dotProduct (inversePairWord w i j) w=0:=by
    rw [inversePairWord,sub_dotProduct,single_dotProduct,single_dotProduct,
      inv_mul_cancel₀ hi,inv_mul_cancel₀ hj,sub_self]
  rw [he,mul_zero]

include hD in
theorem normalized_pair_selector (J:Finset I) (w:{i // i∈J}→K)
    (hW:D.map (restrictWord J)=K∙w)
    (i j:{i // i∈J}) (hi:w i≠0) (hj:w j≠0):
    ∃ B:N.normalSpace,N.normalMap B=extendWord J (inversePairWord w i j):=by
  apply supported_coeff_lift N D hD
  rw [hW]
  exact inversePair_annihilates w i j hi hj

theorem restrict_extend_of_supported (J:Finset I) (v:I→K) (hv:v∈coordinateSupport J):
    extendWord J (restrictWord J v)=v:=by
  obtain ⟨d,rfl⟩:=hv
  rw [extendWord_restrict]

include hD in
theorem supported_coeff_hyperplane (J:Finset I) (w:{i // i∈J}→K)
    (hW:D.map (restrictWord J)=K∙w) (B:N.normalSpace)
    (hB:N.normalMap B∈coordinateSupport J):
    dotProduct (restrictWord J (N.normalMap B)) w=0:=by
  have hr:N.normalMap B∈b.range:=by
    rw [←N.normalMap_range];exact ⟨B,rfl⟩
  rw [hD] at hr
  have he:(∑ i:{i // i∈J},(restrictWord J (N.normalMap B)) i*w i)=0:=by
    have hh:w∈D.map (restrictWord J):=by rw [hW];exact Submodule.mem_span_singleton_self _
    obtain ⟨d,hd,hdr⟩:=hh
    rw [←hdr]
    change dotProduct (restrictWord J (N.normalMap B)) (restrictWord J d)=0
    rw [←extendWord_dot,restrict_extend_of_supported J _ hB]
    exact (laneAnnihilator_iff _ _).mp hr d hd
  exact he

#print axioms supported_coeff_lift
#print axioms normalized_pair_selector
#print axioms supported_coeff_hyperplane
end M3TwoTriangle
