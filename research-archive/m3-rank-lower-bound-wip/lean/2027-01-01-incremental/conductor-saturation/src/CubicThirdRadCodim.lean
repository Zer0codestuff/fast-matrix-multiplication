import CubicRadicalQuotient
/-! A rank-two cubic net with codimension-one third radical has every
symmetrizer range in that radical. -/
namespace M3Foundation
open Module
variable {K V S:Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
theorem cubic_third_rad_codim_one
    (F:CubicNet K V S) (hF:2≤Module.finrank K F.range)
    (hY:Module.finrank K (cubicThirdRad F)+1=Module.finrank K S)
    (T:V→ₗ[K]S) (hT:T∈cubicSymmetrizerSpace F):
    T.range≤cubicThirdRad F:=by
  let Y:=cubicThirdRad F
  change ∀ x∈T.range,x∈Y
  by_contra! hbad
  obtain ⟨x,⟨u,rfl⟩,hu⟩:=hbad
  have htop:Y⊔K∙T u=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hu]
    exact hY
  have hdecomp (s:S):∃ a:K,∃ y∈Y,s=y+a•T u:=by
    have hh:s∈Y⊔K∙T u:=by rw [htop];exact Submodule.mem_top
    obtain ⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp hh
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hz
    exact ⟨a,y,hy,rfl⟩
  have hspan:F.range≤K∙F u:=by
    rintro w ⟨v,rfl⟩
    obtain ⟨a,y,hy,hv⟩:=hdecomp (T v)
    have hFv:F v=a•F u:=by
      ext x s
      have hh:=hT v x u
      change F v x (T u)=F u x (T v) at hh
      rw [hv,map_add,map_smul,hy u x,zero_add] at hh
      obtain ⟨b,z,hz,rfl⟩:=hdecomp s
      change F v x (z+b•T u)=a•F u x (z+b•T u)
      rw [map_add,map_add,map_smul,map_smul,hz v x,hz u x,zero_add,zero_add,hh,smul_smul,smul_smul,mul_comm]
    exact Submodule.mem_span_singleton.mpr ⟨a,hFv.symm⟩
  have hh:=Submodule.finrank_mono hspan
  have h1:Module.finrank K (K∙F u:Submodule K (V→ₗ[K]S→ₗ[K]K))≤1:=by
    classical
    exact finrank_span_le_card ({F u}:Set (V→ₗ[K]S→ₗ[K]K))
  omega

#print axioms cubic_third_rad_codim_one
end M3Foundation
