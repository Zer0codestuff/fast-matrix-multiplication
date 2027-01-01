import ConciseCubicBlock
/-! Quotient a cubic net by its physical first/third radicals. The
quotient is explicitly trilinear, symmetric, and concise on both
remaining physical spaces, and inherits every native symmetrizer. -/
namespace M3Foundation
open Module
variable {K V S:Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] [FiniteDimensional K V] [FiniteDimensional K S]

def cubicThirdRad (F:CubicNet K V S):Submodule K S where
  carrier:={s|∀ u v,F u v s=0}
  zero_mem':=by intro u v;rw [map_zero]
  add_mem':=by intro x y hx hy u v;exact (map_add _ _ _).trans (by rw [hx u v,hy u v,add_zero])
  smul_mem':=by intro a x hx u v;rw [map_smul,hx u v,smul_zero]

theorem symmetrizer_maps_radicals (F:CubicNet K V S)
    (T:V→ₗ[K]S) (hT:T∈cubicSymmetrizerSpace F):
    F.ker≤(cubicThirdRad F).comap T:=by
  intro u hu
  intro v w
  have hh:=hT v w u
  change F v w (T u)=F u w (T v) at hh
  rw [show F u=0 from hu,LinearMap.zero_apply,LinearMap.zero_apply] at hh
  exact hh

noncomputable def cubicQuotientFunction (F:CubicNet K V S)
    (u v:V⧸F.ker) (s:S⧸cubicThirdRad F):K:=
  F (Classical.choose (F.ker.mkQ_surjective u))
    (Classical.choose (F.ker.mkQ_surjective v))
    (Classical.choose ((cubicThirdRad F).mkQ_surjective s))

theorem cubicQuotientFunction_mk (F:CubicNet K V S)
    (hsym:∀ u v s,F u v s=F v u s) (u v:V) (s:S):
    cubicQuotientFunction F (F.ker.mkQ u) (F.ker.mkQ v) ((cubicThirdRad F).mkQ s)=F u v s:=by
  let X:=F.ker
  let Y:=cubicThirdRad F
  let a:=Classical.choose (X.mkQ_surjective (X.mkQ u))
  let b:=Classical.choose (X.mkQ_surjective (X.mkQ v))
  let c:=Classical.choose (Y.mkQ_surjective (Y.mkQ s))
  have ha:X.mkQ a=X.mkQ u:=Classical.choose_spec (X.mkQ_surjective (X.mkQ u))
  have hb:X.mkQ b=X.mkQ v:=Classical.choose_spec (X.mkQ_surjective (X.mkQ v))
  have hc:Y.mkQ c=Y.mkQ s:=Classical.choose_spec (Y.mkQ_surjective (Y.mkQ s))
  have ha0:a-u∈X:=(Submodule.Quotient.mk_eq_zero X).mp (by change X.mkQ (a-u)=0;rw [map_sub,ha,sub_self])
  have hb0:b-v∈X:=(Submodule.Quotient.mk_eq_zero X).mp (by change X.mkQ (b-v)=0;rw [map_sub,hb,sub_self])
  have hc0:c-s∈Y:=(Submodule.Quotient.mk_eq_zero Y).mp (by change Y.mkQ (c-s)=0;rw [map_sub,hc,sub_self])
  have hFa:F a=F u:=by
    have hh:F (a-u)=0:=ha0
    rwa [map_sub,sub_eq_zero] at hh
  have hFb:F b=F v:=by
    have hh:F (b-v)=0:=hb0
    rwa [map_sub,sub_eq_zero] at hh
  change F a b c=F u v s
  rw [hFa,hsym u b c,hFb,hsym v u c]
  have hh:F u v (c-s)=0:=hc0 u v
  rwa [map_sub,sub_eq_zero] at hh

noncomputable def cubicRadicalQuotient (F:CubicNet K V S)
    (hsym:∀ u v s,F u v s=F v u s):CubicNet K (V⧸F.ker) (S⧸cubicThirdRad F) where
  toFun u:={
    toFun v:={
      toFun s:=cubicQuotientFunction F u v s
      map_add' s t:=by
        obtain ⟨a,rfl⟩:=F.ker.mkQ_surjective u
        obtain ⟨b,rfl⟩:=F.ker.mkQ_surjective v
        obtain ⟨c,rfl⟩:=(cubicThirdRad F).mkQ_surjective s
        obtain ⟨d,rfl⟩:=(cubicThirdRad F).mkQ_surjective t
        rw [←map_add,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,map_add]
      map_smul' r s:=by
        obtain ⟨a,rfl⟩:=F.ker.mkQ_surjective u
        obtain ⟨b,rfl⟩:=F.ker.mkQ_surjective v
        obtain ⟨c,rfl⟩:=(cubicThirdRad F).mkQ_surjective s
        rw [←map_smul,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,map_smul] <;> simp }
    map_add' v w:=by
      apply LinearMap.ext
      intro s
      obtain ⟨a,rfl⟩:=F.ker.mkQ_surjective u
      obtain ⟨b,rfl⟩:=F.ker.mkQ_surjective v
      obtain ⟨c,rfl⟩:=F.ker.mkQ_surjective w
      obtain ⟨d,rfl⟩:=(cubicThirdRad F).mkQ_surjective s
      change cubicQuotientFunction F (F.ker.mkQ a) (F.ker.mkQ b+F.ker.mkQ c) _ =
        cubicQuotientFunction F (F.ker.mkQ a) (F.ker.mkQ b) _+
        cubicQuotientFunction F (F.ker.mkQ a) (F.ker.mkQ c) _
      rw [←map_add,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,map_add] <;> rfl
    map_smul' r v:=by
      apply LinearMap.ext
      intro s
      obtain ⟨a,rfl⟩:=F.ker.mkQ_surjective u
      obtain ⟨b,rfl⟩:=F.ker.mkQ_surjective v
      obtain ⟨c,rfl⟩:=(cubicThirdRad F).mkQ_surjective s
      change cubicQuotientFunction F (F.ker.mkQ a) (r•F.ker.mkQ b) _ =
        r•cubicQuotientFunction F (F.ker.mkQ a) (F.ker.mkQ b) _
      rw [←map_smul,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,map_smul] <;> simp }
  map_add' u v:=by
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro s
    obtain ⟨a,rfl⟩:=F.ker.mkQ_surjective u
    obtain ⟨b,rfl⟩:=F.ker.mkQ_surjective v
    obtain ⟨c,rfl⟩:=F.ker.mkQ_surjective w
    obtain ⟨d,rfl⟩:=(cubicThirdRad F).mkQ_surjective s
    change cubicQuotientFunction F (F.ker.mkQ a+F.ker.mkQ b) (F.ker.mkQ c) _ =
      cubicQuotientFunction F (F.ker.mkQ a) (F.ker.mkQ c) _+
      cubicQuotientFunction F (F.ker.mkQ b) (F.ker.mkQ c) _
    rw [←map_add,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,map_add] <;> rfl
  map_smul' r u:=by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro s
    obtain ⟨a,rfl⟩:=F.ker.mkQ_surjective u
    obtain ⟨b,rfl⟩:=F.ker.mkQ_surjective v
    obtain ⟨c,rfl⟩:=(cubicThirdRad F).mkQ_surjective s
    change cubicQuotientFunction F (r•F.ker.mkQ a) (F.ker.mkQ b) _ =
      r•cubicQuotientFunction F (F.ker.mkQ a) (F.ker.mkQ b) _
    rw [←map_smul,cubicQuotientFunction_mk F hsym,cubicQuotientFunction_mk F hsym,map_smul] <;> simp

theorem cubicRadicalQuotient_mk (F:CubicNet K V S)
    (hsym:∀ u v s,F u v s=F v u s) (u v:V) (s:S):
    cubicRadicalQuotient F hsym (F.ker.mkQ u) (F.ker.mkQ v) ((cubicThirdRad F).mkQ s)=F u v s:=
  cubicQuotientFunction_mk F hsym u v s

theorem cubicRadicalQuotient_symmetric (F:CubicNet K V S)
    (hsym:∀ u v s,F u v s=F v u s):∀ u v s,cubicRadicalQuotient F hsym u v s=cubicRadicalQuotient F hsym v u s:=by
  intro u v s
  obtain ⟨u,rfl⟩:=F.ker.mkQ_surjective u
  obtain ⟨v,rfl⟩:=F.ker.mkQ_surjective v
  obtain ⟨s,rfl⟩:=(cubicThirdRad F).mkQ_surjective s
  rw [cubicRadicalQuotient_mk,cubicRadicalQuotient_mk,hsym]

theorem cubicRadicalQuotient_concise (F:CubicNet K V S)
    (hsym:∀ u v s,F u v s=F v u s):
    ∀ u v,(∀ x y,cubicRadicalQuotient F hsym u x y=cubicRadicalQuotient F hsym v x y)→u=v:=by
  intro u v he
  obtain ⟨u,rfl⟩:=F.ker.mkQ_surjective u
  obtain ⟨v,rfl⟩:=F.ker.mkQ_surjective v
  have hF:F u=F v:=by
    ext x y
    have hh:=he (F.ker.mkQ x) ((cubicThirdRad F).mkQ y)
    rwa [cubicRadicalQuotient_mk,cubicRadicalQuotient_mk] at hh
  have hu:u-v∈F.ker:=by change F (u-v)=0;rw [map_sub,hF,sub_self]
  exact sub_eq_zero.mp (by rw [←map_sub];exact (Submodule.Quotient.mk_eq_zero F.ker).mpr hu)

theorem cubicRadicalQuotient_symmetrizer (F:CubicNet K V S)
    (hsym:∀ u v s,F u v s=F v u s) (T:V→ₗ[K]S) (hT:T∈cubicSymmetrizerSpace F):
    F.ker.mapQ (cubicThirdRad F) T (symmetrizer_maps_radicals F T hT)∈
      cubicSymmetrizerSpace (cubicRadicalQuotient F hsym):=by
  intro u v w
  obtain ⟨u,rfl⟩:=F.ker.mkQ_surjective u
  obtain ⟨v,rfl⟩:=F.ker.mkQ_surjective v
  obtain ⟨w,rfl⟩:=F.ker.mkQ_surjective w
  change cubicRadicalQuotient F hsym (F.ker.mkQ u) (F.ker.mkQ v) ((cubicThirdRad F).mkQ (T w))=
    cubicRadicalQuotient F hsym (F.ker.mkQ w) (F.ker.mkQ v) ((cubicThirdRad F).mkQ (T u))
  rw [cubicRadicalQuotient_mk,cubicRadicalQuotient_mk]
  exact hT u v w

#print axioms cubicRadicalQuotient_mk
#print axioms cubicRadicalQuotient_concise
#print axioms cubicRadicalQuotient_symmetrizer
end M3Foundation
