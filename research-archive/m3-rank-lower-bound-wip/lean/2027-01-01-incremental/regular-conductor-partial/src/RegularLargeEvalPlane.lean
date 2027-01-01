import RegularI5NormalPlaneDefs
/-! An elementary common-image plane criterion for a large bank of
linear maps. No rational normal, polynomial gcd, or characteristic
restriction is required. A generic rank-two source evaluation
identifies the fixed plane. -/
namespace M3Atoms
open M3Foundation M3Native M3Conductor
open scoped Matrix BigOperators
section Abstract
variable {K V Y:Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

def bankEval (E:Submodule K (V→ₗ[K]Y)) (x:V):E→ₗ[K]Y :=
  (mapEvalAt x).domRestrict E

theorem bankEval_pair_sum_le_two
    (E:Submodule K (V→ₗ[K]Y)) (hV:Module.finrank K V=3) (hE:5≤Module.finrank K E)
    (hRank:∀ x,Module.finrank K (bankEval E x).range≤2) (x y:V):
    Module.finrank K ↥((bankEval E x).range⊔(bankEval E y).range)≤2:=by
  classical
  by_contra! hBad
  let A:=bankEval E x
  let B:=bankEval E y
  let F:=A.prod B
  let P:=A.range
  let Q:=B.range
  have hP:Module.finrank K P≤2:=hRank x
  have hQ:Module.finrank K Q≤2:=hRank y
  have hInt:Module.finrank K ↥(P⊓Q)≤1:=by
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq P Q
    change 2<Module.finrank K ↥(P⊔Q) at hBad
    omega
  have hx:x≠0:=by
    intro he
    have hz:A=0:=by ext u;change u.val x=0;rw [he,map_zero]
    have hP0:P=⊥:=by change A.range=⊥; rw [hz,LinearMap.range_zero]
    have hle:P≤Q:=by rw [hP0];exact bot_le
    change 2<Module.finrank K ↥(P⊔Q) at hBad
    rw [show P⊔Q=Q from sup_eq_right.mpr hle] at hBad
    omega
  have hy:y∉K∙x:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    have hle:Q≤P:=by
      rintro _ ⟨u,rfl⟩
      change u.val y∈P
      rw [←ht,map_smul]
      exact P.smul_mem _ ⟨u,rfl⟩
    rw [show P⊔Q=P from sup_eq_left.mpr hle] at hBad
    omega
  let M:=F.range
  let S:Y×Y→ₗ[K]Y:=LinearMap.fst K Y Y+LinearMap.snd K Y Y
  let L:=S.domRestrict M
  have hL:L.range=(bankEval E (x+y)).range:=by
    apply le_antisymm
    · rintro _ ⟨⟨_,⟨u,rfl⟩⟩,rfl⟩
      exact ⟨u,by change u.val (x+y)=u.val x+u.val y;rw [map_add]⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨⟨F u,⟨u,rfl⟩⟩,by change u.val x+u.val y=u.val (x+y);rw [map_add]⟩
  let T:L.ker→ₗ[K]Y:= (LinearMap.fst K Y Y).comp (M.subtype.comp L.ker.subtype)
  have hT:T.range≤P⊓Q:=by
    rintro _ ⟨r,rfl⟩
    let m:=r.val.val
    obtain ⟨u,hu⟩:=r.val.property
    have hEq:m=(A u,B u):=hu.symm
    have hz:m.1+m.2=0:=LinearMap.mem_ker.mp r.property
    have hzero:m.1= -m.2:=eq_neg_of_add_eq_zero_left hz
    change m.1∈P⊓Q
    constructor
    · rw [hEq];exact ⟨u,rfl⟩
    · rw [hzero,hEq];exact Q.neg_mem ⟨u,rfl⟩
  have hTi:Function.Injective T:=by
    intro r s he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact he
    · have h1:r.val.val.1+r.val.val.2=0:=LinearMap.mem_ker.mp r.property
      have h2:s.val.val.1+s.val.val.2=0:=LinearMap.mem_ker.mp s.property
      change r.val.val.1=s.val.val.1 at he
      rw [he] at h1
      exact add_left_cancel (h1.trans h2.symm)
  have hK1:Module.finrank K L.ker≤1:=by
    have hh:=Submodule.finrank_mono hT
    rw [LinearMap.finrank_range_of_inj hTi] at hh
    omega
  have hM3:Module.finrank K M≤3:=by
    have hh:=L.finrank_range_add_finrank_ker
    rw [hL] at hh
    have he:=hRank (x+y)
    omega
  have hFK:2≤Module.finrank K F.ker:=by
    have hh:=F.finrank_range_add_finrank_ker
    change Module.finrank K M+Module.finrank K F.ker=Module.finrank K E at hh
    omega
  let J:Submodule K V:=(K∙x)⊔(K∙y)
  have hJ:Module.finrank K J=2:=by
    rw [show J=K∙x⊔K∙y from rfl,Submodule.finrank_sup_span_singleton hy,finrank_span_singleton hx]
  have hJtop:J≠⊤:=by intro he;rw [he,finrank_top,hV] at hJ;omega
  obtain ⟨z,hz⟩:∃ z:V,z∉J:=by
    by_contra! hn
    exact hJtop (eq_top_iff.mpr fun w _=>hn w)
  have hXYZ:J⊔K∙z=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hz,hJ,hV]
  let N:=F.ker
  let Z: N→ₗ[K]Y:=(bankEval E z).comp N.subtype
  have hZi:Function.Injective Z:=by
    intro u v huv
    have hu:F u.val=0:=LinearMap.mem_ker.mp u.property
    have hv:F v.val=0:=LinearMap.mem_ker.mp v.property
    have hux:u.val.val x=0:=congrArg Prod.fst hu
    have huy:u.val.val y=0:=congrArg Prod.snd hu
    have hvx:v.val.val x=0:=congrArg Prod.fst hv
    have hvy:v.val.val y=0:=congrArg Prod.snd hv
    let L:=u.val.val-v.val.val
    have hle:J⊔K∙z≤L.ker:=by
      apply sup_le
      · apply sup_le
        · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
          exact LinearMap.mem_ker.mpr (by change u.val.val x-v.val.val x=0;rw [hux,hvx,sub_zero])
        · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
          exact LinearMap.mem_ker.mpr (by change u.val.val y-v.val.val y=0;rw [huy,hvy,sub_zero])
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        exact LinearMap.mem_ker.mpr (by change u.val.val z-v.val.val z=0;exact sub_eq_zero.mpr huv)
    rw [hXYZ] at hle
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (Submodule.mem_top : w∈(⊤:Submodule K V))))
  let H:=Z.range
  have hH2:2≤Module.finrank K H:=by change 2≤Module.finrank K Z.range;rw [LinearMap.finrank_range_of_inj hZi];exact hFK
  have hHz:H≤(bankEval E z).range:=by rintro _ ⟨u,rfl⟩;exact ⟨u.val,rfl⟩
  have hzx:H≤(bankEval E (z+x)).range:=by
    rintro _ ⟨u,rfl⟩
    refine ⟨u.val,?_⟩
    have hh:u.val.val x=0:=congrArg Prod.fst (LinearMap.mem_ker.mp u.property : F u.val=0)
    change u.val.val (z+x)=u.val.val z
    rw [map_add,hh,add_zero]
  have hzy:H≤(bankEval E (z+y)).range:=by
    rintro _ ⟨u,rfl⟩
    refine ⟨u.val,?_⟩
    have hh:u.val.val y=0:=congrArg Prod.snd (LinearMap.mem_ker.mp u.property : F u.val=0)
    change u.val.val (z+y)=u.val.val z
    rw [map_add,hh,add_zero]
  have hzEq:H=(bankEval E z).range:=Submodule.eq_of_le_of_finrank_le hHz (by have hh:=hRank z;omega)
  have hzxEq:H=(bankEval E (z+x)).range:=Submodule.eq_of_le_of_finrank_le hzx (by have hh:=hRank (z+x);omega)
  have hzyEq:H=(bankEval E (z+y)).range:=Submodule.eq_of_le_of_finrank_le hzy (by have hh:=hRank (z+y);omega)
  have hxH:P≤H:=by
    rintro _ ⟨u,rfl⟩
    have h1:u.val (z+x)∈H:=hzxEq.symm ▸ ⟨u,rfl⟩
    have h2:u.val z∈H:=hzEq.symm ▸ ⟨u,rfl⟩
    have he:=H.sub_mem h1 h2
    change u.val x∈H
    simpa [map_add,add_sub_cancel_left] using he
  have hyH:Q≤H:=by
    rintro _ ⟨u,rfl⟩
    have h1:u.val (z+y)∈H:=hzyEq.symm ▸ ⟨u,rfl⟩
    have h2:u.val z∈H:=hzEq.symm ▸ ⟨u,rfl⟩
    have he:=H.sub_mem h1 h2
    change u.val y∈H
    simpa [map_add,add_sub_cancel_left] using he
  have hh:Module.finrank K ↥(P⊔Q)≤2:=(Submodule.finrank_mono (sup_le hxH hyH)).trans ((Submodule.finrank_mono hHz).trans (hRank z))
  change 2<Module.finrank K ↥(P⊔Q) at hBad
  omega

theorem large_bank_fixed_eval_plane
    (E:Submodule K (V→ₗ[K]Y)) (hV:Module.finrank K V=3) (hE:5≤Module.finrank K E)
    (hRank:∀ x,Module.finrank K (bankEval E x).range≤2) (x:V)
    (hx:Module.finrank K (bankEval E x).range=2):
    ∀ A∈E,∀ y,(A:V→ₗ[K]Y) y∈(bankEval E x).range:=by
  intro A hA y
  let P:=(bankEval E x).range
  let Q:=(bankEval E y).range
  have hle:=bankEval_pair_sum_le_two E hV hE hRank x y
  change Module.finrank K P=2 at hx
  change Module.finrank K ↥(P⊔Q)≤2 at hle
  have he:P=P⊔Q:=Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  change A y∈P
  rw [he]
  exact (show Q≤P⊔Q from le_sup_right) ⟨⟨A,hA⟩,rfl⟩

#print axioms bankEval_pair_sum_le_two
#print axioms large_bank_fixed_eval_plane
end Abstract
end M3Atoms
