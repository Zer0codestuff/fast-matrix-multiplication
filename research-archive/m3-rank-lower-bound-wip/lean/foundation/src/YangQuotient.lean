import WeakPlane
/-! The reusable two-map quotient dimension lemma underlying the
rank-two-normal rectangular hyperplane lower bound. -/
namespace M3Native
variable {K X Y : Type*} [Field K]
variable [AddCommGroup X] [Module K X] [Module.Finite K X]
variable [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

theorem yang_quotient_dim
    (L : Submodule K Y) (f0 f1 f2 : X →ₗ[K] Y)
    (h0 : ∀ x,f0 x∈L) (h1 : ∀ x,f1 x∈L) (h2 : ∀ x,f2 x∈L)
    (hf0 : Function.Injective f0)
    (hjoint : ∀ x, f1 x∈f0.range → f2 x∈f0.range → x=0) :
    3*Module.finrank K X≤2*Module.finrank K L := by
  let g0 := f0.codRestrict L h0
  let g1 := f1.codRestrict L h1
  let g2 := f2.codRestrict L h2
  let J := g0.range
  let q := J.mkQ
  let F := (q.comp g1).prod (q.comp g2)
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have he := LinearMap.mem_ker.mp hx
    have hq1 : q (g1 x)=0 := congrArg Prod.fst he
    have hq2 : q (g2 x)=0 := congrArg Prod.snd he
    have hm1 : g1 x∈J := by rw [← Submodule.ker_mkQ J]; exact LinearMap.mem_ker.mpr hq1
    have hm2 : g2 x∈J := by rw [← Submodule.ker_mkQ J]; exact LinearMap.mem_ker.mpr hq2
    obtain ⟨u,hu⟩ := hm1
    obtain ⟨v,hv⟩ := hm2
    exact hjoint x ⟨u,congrArg Subtype.val hu⟩ ⟨v,congrArg Subtype.val hv⟩
  have hg0 : Function.Injective g0 := fun x y hxy => hf0 (congrArg Subtype.val hxy)
  have hJ := (LinearEquiv.ofInjective _ hg0).finrank_eq
  change Module.finrank K X=Module.finrank K J at hJ
  have hd := LinearMap.finrank_le_finrank_of_injective hF
  change Module.finrank K X≤Module.finrank K ((L ⧸ J)×(L ⧸ J)) at hd
  rw [Module.finrank_prod] at hd
  have hQ := Submodule.finrank_quotient_add_finrank J
  omega

#print axioms yang_quotient_dim
end M3Native
