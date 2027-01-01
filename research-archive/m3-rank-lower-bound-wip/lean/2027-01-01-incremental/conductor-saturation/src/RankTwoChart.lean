import RankTwoSingularNet
import Mathlib.LinearAlgebra.Projection
/-! Choose literal input/output charts putting a rank-two linear map
in diag(1,1,0) form, using complements and the range isomorphism. -/
namespace M3Foundation
variable {K : Type*} [Field K]

def splitThree : (Fin 3→K) ≃ₗ[K] ((Fin 2→K)×K) where
  toFun x := (fun i=>x (Fin.castLE (by decide : 2≤3) i),x 2)
  invFun x := ![x.1 0,x.1 1,x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  map_add' x y := rfl
  map_smul' a x := rfl

theorem rankTwoRef_mulVec_chart (x : Fin 3→K) :
    rankTwoRef.mulVec x=![x 0,x 1,0] := by
  funext i
  fin_cases i <;> simp [rankTwoRef,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

variable {V S : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K S]

theorem rank_two_chart_exists (T : V→ₗ[K] S)
    (hV : Module.finrank K V=3) (hS : Module.finrank K S=3)
    (hr : Module.finrank K T.range=2) :
    ∃ (eV : (Fin 3→K) ≃ₗ[K] V) (eS : (Fin 3→K) ≃ₗ[K] S),
      ∀ x,T (eV x)=eS (rankTwoRef.mulVec x) := by
  classical
  let R := T.range
  let H := T.ker
  obtain ⟨X,hX⟩ := H.exists_isCompl
  obtain ⟨Y,hY⟩ := R.exists_isCompl
  let f := T.rangeRestrict.comp X.subtype
  have hfi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    have hk : x.val∈H := congrArg Subtype.val (show f x=0 from hx)
    exact Submodule.disjoint_def.mp hX.disjoint x.val hk x.property
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨v,hv⟩ := y.property
    have hm : v∈X⊔H := by rw [hX.symm.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨x,hx,u,hu,rfl⟩ := Submodule.mem_sup.mp hm
    refine ⟨⟨x,hx⟩,?_⟩
    apply Subtype.ext
    change T x=y.val
    change T (x+u)=y.val at hv
    rw [map_add,show T u=0 from hu,add_zero] at hv
    exact hv
  let e := LinearEquiv.ofBijective f ⟨hfi,hfs⟩
  have hdH := LinearMap.finrank_range_add_finrank_ker T
  rw [hr,hV] at hdH
  change 2+Module.finrank K H=3 at hdH
  have hH : Module.finrank K H=1 := by omega
  have hXd : Module.finrank K X=2 := e.finrank_eq.trans hr
  have hRd : Module.finrank K R=2 := hr
  have hYd : Module.finrank K Y=1 := by
    have hd := (Submodule.prodEquivOfIsCompl R Y hY).finrank_eq
    rw [Module.finrank_prod,hRd,hS] at hd
    omega
  let eX : (Fin 2→K) ≃ₗ[K] X := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hXd])
  let eH : K ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self,hH])
  let eY : K ≃ₗ[K] Y := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self,hYd])
  let eV := splitThree.trans ((eX.prodCongr eH).trans (Submodule.prodEquivOfIsCompl X H hX.symm))
  let eS := splitThree.trans (((eX.trans e).prodCongr eY).trans (Submodule.prodEquivOfIsCompl R Y hY))
  refine ⟨eV,eS,fun x=>?_⟩
  rw [rankTwoRef_mulVec_chart]
  let v : Fin 2→K := fun i=>x (Fin.castLE (by decide : 2≤3) i)
  have hx : (fun i:Fin 2=>(![x 0,x 1,0] : Fin 3→K) (Fin.castLE (by decide : 2≤3) i))=v := by
    funext i; fin_cases i <;> rfl
  change T ((eX v).val+(eH (x 2)).val)=
    (e (eX (fun i:Fin 2=>(![x 0,x 1,0] : Fin 3→K) (Fin.castLE (by decide : 2≤3) i)))).val+(eY 0).val
  rw [hx,map_add,show T (eH (x 2)).val=0 from (eH (x 2)).property,map_zero]
  change T (eX v).val+0=T (eX v).val+0
  rfl

#print axioms rank_two_chart_exists
end M3Foundation
