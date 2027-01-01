import ConicGroupRankObstruction

/-! Nine scalar inner moments give the rank-saturated fifteen-
dimensional conic block identity after the native Hankel gauge.
No external tensor product or matrix-pencil classification. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K]
variable {n:Nat}

def momentHankel (ell:Fin 9→K):Matrix (Fin 5) (Fin 5) K:=
  fun p q=>ell ⟨p.val+q.val,by have hp:=p.isLt;have hq:=q.isLt;omega⟩

theorem conicGroupBlock_apply (u v:Fin n→Fin 5→K) (M:Fin n→MatThree K) (j:Fin n)
    (x y:ConicSplitIndex) :
    conicGroupBlock u v M j x y=u j x.1*M j x.2 y.2*v j y.1 := by
  simp [conicGroupBlock,Matrix.mul_apply,conicSplitLeft,conicSplitRight,ite_mul,mul_ite,mul_assoc]

theorem conic_moments_block_identity
    (t:Fin n→K) (M:Fin n→MatThree K) (ell:Fin 9→K)
    (hMom:∀ e:Fin 9,∑ j,(t j)^e.val • M j=ell e • (1:MatThree K))
    (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (hL:∀ x,L x=(momentHankel ell).mulVec x) :
    ∑ j,conicGroupBlock (fun j=>L.symm (powerVector5 (t j))) (fun j=>powerVector5 (t j)) M j=1 := by
  classical
  ext x y
  let u:=fun j:Fin n=>L.symm (powerVector5 (t j))
  let v:=fun j:Fin n=>powerVector5 (t j)
  have he:∑ j, (M j x.2 y.2 * v j y.1) • u j=
      if x.2=y.2 then Pi.single y.1 1 else 0 := by
    apply L.injective
    simp only [map_sum,map_smul,u,L.apply_symm_apply]
    rw [hL]
    funext p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,powerVector5]
    let e:Fin 9:=⟨p.val+y.1.val,by have hp:=p.isLt;have hq:=y.1.isLt;omega⟩
    have hh:=congrFun (congrFun (hMom e) x.2) y.2
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at hh
    have hl:∑ j, M j x.2 y.2 * (t j)^y.1.val * (t j)^p.val=
        ∑ j,(t j)^e.val*M j x.2 y.2 := by
      apply Finset.sum_congr rfl
      intro j _
      change _=(t j)^(p.val+y.1.val)*M j x.2 y.2
      rw [pow_add]
      ring
    rw [hl,hh]
    by_cases h:x.2=y.2
    · simp [h,momentHankel,e,Matrix.mulVec_single_one]
    · simp [h]
  have hh:=congrFun he x.1
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  simp only [Matrix.sum_apply,conicGroupBlock_apply,Matrix.one_apply]
  change ∑ j,u j x.1*M j x.2 y.2*v j y.1=if x=y then 1 else 0
  have hsum:∑ j,u j x.1*M j x.2 y.2*v j y.1=∑ j,(M j x.2 y.2*v j y.1)*u j x.1 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum,hh]
  by_cases h:x.2=y.2
  · simp [h,Pi.single_apply,Prod.ext_iff]
  · simp [h,Prod.ext_iff]

#print axioms conic_moments_block_identity
end M3Integration
