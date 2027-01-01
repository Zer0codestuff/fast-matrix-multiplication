import OffDiagonalSelector
import Mathlib.Data.Set.Finite.Lattice

/-! Explicit infinity of the rank-one projective locus when the normalized
offdiagonal pencil cycle polynomial is identically zero. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K] [Infinite K]

def rankOneLines (W:Submodule K (MatThree K)) : Set (Submodule K (MatThree K)) :=
  {L | ∃ a b:Fin 3→K,a≠0 ∧ b≠0 ∧ Matrix.vecMulVec a b∈W ∧ L=K∙Matrix.vecMulVec a b}

def badPencilParameters (x y:Fin 3→K) : Set K :=
  ⋃ z:Fin 3×Fin 3, {t:K | offPencil x y 1 t z.1 z.2=0}

theorem badPencilParameters_finite (x y:Fin 3→K) :
    (badPencilParameters x y).Finite := by
  apply Set.finite_iUnion
  intro z
  apply Set.Subsingleton.finite
  intro t ht u hu
  change 1+t*x z.1*y z.2=0 at ht
  change 1+u*x z.1*y z.2=0 at hu
  by_contra htu
  have he:(t-u)*(x z.1*y z.2)=0 := by linear_combination ht-hu
  have hxy := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr htu)
  rw [mul_assoc,hxy,mul_zero,add_zero] at ht
  exact one_ne_zero ht

theorem goodPencil_nonzero (x y:Fin 3→K) (t:↥((badPencilParameters x y)ᶜ))
    (i j:Fin 3) : offPencil x y 1 t.val i j≠0 := by
  intro he
  exact t.property (Set.mem_iUnion.mpr ⟨(i,j),he⟩)

noncomputable def completedPencilLine (x y:Fin 3→K) (t:K) :
    Submodule K (MatThree K) :=
  K∙Matrix.vecMulVec (completionLeft (offPencil x y 1 t))
      (completionRight (offPencil x y 1 t))

theorem completedPencilLine_mem (W:Submodule K (MatThree K))
    (hdiag:∀ M:MatThree K,(∀ i j,i≠j→M i j=0)→M∈W)
    (x y:Fin 3→K) (hP:∀ l m,offPencil x y l m∈W)
    (hcycle:∀ l m,cycleDifference (offPencil x y l m)=0)
    (t:↥((badPencilParameters x y)ᶜ)) :
    completedPencilLine x y t.val∈rankOneLines W := by
  let M:=offPencil x y 1 t.val
  let a:=completionLeft M
  let b:=completionRight M
  have hn : a 0*b 1≠0:=completion_offDiagonal_nonzero M
    (fun i j _=>goodPencil_nonzero x y t i j) (hcycle 1 t.val) 0 1 (by decide)
  have ha:a≠0:=fun h=>hn (by rw [h,Pi.zero_apply,zero_mul])
  have hb:b≠0:=fun h=>hn (by rw [h,Pi.zero_apply,mul_zero])
  exact ⟨a,b,ha,hb,completion_in_normalizedBank W hdiag x y hP 1 t.val (hcycle 1 t.val),rfl⟩

theorem completedPencilLine_injective (x y:Fin 3→K)
    (hcycle:∀ l m,cycleDifference (offPencil x y l m)=0)
    (hIndep:∀ l m:K,(∀ i j:Fin 3,i≠j → offPencil x y l m i j=0)→l=0 ∧ m=0) :
    Function.Injective (fun t:↥((badPencilParameters x y)ᶜ)=>completedPencilLine x y t.val) := by
  intro t u he
  let Mt:=offPencil x y 1 t.val
  let Mu:=offPencil x y 1 u.val
  let Ct:=Matrix.vecMulVec (completionLeft Mt) (completionRight Mt)
  let Cu:=Matrix.vecMulVec (completionLeft Mu) (completionRight Mu)
  have hline:K∙Ct=K∙Cu:=he
  have hm:Cu∈K∙Ct:=hline.symm ▸ Submodule.mem_span_singleton_self Cu
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  have hscaleU:completionScale Mu≠0 := mul_ne_zero
    (mul_ne_zero (goodPencil_nonzero x y u 0 1) (goodPencil_nonzero x y u 0 2))
    (goodPencil_nonzero x y u 1 2)
  have hscaleT:completionScale Mt≠0 := mul_ne_zero
    (mul_ne_zero (goodPencil_nonzero x y t 0 1) (goodPencil_nonzero x y t 0 2))
    (goodPencil_nonzero x y t 1 2)
  have hoff (i j:Fin 3) (hij:i≠j):
      completionScale Mu*Mu i j = c*(completionScale Mt*Mt i j) := by
    have hh:=congrFun (congrFun hc i) j
    change c*(completionLeft Mt i*completionRight Mt j)=completionLeft Mu i*completionRight Mu j at hh
    rw [completion_offDiagonal Mt (hcycle 1 t.val) i j hij,
      completion_offDiagonal Mu (hcycle 1 u.val) i j hij] at hh
    exact hh.symm
  let l:=completionScale Mu-c*completionScale Mt
  let m:=completionScale Mu*u.val-c*completionScale Mt*t.val
  have hzero (i j:Fin 3) (hij:i≠j):offPencil x y l m i j=0 := by
    have hh:=hoff i j hij
    change completionScale Mu*(1+u.val*x i*y j)=
      c*(completionScale Mt*(1+t.val*x i*y j)) at hh
    unfold offPencil l m
    linear_combination hh
  obtain ⟨hl,hm⟩:=hIndep l m hzero
  have hl' : completionScale Mu=c*completionScale Mt:=sub_eq_zero.mp hl
  have hm' : completionScale Mu*u.val=c*completionScale Mt*t.val:=sub_eq_zero.mp hm
  rw [←hl'] at hm'
  exact Subtype.ext (mul_left_cancel₀ hscaleU hm').symm

theorem normalizedBank_infiniteRankOneLines (W:Submodule K (MatThree K))
    (hdiag:∀ M:MatThree K,(∀ i j,i≠j→M i j=0)→M∈W)
    (x y:Fin 3→K) (hP:∀ l m,offPencil x y l m∈W)
    (hcycle:∀ l m,cycleDifference (offPencil x y l m)=0)
    (hIndep:∀ l m:K,(∀ i j:Fin 3,i≠j → offPencil x y l m i j=0)→l=0 ∧ m=0) :
    (rankOneLines W).Infinite := by
  letI : Infinite ↥((badPencilParameters x y)ᶜ) :=
    Set.infinite_coe_iff.mpr (badPencilParameters_finite x y).infinite_compl
  have hi := Set.infinite_range_of_injective (completedPencilLine_injective x y hcycle hIndep)
  apply hi.mono
  rintro _ ⟨t,rfl⟩
  exact completedPencilLine_mem W hdiag x y hP hcycle t

#print axioms badPencilParameters_finite
#print axioms completedPencilLine_injective
#print axioms normalizedBank_infiniteRankOneLines
end M3Integration
