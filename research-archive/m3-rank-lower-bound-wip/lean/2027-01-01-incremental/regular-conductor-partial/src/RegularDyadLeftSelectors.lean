import RegularDyadIndependentLeft
import Mathlib.LinearAlgebra.Basis.VectorSpace
/-! Choose literal labels as a basis of a finite left bank and extend
their coordinate evaluations to the ambient vectors. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K P I:Type*} [Field K] [Fintype P] [Fintype I]

theorem finite_left_bank_selectors (a:I→P→K) (n:ℕ)
    (hr:Module.finrank K (Submodule.span K (Set.range a))=n):
    ∃ e:Fin n→I,∃ p:Fin n→P→K,
      (∀ j k,dotProduct (p j) (a (e k))=if j=k then 1 else 0)∧
      (∀ i,a i=∑ j,dotProduct (p j) (a i)•a (e j))∧
      (∀ j,a (e j)≠0):=by
  classical
  obtain ⟨J,g,hg,hspan,hli⟩:=exists_linearIndependent' K a
  letI : Finite J:=Finite.of_injective g hg
  letI : Fintype J:=Fintype.ofFinite J
  have hcard:Fintype.card J=n:=by
    rwa [←finrank_span_eq_card hli,hspan]
  let q:=Fintype.equivFinOfCardEq hcard
  let e:Fin n→I:=g∘q.symm
  have he:LinearIndependent K (a∘e):=hli.comp q.symm q.symm.injective
  have hE:Submodule.span K (Set.range (a∘e))=Submodule.span K (Set.range a):=by
    rw [←hspan]
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨q.symm i,rfl⟩
    · rintro ⟨i,rfl⟩;exact ⟨q i,by simp [e]⟩
  let F:=bankMap (K:=K) (a∘e)
  have hF:Function.Injective F:=by
    intro x y heq
    apply sub_eq_zero.mp
    funext j
    have hh:F (x-y)=0:=by rw [map_sub,heq,sub_self]
    exact Fintype.linearIndependent_iff.mp he (x-y) hh j
  obtain ⟨R,hR⟩:=LinearMap.exists_leftInverse_of_injective F (LinearMap.ker_eq_bot.mpr hF)
  have hRF(x:Fin n→K):R (F x)=x:=by
    have hh:=congrArg (fun L:(Fin n→K)→ₗ[K](Fin n→K)=>L x) hR
    exact hh
  have hp0 (j:Fin n):∃ p:P→K,dotLin p=(LinearMap.proj j).comp R:=dotLin_surjective _
  choose p hp using hp0
  have hEval(j:Fin n)(x:P→K):dotProduct (p j) x=R x j:=by
    change dotLin (p j) x=_
    rw [hp];rfl
  refine ⟨e,p,?_,?_,fun j=>he.ne_zero j⟩
  · intro j k
    rw [hEval,show a (e k)=F (Pi.single k 1) by simp [F,bankMap,Pi.single_apply,ite_smul],hRF,Pi.single_apply]
    try split_ifs <;>simp_all [eq_comm]
  · intro i
    have hm:a i∈F.range:=by
      rw [show F.range=Submodule.span K (Set.range (a∘e)) from bankMap_range _,hE]
      exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨x,hx⟩:=hm
    simp_rw [hEval,←hx,hRF]
    rfl

#print axioms finite_left_bank_selectors
end M3Atoms
