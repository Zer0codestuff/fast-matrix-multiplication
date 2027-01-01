import ActiveResponseFactorization
import NativeSandwich

/-! When inactive W factors are a normal basis (n17), exact native
sandwich gives the full physical response equation A_j=τ_j I−P ℓ_j.
No rank or stationarity assumptions beyond the already established
literal all-low support and complementary basis. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem inactive_basis_native_response
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (G:Finset I) (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (L:Submodule K (MatThree K)) (hW:∀ i∉G,T.W i∈L) {d:Nat}
    (B:Basis (Fin d) K (activeResponseSpace T G a L))
    (coord:L≃ₗ[K]({i // i∈(Finset.univ\G : Finset I)}→K))
    (hcoord:∀ v, (coord.symm v).val=∑ i:{i // i∈(Finset.univ\G : Finset I)},v i • T.W i.val) :
    ∃ ell:({i // i∈(Finset.univ\G : Finset I)})→Matrix (Fin d) (Fin 3) K,
      ∀ j X,T.V j.val*X.val*T.U j.val=coord X j • (1:MatThree K)-
        activeResponseMatrix T G a L B X*ell j := by
  let J:={i // i∈(Finset.univ\G : Finset I)}
  let P:=activeResponseMatrix T G a L B
  let D(q:Fin 3)(s:Fin d):L:=activeResponseSandwichToNormal T hT G a b hU L hW q (B s)
  let ell(j:J):Matrix (Fin d) (Fin 3) K:=fun s q=>coord (D q s) j
  refine ⟨ell,?_⟩
  intro j X
  ext p q
  let v:J→K:=fun j=>(T.V j.val*X.val*T.U j.val) p q
  have h:=native_sandwich T hT X.val q p
  let f:I→MatThree K:=fun i=>(T.V i*X.val*T.U i) p q • T.W i
  change (∑ i,f i)=if q=p then X.val else 0 at h
  have hsum:∑ i∈G,f i+∑ i∈Finset.univ\G,f i=∑ i,f i:=by
    rw [add_comm];exact Finset.sum_sdiff (Finset.subset_univ G)
  have heA:(∑ i∈G,f i)=((∑ s:Fin d,P X p s • D q s :L):MatThree K) := by
    have hh:=activeResponseSandwich_coordinate T hT G a b hU L hW B X p q
    change (∑ s:Fin d,P X p s • D q s :L)=_ at hh
    rw [hh]
    exact (activeResponseSandwich_exact T hT G a b hU L hW X p q).symm
  have heI:∑ i∈Finset.univ\G,f i=(coord.symm v).val:=by
    rw [hcoord]
    exact Finset.sum_subtype (Finset.univ\G:Finset I) (fun _=>Iff.rfl) f
  rw [←hsum,heA,heI] at h
  have hL:(∑ s:Fin d,P X p s • D q s :L)+coord.symm v=if p=q then X else 0 := by
    apply Subtype.ext
    by_cases hEq:p=q
    · subst q;simpa using h
    · simpa [hEq,Ne.symm hEq] using h
  have hh:=congrFun (congrArg coord hL) j
  simp only [map_add,map_sum,map_smul,LinearEquiv.apply_symm_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  change (∑ s:Fin d,P X p s*ell j s q)+v j=coord (if p=q then X else 0) j at hh
  by_cases hpq:p=q
  · rw [if_pos hpq] at hh
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Matrix.mul_apply,if_pos hpq,mul_one]
    change v j=coord X j-(∑ s:Fin d,P X p s*ell j s q)
    linear_combination hh
  · rw [if_neg hpq,map_zero,Pi.zero_apply] at hh
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Matrix.mul_apply,if_neg hpq,mul_zero]
    change v j=0-(∑ s:Fin d,P X p s*ell j s q)
    linear_combination hh

set_option pp.fullNames true
#print axioms inactive_basis_native_response
end M3Integration
