import FrobNormalDual
import HankelRankone
import Mathlib.Algebra.Polynomial.Roots

/-! Explicit rank-two normal to the symmetric Hankel5 locus avoiding
any finite collection of nonzero linear restrictions. The rational
curve avoids irreducible-determinant and algebraic-geometric APIs. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module Polynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

def hankelNormalLin : (Fin 4→K)→ₗ[K] MatThree K where
  toFun x:=!![0,x 0,x 1; -x 0,x 2,x 3; -x 1-x 2,-x 3,0]
  map_add' x y:=by ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply,Pi.add_apply] <;> ring
  map_smul' c x:=by ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem hankelNormal_det (x:Fin 4→K):(hankelNormalLin x).det=x 2*(x 1^2+x 1*x 2-x 0*x 3) := by
  simp [Matrix.det_fin_three,hankelNormalLin]
  ring

private theorem hankelMap_entry (y:Fin 5→K) (i j:Fin 3) :
    hankelMap K y i j = y ⟨i.val+j.val,by have hi:=i.isLt;have hj:=j.isLt;omega⟩ := rfl

theorem hankelNormal_mem (x:Fin 4→K):hankelNormalLin x∈frobNormalBank (hankelBank K) := by
  apply (mem_frobNormalBank_iff _ _).mpr
  intro C hC
  rw [←hankelMap_range] at hC
  obtain ⟨y,rfl⟩:=hC
  rw [frobToDual_apply]
  simp [hankelNormalLin,hankelMap_entry,Fin.sum_univ_three]
  ring

theorem hankelNormal_range : (hankelNormalLin (K:=K)).range=frobNormalBank (hankelBank K) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩;exact hankelNormal_mem x
  · intro N hN
    have h(k:Fin 5):frobToDual N (hankelMap K (Pi.single k 1))=0 :=
      (mem_frobNormalBank_iff _ _).mp hN _ (by rw [←hankelMap_range];exact ⟨_,rfl⟩)
    have h0:N 0 0=0 := by simpa [frobToDual_apply,hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 0
    have h1:N 0 1+N 1 0=0 := by simpa [frobToDual_apply,hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 1
    have h2:N 0 2+N 1 1+N 2 0=0 := by simpa [frobToDual_apply,hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 2
    have h3:N 1 2+N 2 1=0 := by simpa [frobToDual_apply,hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 3
    have h4:N 2 2=0 := by simpa [frobToDual_apply,hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 4
    refine ⟨![N 0 1,N 0 2,N 1 1,N 1 2],?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hankelNormalLin,h0,h4] <;> first | linear_combination -h1 | linear_combination -h2 | linear_combination -h3 | linear_combination h1 | linear_combination h2 | linear_combination h3

theorem hankelNormal_injective : Function.Injective (hankelNormalLin (K:=K)) := by
  intro x y he
  funext k
  fin_cases k
  · exact congrFun (congrFun he 0) 1
  · exact congrFun (congrFun he 0) 2
  · exact congrFun (congrFun he 1) 1
  · exact congrFun (congrFun he 1) 2

theorem hankelNormal_finrank : Module.finrank K (frobNormalBank (hankelBank K))=4 := by
  rw [←hankelNormal_range,←(LinearEquiv.ofInjective hankelNormalLin hankelNormal_injective).finrank_eq]
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem hankelNormal_transpose_mem (N:MatThree K) (hN:N∈frobNormalBank (hankelBank K)) :
    N.transpose∈frobNormalBank (hankelBank K) := by
  rw [←hankelNormal_range] at hN ⊢
  obtain ⟨x,rfl⟩:=hN
  refine ⟨![-x 0,-x 1-x 2,x 2,-x 3],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hankelNormalLin,Matrix.transpose_apply] <;> ring

def singularNormalParameter (t:K):Fin 4→K:=![t^3,t,1,(t^2+t)/t^3]

def normalAvoidPoly (c:Fin 4→K):Polynomial K:=
  C (c 0)*X^6+C (c 1)*X^4+C (c 2)*X^3+C (c 3)*X^2+C (c 3)*X

theorem normalAvoidPoly_ne_zero (c:Fin 4→K)(hc:c≠0):normalAvoidPoly c≠0 := by
  intro hz
  have h0:=congrArg (fun p:Polynomial K=>p.coeff 6) hz
  have h1:=congrArg (fun p:Polynomial K=>p.coeff 4) hz
  have h2:=congrArg (fun p:Polynomial K=>p.coeff 3) hz
  have h3:=congrArg (fun p:Polynomial K=>p.coeff 2) hz
  simp [normalAvoidPoly,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X] at h0 h1 h2 h3
  apply hc
  funext i
  fin_cases i <;> assumption

theorem normalAvoidPoly_eval (c:Fin 4→K)(t:K)(ht:t≠0):
    (normalAvoidPoly c).eval t=t^3*dotProduct c (singularNormalParameter t) := by
  simp [normalAvoidPoly,singularNormalParameter,dotProduct,Fin.sum_univ_succ]
  field_simp [ht]
  ring

theorem singular_hankel_normal_avoids_finite_linears
    {J:Type*} [Fintype J] (f:J→Module.Dual K (MatThree K))
    (hf:∀ j,∃ N∈frobNormalBank (hankelBank K), f j N≠0) :
    ∃ N∈frobNormalBank (hankelBank K), N.det=0 ∧ ∀ j,f j N≠0 := by
  classical
  have hx(j:J):∃ c:Fin 4→K,dotLin c=(f j).comp hankelNormalLin :=dotLin_surjective _
  choose c hc using hx
  have hc0(j:J):c j≠0 := by
    obtain ⟨N,hN,hn⟩:=hf j
    rw [←hankelNormal_range] at hN
    obtain ⟨x,rfl⟩:=hN
    intro hz
    have he:=congrArg (fun g:Module.Dual K (Fin 4→K)=>g x) (hc j)
    simp [hz,dotLin,LinearMap.comp_apply] at he
    exact hn he.symm
  let bad:Set K:=(⋃ j:J,{t:K|(normalAvoidPoly (c j)).IsRoot t})∪{0}
  have hbad:bad.Finite := (Set.finite_iUnion (fun j=>Polynomial.finite_setOf_isRoot (normalAvoidPoly_ne_zero _ (hc0 j)))).union (Set.finite_singleton 0)
  obtain ⟨t,ht⟩:=hbad.infinite_compl.nonempty
  have ht0:t≠0:=fun he=>ht (Or.inr he)
  let x:=singularNormalParameter t
  let N:=hankelNormalLin x
  have hdet:N.det=0 := by rw [hankelNormal_det];simp [x,singularNormalParameter];field_simp [ht0];ring
  refine ⟨N,hankelNormal_mem x,hdet,?_⟩
  intro j hj
  have he:=congrArg (fun g:Module.Dual K (Fin 4→K)=>g x) (hc j)
  change dotProduct (c j) x=f j N at he
  have hroot:(normalAvoidPoly (c j)).IsRoot t := by
    change (normalAvoidPoly (c j)).eval t=0
    rw [normalAvoidPoly_eval _ _ ht0,he,hj,mul_zero]
  exact ht (Or.inl (Set.mem_iUnion.mpr ⟨j,hroot⟩))

set_option pp.fullNames true
#print axioms hankelNormal_range
#print axioms hankelNormal_finrank
#print axioms hankelNormal_transpose_mem
#print axioms singular_hankel_normal_avoids_finite_linears
end M3Integration
