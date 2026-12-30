import ExactPlaneSeven
import Mathlib.Tactic.FieldSimp
/-! Normalize an exact-seven rank-one selector to the literal held column
at the singled-out old station label. This follows from the native product. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem isolated_selector_column
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a r q p qX:Fin 3→K) (ha:a≠0) (hr:r≠0) (hq:q≠0) (hqX:qX≠0)
    (X:I) (hγ:T.gamma (Matrix.vecMulVec a r) X≠0)
    (hα:T.alpha (Matrix.vecMulVec q p) X≠0)
    (hV:T.V X=Matrix.vecMulVec qX r)
    (hs:∀ i,i≠X→T.gamma (Matrix.vecMulVec a r) i*
      T.alpha (Matrix.vecMulVec q p) i=0) :
    ∃ z:K,z≠0∧q=z • qX := by
  classical
  let C:=Matrix.vecMulVec a r
  let A:=Matrix.vecMulVec q p
  let c:=T.gamma C X*T.alpha A X
  have hc:c≠0:=mul_ne_zero hγ hα
  have he: c • T.V X=A*C:=by
    rw [←h.mul_cycleAC]
    symm
    apply Finset.sum_eq_single X
    · intro i hi hne
      simp [C,A,hs i hne]
    · simp
  have he0: c • T.V X=Matrix.vecMulVec q p*Matrix.vecMulVec a r:=he
  rw [hV,Matrix.vecMulVec_mul_vecMulVec] at he0
  have hn:dotProduct p a≠0:=by
    intro hz
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hqX
    obtain ⟨s,hss⟩:=M3Pointcap.exists_nonzero_coord hr
    rw [hz,zero_smul] at he0
    have hh:=congrFun (congrFun he0 j) s
    have ee:c*(qX j*r s)=0:=by simpa [Matrix.vecMulVec_apply] using hh
    exact (mul_ne_zero hc (mul_ne_zero hj hss)) ee
  obtain ⟨s,hss⟩:=M3Pointcap.exists_nonzero_coord hr
  refine ⟨c/dotProduct p a,div_ne_zero hc hn,?_⟩
  funext j
  have hh:=congrFun (congrFun he0 j) s
  have ee:c*(qX j*r s)=q j*(dotProduct p a*r s):=by simpa [Matrix.vecMulVec_apply] using hh
  have ee':c*qX j=q j*dotProduct p a:=by
    apply (mul_right_cancel₀ hss)
    simpa [mul_assoc] using ee
  change q j=c/dotProduct p a*qX j
  apply (mul_right_cancel₀ hn)
  calc
    q j*dotProduct p a=c*qX j:=ee'.symm
    _=(c/dotProduct p a*qX j)*dotProduct p a:=by field_simp

theorem exact_seven_selector_literal_col [IsAlgClosed K]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (a r qX:Fin 3→K) (ha:a≠0) (hr:r≠0) (hX:qX≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (I₀:Finset I) (h7:I₀.card=7)
    (hI₀:∀ i∈I₀,wRow T r i=0)
    (hn:∀ i∈Finset.univ\I₀,wRow T r i≠0)
    (X:I) (hj:X∈activeSlice T (Matrix.vecMulVec a r))
    (hV:T.V X=Matrix.vecMulVec qX r) :
    ∃ p:Fin 3→K,p≠0∧
      T.alpha (Matrix.vecMulVec qX p) X=1 ∧
      ∀ i∉I₀,i≠X→T.alpha (Matrix.vecMulVec qX p) i=0 := by
  classical
  obtain ⟨q,hq,hp,hα,hs⟩:=exact_seven_selector h hI a r ha hr h3 I₀ h7 hI₀ hn X hj
  let p:=wRow T r X
  have hγ:T.gamma (Matrix.vecMulVec a r) X≠0:=by simpa [activeSlice] using hj
  have hs' (i:I) (hi:i≠X):T.gamma (Matrix.vecMulVec a r) i*
      T.alpha (Matrix.vecMulVec q p) i=0:=by
    by_cases hmem:i∈I₀
    · rw [gamma_outer_wRow,hI₀ i hmem,zero_dotProduct,zero_mul]
    · rw [hs i hmem hi,mul_zero]
  obtain ⟨z,hz,hqeq⟩:=isolated_selector_column h a r q p qX ha hr hq hX X hγ
    (by change T.alpha (Matrix.vecMulVec q p) X≠0; rw [hα]; exact one_ne_zero) hV hs'
  have he:Matrix.vecMulVec qX (z • p)=Matrix.vecMulVec q p:=by
    rw [hqeq]
    ext i j
    simp [Matrix.vecMulVec_apply,mul_left_comm,mul_assoc,mul_comm]
  exact ⟨z • p,smul_ne_zero hz hp,by rwa [he],by
    intro i hi hne
    rw [he]; exact hs i hi hne⟩

#print axioms isolated_selector_column
#print axioms exact_seven_selector_literal_col
end M3Low223
