import MovingHankelPhysicalNormal
import RationalNativeQuartic

/-! A root of the short Hankel left-null polynomial yields an
actual rank-one physical test in the native quartic bank.
Synthetic division gives the exact consecutive row recurrence,
without a projective assignment or extra rank assumption. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor Module
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def quinticRootCoeffs (t:F) (b:Fin 6→F):Fin 5→F:=
  ![b 1+t*b 2+t^2*b 3+t^3*b 4+t^4*b 5,
    b 2+t*b 3+t^2*b 4+t^3*b 5,
    b 3+t*b 4+t^2*b 5,b 4+t*b 5,b 5]

theorem quinticRootCells (t:F) (b:Fin 6→F)
    (ht:∑j:Fin 6,b j*t^j.val=0):
    let q:=quinticRootCoeffs t b
    b 0= -t*q 0∧b 1=q 0-t*q 1∧b 2=q 1-t*q 2∧
    b 3=q 2-t*q 3∧b 4=q 3-t*q 4∧b 5=q 4 := by
  simp [quinticRootCoeffs]
  refine ⟨?_,?_,?_,?_⟩ <;> try ring
  simp [Fin.sum_univ_succ] at ht
  linear_combination ht

theorem quinticRootCoeffs_nonzero (t:F) (b:Fin 6→F) (hb:b≠0)
    (ht:∑j:Fin 6,b j*t^j.val=0):quinticRootCoeffs t b≠0 := by
  intro hz
  have hh:=quinticRootCells t b ht
  rw [hz] at hh
  apply hb
  funext j
  fin_cases j <;> simp at hh <;> aesop

def quarticHankelTest (r:Fin 7→Fin 3→F) (q:Fin 5→F):MatThree F:=
  ∑j:Fin 5,q j • movingHankelFiveTests r j

theorem hankel_left_null_root_rankone
    (r:Fin 7→Fin 3→F) (b:Fin 6→F) (t:F)
    (h0:∀s:Fin 3,∑j:Fin 6,b j*r (Fin.castLE (by decide:6≤7) j) s=0)
    (h1:∀s:Fin 3,∑j:Fin 6,b j*r ⟨j.val+1,by omega⟩ s=0)
    (ht:∑j:Fin 6,b j*t^j.val=0):
    quarticHankelTest r (quinticRootCoeffs t b)=
      Matrix.vecMulVec (affineQuad t) ((quarticHankelTest r (quinticRootCoeffs t b)).row 0) := by
  let q:=quinticRootCoeffs t b
  have hb:=quinticRootCells t b ht
  have he(p s:Fin 3):quarticHankelTest r q p s=∑j:Fin 5,q j*r ⟨j.val+p.val,by omega⟩ s:=by
    simp [quarticHankelTest,movingHankelFiveTests,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hrow1(s:Fin 3):quarticHankelTest r q 1 s=t*quarticHankelTest r q 0 s:=by
    have hh:=h0 s
    rw [he,he]
    simp [Fin.sum_univ_succ] at hh ⊢
    rw [hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2] at hh
    linear_combination hh
  have hrow2(s:Fin 3):quarticHankelTest r q 2 s=t*quarticHankelTest r q 1 s:=by
    have hh:=h1 s
    rw [he,he]
    simp [Fin.sum_univ_succ] at hh ⊢
    rw [hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2] at hh
    linear_combination hh
  ext p s
  fin_cases p
  · simp [affineQuad,Matrix.vecMulVec_apply]
  · simpa [affineQuad,Matrix.vecMulVec_apply] using hrow1 s
  · change quarticHankelTest r q 2 s=t^2*quarticHankelTest r q 0 s
    rw [hrow2,hrow1,pow_two,mul_assoc]

theorem quartic_native_root_test_nonzero {n:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (C:Fin 5→MatThree F) (hCI:LinearIndependent F C)
    (r:Fin 7→Fin 3→F) (G:MatThree F) (hC:∀j,G*C j=movingHankelFiveTests r j)
    (g:I→Fin n) (w:I→F) (t:Fin n→F) (hCoeff:∀p,T.gamma (C p)=conicWord g w t p)
    (b:Fin 6→F) (hb:b≠0) (z:F)
    (h0:∀s:Fin 3,∑j:Fin 6,b j*r (Fin.castLE (by decide:6≤7) j) s=0)
    (h1:∀s:Fin 3,∑j:Fin 6,b j*r ⟨j.val+1,by omega⟩ s=0)
    (hz:∑j:Fin 6,b j*z^j.val=0):
    ∃ D:MatThree F,D≠0∧(∃s:Fin 3→F,G*D=Matrix.vecMulVec (affineQuad z) s)∧
      ∀i,T.gamma D i=w i*(∑j:Fin 5,quinticRootCoeffs z b j*t (g i)^j.val) := by
  let q:=quinticRootCoeffs z b
  let D:MatThree F:=∑j:Fin 5,q j • C j
  have hD:D≠0:=by
    intro hz'
    exact quinticRootCoeffs_nonzero z b hb hz (funext fun j=>Fintype.linearIndependent_iff.mp hCI q hz' j)
  have he:G*D=quarticHankelTest r q:=by
    simp [D,quarticHankelTest,Matrix.mul_sum,Matrix.mul_smul,hC]
  refine ⟨D,hD,⟨(quarticHankelTest r q).row 0,?_⟩,?_⟩
  · rw [he]
    exact hankel_left_null_root_rankone r b z h0 h1 hz
  · intro i
    change T.gammaLin (∑j:Fin 5,q j • C j) i=_
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,hCoeff,conicWord,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

/-- The projective infinity root needs no reparametrization. It is
exactly a vanishing leading coefficient of the left-null quintic. -/
theorem hankel_left_null_infinity_rankone
    (r:Fin 7→Fin 3→F) (b:Fin 6→F)
    (h0:∀s:Fin 3,∑j:Fin 6,b j*r (Fin.castLE (by decide:6≤7) j) s=0)
    (h1:∀s:Fin 3,∑j:Fin 6,b j*r ⟨j.val+1,by omega⟩ s=0)
    (hInf:b 5=0):
    let q:Fin 5→F:=fun j=>b (Fin.castLE (by decide:5≤6) j)
    quarticHankelTest r q=Matrix.vecMulVec (Pi.single 2 1) ((quarticHankelTest r q).row 2) := by
  intro q
  have he(p s:Fin 3):quarticHankelTest r q p s=∑j:Fin 5,q j*r ⟨j.val+p.val,by omega⟩ s:=by
    simp [quarticHankelTest,movingHankelFiveTests,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hz0(s:Fin 3):quarticHankelTest r q 0 s=0:=by
    rw [he]
    have hh:=h0 s
    simp [Fin.sum_univ_succ,hInf,q] at hh ⊢
    exact hh
  have hz1(s:Fin 3):quarticHankelTest r q 1 s=0:=by
    rw [he]
    have hh:=h1 s
    simp [Fin.sum_univ_succ,hInf,q] at hh ⊢
    exact hh
  ext p s
  fin_cases p <;> simp [Matrix.vecMulVec_apply,hz0,hz1,Pi.single_apply]

set_option pp.fullNames true
#print axioms quinticRootCells
#print axioms quinticRootCoeffs_nonzero
#print axioms hankel_left_null_root_rankone
#print axioms quartic_native_root_test_nonzero
#print axioms hankel_left_null_infinity_rankone
end M3Integration
