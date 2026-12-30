import Chart730Projection
import Chart730Core
import CoefficientMaps
import Mathlib.Tactic.LinearCombination
/-! Native projected alpha slice and the exact six-known-plus-exception
cancellation. No rank or atom-capacity assertion is made here. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation
variable {K : Type*} [Field K]
def leftProj730 (d : K) (V : Mat3 (K:=K)) : M23 (K:=K) := proj730 d V.transpose

theorem projected_alpha730_zero {T : Tape730 (K:=K)} (h : T.BrentExact)
    (d : K) (w : Fin 3→K)
    (j : Fin 2) (s t p : Fin 3) :
    ∑ i, T.alpha (Matrix.vecMulVec ![0,d,1] w) i *
      leftProj730 d (T.V i) j s * T.W i t p = 0 := by
  let A : Mat3 (K:=K) := Matrix.vecMulVec ![0,d,1] w
  have h0 := h.alpha_slice A 0 s t p
  have h1 := h.alpha_slice A 1 s t p
  have h2 := h.alpha_slice A 2 s t p
  fin_cases j
  · simpa [leftProj730,proj730,A,Matrix.transpose_apply,Matrix.vecMulVec_apply] using h0
  · have hh :
        (∑ i, T.alpha A i * (T.V i 1 s-d*T.V i 2 s) * T.W i t p) =
          (∑ i,T.alpha A i * T.V i 1 s*T.W i t p) -
          d*(∑ i,T.alpha A i * T.V i 2 s*T.W i t p) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    simp only [leftProj730,proj730,Matrix.transpose_apply]
    change (∑ i,T.alpha A i*(T.V i 1 s-d*T.V i 2 s)*T.W i t p)=0
    rw [hh,h1,h2]
    by_cases hs : s=t <;> simp [hs,A,Matrix.vecMulVec_apply]

/-- Row-zero coefficients of the six displayed known matrices and the unknown.
The parameter t0=(1,0,epsilon) covers both chart0 and chart1. -/
def mixedKnown730 (c epsilon A sigma : K) (i : Fin 21) : Mat3 (K:=K) :=
  if i=1 then Matrix.vecMulVec ![1,0,epsilon] vec1
  else if i=3 then Matrix.vecMulVec ![1,0,epsilon] vec0
  else if i=8 then Matrix.vecMulVec ![1,0,epsilon] ![c,-1,1]
  else if i=9 then Matrix.vecMulVec ![A,0,A*epsilon+sigma] vec0
  else if i=10 then Matrix.vecMulVec vec2 vec1
  else if i=11 then Matrix.vecMulVec vec2 vec2
  else 0

def mixedUnknown730 (epsilon delta : K) (r : Fin 3→K) : Mat3 (K:=K) :=
  Matrix.vecMulVec vec2 r + delta • Matrix.vecMulVec ![1,0,epsilon] vec0

theorem mixedUnknown730_apply (epsilon delta:K) (r:Fin 3→K) (t p:Fin 3) :
    mixedUnknown730 epsilon delta r t p=
      vec2 t*r p+delta*((![1,0,epsilon]:Fin 3→K) t*vec0 p) := by rfl

def mixedSet730 : Finset (Fin 21) := {1,3,8,9,10,11}

theorem mixed730_sum_term (W : Fin 21→Mat3 (K:=K)) (f : Fin 21→K)
    (h : Fin 21) (hh : 13≤h.val)
    (hs : ∀ i∉insert h mixedSet730,f i=0) (t p : Fin 3) :
    (∑ i,f i*W i t p)=f h*W h t p+
      (f 1*W 1 t p+f 3*W 3 t p+f 8*W 8 t p+
        f 9*W 9 t p+f 10*W 10 t p+f 11*W 11 t p) := by
  classical
  have he : h∉mixedSet730 := by
    intro hin
    simp [mixedSet730] at hin
    rcases hin with h1|h1|h1|h1|h1|h1 <;> subst h <;> omega
  calc
    (∑ i,f i*W i t p)=∑ i∈insert h mixedSet730,f i*W i t p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      simp [hs i hnot]
    _ = _ := by
      rw [Finset.sum_insert he]
      simp [mixedSet730,Finset.sum_insert]
      ring

/-- All six local native cancellation consequences. In chart0 sigma=1 and
A=a; in chart1 sigma=-1 and A=1+a. -/
theorem mixed730_cancel (W : Fin 21→Mat3 (K:=K)) (f : Fin 21→K)
    (h : Fin 21) (hh : 13≤h.val) (c epsilon A sigma delta:K) (r:Fin 3→K)
    (hs : ∀ i∉insert h mixedSet730,f i=0)
    (hW : ∀ i∈mixedSet730, W i=mixedKnown730 c epsilon A sigma i)
    (hWh : W h=mixedUnknown730 epsilon delta r)
    (hz : ∀ t p,∑ i,f i*W i t p=0) :
    f 1=0 ∧ f 8=0 ∧ f 3 = -A*f 9-delta*f h ∧
      sigma*f 9= -r 0*f h ∧ f 10= -r 1*f h ∧ f 11= -r 2*f h := by
  classical
  have e (t p : Fin 3) : f h*(mixedUnknown730 epsilon delta r) t p+
      (f 1*(mixedKnown730 c epsilon A sigma 1) t p+
        f 3*(mixedKnown730 c epsilon A sigma 3) t p+
        f 8*(mixedKnown730 c epsilon A sigma 8) t p+
        f 9*(mixedKnown730 c epsilon A sigma 9) t p+
        f 10*(mixedKnown730 c epsilon A sigma 10) t p+
        f 11*(mixedKnown730 c epsilon A sigma 11) t p)=0 := by
    have he := mixed730_sum_term W f h hh hs t p
    rw [hz t p] at he
    rw [hWh,hW 1 (by simp [mixedSet730]),hW 3 (by simp [mixedSet730]),
      hW 8 (by simp [mixedSet730]),hW 9 (by simp [mixedSet730]),
      hW 10 (by simp [mixedSet730]),hW 11 (by simp [mixedSet730])] at he
    exact he.symm
  have h8 : f 8=0 := by
    simpa [mixedKnown730,mixedUnknown730_apply,vec0,vec1,vec2,Matrix.vecMulVec_apply] using e 0 2
  have h1 : f 1=0 := by
    simpa [mixedKnown730,mixedUnknown730_apply,vec0,vec1,vec2,Matrix.vecMulVec_apply,h8] using e 0 1
  have e00 := e 0 0
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  simp [mixedKnown730,mixedUnknown730_apply,vec0,vec1,vec2,Matrix.vecMulVec_apply,h1,h8] at e00 e20 e21 e22
  refine ⟨h1,h8,?_,?_,?_,?_⟩
  · linear_combination e00
  · linear_combination e20-epsilon*e00
  · linear_combination e21
  · linear_combination e22

#print axioms projected_alpha730_zero
#print axioms mixed730_sum_term
#print axioms mixed730_cancel
end M3Low223
