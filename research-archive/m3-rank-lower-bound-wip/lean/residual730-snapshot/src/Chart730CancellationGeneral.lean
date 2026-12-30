import Chart730Cancellation
/-! Remove the false assumption that the exceptional label is unassigned:
only distinctness from the six known mixed-bank slots is needed. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation
variable {K : Type*} [Field K]
theorem mixed730_sum_term_general (W : Fin 21→Mat3 (K:=K)) (f : Fin 21→K)
    (h : Fin 21) (hh : h∉mixedSet730)
    (hs : ∀ i∉insert h mixedSet730,f i=0) (t p : Fin 3) :
    (∑ i,f i*W i t p)=f h*W h t p+
      (f 1*W 1 t p+f 3*W 3 t p+f 8*W 8 t p+
        f 9*W 9 t p+f 10*W 10 t p+f 11*W 11 t p) := by
  classical
  calc
    (∑ i,f i*W i t p)=∑ i∈insert h mixedSet730,f i*W i t p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      simp [hs i hnot]
    _ = _ := by
      rw [Finset.sum_insert hh]
      simp [mixedSet730,Finset.sum_insert]
      ring

/-- All six local native cancellation consequences. In chart0 sigma=1 and
A=a; in chart1 sigma=-1 and A=1+a. -/
theorem mixed730_cancel_general (W : Fin 21→Mat3 (K:=K)) (f : Fin 21→K)
    (h : Fin 21) (hh : h∉mixedSet730) (c epsilon A sigma delta:K) (r:Fin 3→K)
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
    have he := mixed730_sum_term_general W f h hh hs t p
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

#print axioms mixed730_sum_term_general
#print axioms mixed730_cancel_general
end M3Low223
