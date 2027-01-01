import VProbeBank627
/-! Native probe equations after removing precisely the thirteen assigned
labels. The tester is an explicit matrix trace calculation, all fields. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem Vprobe_native627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (A:M3Low223.Mat3 (K:=K)) (hn:∀i:Fin 21,13≤ i.val→(T.rotate).alpha A i=0)
    (j:Fin 6):
    probeNative627 (Vprobe627 P.p j) A=
      (T.rotate).alpha A 0*probe627 (Vprobe627 P.p j) (T.W 0) (T.U 0)+
      (T.rotate).alpha A 1*probe627 (Vprobe627 P.p j) (T.W 1) (T.U 1)+
      (T.rotate).alpha A 2*probe627 (Vprobe627 P.p j) (T.W 2) (T.U 2)+
      (T.rotate).alpha A 3*probe627 (Vprobe627 P.p j) (T.W 3) (T.U 3)+
      (T.rotate).alpha A 4*probe627 (Vprobe627 P.p j) (T.W 4) (T.U 4)+
      (T.rotate).alpha A 5*probe627 (Vprobe627 P.p j) (T.W 5) (T.U 5):=by
  apply native_probe_six627 P.exact.rotate A
  intro i hi
  by_cases hua:(13:Nat)≤ i.val
  · rw [hn i hua,zero_mul]
  · have hs:(6:Nat)≤ i.val:=by
      by_contra! h
      apply hi
      have hh:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    change (T.rotate).alpha A i*probe627 (Vprobe627 P.p j) (T.W i) (T.U i)=0
    rw [Vprobe_solos627 P j i hs (by omega),mul_zero]

theorem Vprobe_equations627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (A:M3Low223.Mat3 (K:=K)) (hn:∀i:Fin 21,13≤ i.val→(T.rotate).alpha A i=0)
    (h0:A 1 0=0) (h1:A 0 1=0):
    ((1)*A 0 0=0) ∧
    ((1)*A 0 0 + (1)*A 2 0=0) ∧
    ((1)*A 1 1=0) ∧
    ((1)*A 1 1 + (1)*A 2 1=0) ∧
    ((1)*A 1 1 + (1*P.p.z10)*A 1 2=0) ∧
    ((1)*A 0 0 + (1*P.p.z7)*A 0 2=0):=by
  classical
  have e0:=Vprobe_native627 P A hn 0
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e0
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e0
  simp [Vprobe627,probeNative627,probe627,Utable627,Vtable627,Wtable627,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_627,p1_627,h0,h1] at e0
  have e1:=Vprobe_native627 P A hn 1
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e1
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e1
  simp [Vprobe627,probeNative627,probe627,Utable627,Vtable627,Wtable627,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_627,p1_627,h0,h1] at e1
  have e2:=Vprobe_native627 P A hn 2
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e2
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e2
  simp [Vprobe627,probeNative627,probe627,Utable627,Vtable627,Wtable627,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_627,p1_627,h0,h1] at e2
  have e3:=Vprobe_native627 P A hn 3
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e3
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e3
  simp [Vprobe627,probeNative627,probe627,Utable627,Vtable627,Wtable627,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_627,p1_627,h0,h1] at e3
  have e4:=Vprobe_native627 P A hn 4
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e4
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e4
  simp [Vprobe627,probeNative627,probe627,Utable627,Vtable627,Wtable627,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_627,p1_627,h0,h1] at e4
  have e5:=Vprobe_native627 P A hn 5
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e5
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e5
  simp [Vprobe627,probeNative627,probe627,Utable627,Vtable627,Wtable627,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_627,p1_627,h0,h1] at e5
  have hz : P.p.z1 - 1 + -P.p.z1 ≠ 0 := by
    have hh : P.p.z1 - 1 + -P.p.z1 = (-1:K) := by ring
    rw [hh]; exact neg_ne_zero.mpr one_ne_zero
  exact ⟨by simpa using e0.resolve_right hz,by linear_combination e1,by linear_combination e2,by linear_combination e3,by linear_combination e4,by linear_combination e5⟩

#print axioms Vprobe_native627
#print axioms Vprobe_equations627
end M3Low627

