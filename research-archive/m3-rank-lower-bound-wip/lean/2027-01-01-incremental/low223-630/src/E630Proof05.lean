import E630Proof04
import NativeProbe627
import UnknownNormal627


/- Exact body of UProbeBank630.lean; imports hoisted. -/
/-! Exact sparse cancellation probes for the U-bank of the 630 chart. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def Uprobe630 (P:Params630 K) (j:Fin 5):List (ProbeTerm627 K):=
  match j.val with
  | 0=>[(-1,0,0,1,0),(P.z7,2,0,1,0),(-P.z7,2,2,1,0)]
  | 1=>[(-1,0,2,2,1),(1,0,2,2,2)]
  | 2=>[(1,1,2,0,0),(1,1,2,2,1)]
  | 3=>[(1,1,2,2,2)]
  | 4=>[(1,1,1,2,2),(-P.z6,2,1,2,2),(P.z6,2,2,2,2)]
  | _=>[]

theorem Uprobe_solos630 {T:Tape730 (K:=K)} (P:ExactTable630 T)
    (j:Fin 5) (i:Fin 21) (hi:(6:Nat)≤ i.val) (hi':i.val<13):
    probe627 (Uprobe630 P.p j) (T.V i) (T.W i)=0:=by
  classical
  have hii:i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12:=by omega
  rcases hii with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try rw [P.V _ (by decide)]
  all_goals try rw [P.W _ (by decide)]
  all_goals fin_cases j <;> simp [Uprobe630,probe627,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,vec0,vec1,vec2,vecJ,p0_630,p1_630] <;> ring

#print axioms Uprobe_solos630
end M3Low630


/- Exact body of VProbeBank630.lean; imports hoisted. -/
/-! Exact sparse cancellation probes for the V-bank of the 630 chart. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def Vprobe630 (P:Params630 K) (j:Fin 5):List (ProbeTerm627 K):=
  match j.val with
  | 0=>[(-1,0,0,1,0),(1,0,1,1,0)]
  | 1=>[(1,1,0,0,1)]
  | 2=>[(-1,0,0,0,1),(-1,1,0,0,1),(-1,2,1,0,1),(1,2,2,0,1)]
  | 3=>[(1,0,0,1,0),(1,2,1,1,0),(-1,2,2,1,0)]
  | 4=>[(-1,0,0,0,0),(P.z5,0,0,0,2),(-1,0,0,1,0),(1,0,1,0,0),(-P.z5,0,1,0,2),(1,0,1,1,0)]
  | _=>[]

theorem Vprobe_solos630 {T:Tape730 (K:=K)} (P:ExactTable630 T)
    (j:Fin 5) (i:Fin 21) (hi:(6:Nat)≤ i.val) (hi':i.val<13):
    probe627 (Vprobe630 P.p j) (T.W i) (T.U i)=0:=by
  classical
  have hii:i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12:=by omega
  rcases hii with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try rw [P.W _ (by decide)]
  all_goals try rw [P.U _ (by decide)]
  all_goals fin_cases j <;> simp [Vprobe630,probe627,Wtable630,Utable630,
    Matrix.vecMulVec_apply,vec0,vec1,vec2,vecJ,p0_630,p1_630] <;> ring

#print axioms Vprobe_solos630
end M3Low630


/- Exact body of UProbeEquations630.lean; imports hoisted. -/
/-! Native probe equations after removing precisely the thirteen assigned
labels. The tester is an explicit matrix trace calculation, all fields. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem Uprobe_native630 {T:Tape730 (K:=K)} (P:ExactTable630 T)
    (A:M3Low223.Mat3 (K:=K)) (hn:∀i:Fin 21,13≤ i.val→(T).alpha A i=0)
    (j:Fin 5):
    probeNative627 (Uprobe630 P.p j) A=
      (T).alpha A 0*probe627 (Uprobe630 P.p j) (T.V 0) (T.W 0)+
      (T).alpha A 1*probe627 (Uprobe630 P.p j) (T.V 1) (T.W 1)+
      (T).alpha A 2*probe627 (Uprobe630 P.p j) (T.V 2) (T.W 2)+
      (T).alpha A 3*probe627 (Uprobe630 P.p j) (T.V 3) (T.W 3)+
      (T).alpha A 4*probe627 (Uprobe630 P.p j) (T.V 4) (T.W 4)+
      (T).alpha A 5*probe627 (Uprobe630 P.p j) (T.V 5) (T.W 5):=by
  apply native_probe_six627 P.exact A
  intro i hi
  by_cases hua:(13:Nat)≤ i.val
  · rw [hn i hua,zero_mul]
  · have hs:(6:Nat)≤ i.val:=by
      by_contra! h
      apply hi
      have hh:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    change (T).alpha A i*probe627 (Uprobe630 P.p j) (T.V i) (T.W i)=0
    rw [Uprobe_solos630 P j i hs (by omega),mul_zero]

theorem Uprobe_equations630 {T:Tape730 (K:=K)} (P:ExactTable630 T)
    (A:M3Low223.Mat3 (K:=K)) (hn:∀i:Fin 21,13≤ i.val→(T).alpha A i=0)
    (h0:A 0 1=0) (h1:A 1 0=0):
    A 0 0=0 ∧ A 0 2=0 ∧ A 1 1=0 ∧ A 1 2=0 ∧ P.p.z6*A 2 2=0:=by
  classical
  have e0:=Uprobe_native630 P A hn 0
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e0
  rw [P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide),P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide)] at e0
  simp [Uprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e0
  have e1:=Uprobe_native630 P A hn 1
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e1
  rw [P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide),P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide)] at e1
  simp [Uprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e1
  have e2:=Uprobe_native630 P A hn 2
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e2
  rw [P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide),P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide)] at e2
  simp [Uprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e2
  have e3:=Uprobe_native630 P A hn 3
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e3
  rw [P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide),P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide)] at e3
  simp [Uprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e3
  have e4:=Uprobe_native630 P A hn 4
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e4
  rw [P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide),P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide)] at e4
  simp [Uprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e4
  refine ⟨?_,?_,?_,?_,?_⟩
  · first | linear_combination e0 | linear_combination -e0 | simpa using e0 | simpa using e0.symm
  · first | linear_combination e1 | linear_combination -e1 | simpa using e1 | simpa using e1.symm
  · first | linear_combination e2 | linear_combination -e2 | simpa using e2 | simpa using e2.symm
  · first | linear_combination e3 | linear_combination -e3 | simpa using e3 | simpa using e3.symm
  · first | linear_combination e4 | linear_combination -e4 | simpa using e4 | simpa using e4.symm

#print axioms Uprobe_native630
#print axioms Uprobe_equations630
end M3Low630


/- Exact body of VProbeEquations630.lean; imports hoisted. -/
/-! Native probe equations after removing precisely the thirteen assigned
labels. The tester is an explicit matrix trace calculation, all fields. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem Vprobe_native630 {T:Tape730 (K:=K)} (P:ExactTable630 T)
    (A:M3Low223.Mat3 (K:=K)) (hn:∀i:Fin 21,13≤ i.val→(T.rotate).alpha A i=0)
    (j:Fin 5):
    probeNative627 (Vprobe630 P.p j) A=
      (T.rotate).alpha A 0*probe627 (Vprobe630 P.p j) (T.W 0) (T.U 0)+
      (T.rotate).alpha A 1*probe627 (Vprobe630 P.p j) (T.W 1) (T.U 1)+
      (T.rotate).alpha A 2*probe627 (Vprobe630 P.p j) (T.W 2) (T.U 2)+
      (T.rotate).alpha A 3*probe627 (Vprobe630 P.p j) (T.W 3) (T.U 3)+
      (T.rotate).alpha A 4*probe627 (Vprobe630 P.p j) (T.W 4) (T.U 4)+
      (T.rotate).alpha A 5*probe627 (Vprobe630 P.p j) (T.W 5) (T.U 5):=by
  apply native_probe_six627 P.exact.rotate A
  intro i hi
  by_cases hua:(13:Nat)≤ i.val
  · rw [hn i hua,zero_mul]
  · have hs:(6:Nat)≤ i.val:=by
      by_contra! h
      apply hi
      have hh:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    change (T.rotate).alpha A i*probe627 (Vprobe630 P.p j) (T.W i) (T.U i)=0
    rw [Vprobe_solos630 P j i hs (by omega),mul_zero]

theorem Vprobe_equations630 {T:Tape730 (K:=K)} (P:ExactTable630 T)
    (A:M3Low223.Mat3 (K:=K)) (hn:∀i:Fin 21,13≤ i.val→(T.rotate).alpha A i=0)
    (h0:A 0 1=0) (h1:A 1 0=0):
    A 0 0=0 ∧ A 1 1=0 ∧ A 2 1=0 ∧ A 2 0=0 ∧ P.p.z5*A 0 2=0:=by
  classical
  have e0:=Vprobe_native630 P A hn 0
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e0
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e0
  simp [Vprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e0
  have e1:=Vprobe_native630 P A hn 1
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e1
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e1
  simp [Vprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e1
  have e2:=Vprobe_native630 P A hn 2
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e2
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e2
  simp [Vprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e2
  have e3:=Vprobe_native630 P A hn 3
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e3
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e3
  simp [Vprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e3
  have e4:=Vprobe_native630 P A hn 4
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at e4
  rw [P.V 0 (by decide),P.V 1 (by decide),P.V 2 (by decide),P.V 3 (by decide),P.V 4 (by decide),P.V 5 (by decide),P.W 0 (by decide),P.W 1 (by decide),P.W 2 (by decide),P.W 3 (by decide),P.W 4 (by decide),P.W 5 (by decide),P.U 0 (by decide),P.U 1 (by decide),P.U 2 (by decide),P.U 3 (by decide),P.U 4 (by decide),P.U 5 (by decide)] at e4
  simp [Vprobe630,probeNative627,probe627,Utable630,Vtable630,Wtable630,
    Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,vecJ,p0_630,p1_630,h0,h1] at e4
  refine ⟨?_,?_,?_,?_,?_⟩
  · first | linear_combination e0 | linear_combination -e0 | simpa using e0 | simpa using e0.symm
  · first | linear_combination e1 | linear_combination -e1 | simpa using e1 | simpa using e1.symm
  · first | linear_combination e2 | linear_combination -e2 | simpa using e2 | simpa using e2.symm
  · first | linear_combination e3 | linear_combination -e3 | simpa using e3 | simpa using e3.symm
  · first | linear_combination e4 | linear_combination -e4 | simpa using e4 | simpa using e4.symm

#print axioms Vprobe_native630
#print axioms Vprobe_equations630
end M3Low630


/- Exact body of FullUnknown630.lean; imports hoisted. -/
/-! Full seven-dimensional unknown U and V banks from five exact native
probes in each mode. The support dimension contradiction uses the actual
unrestricted native f3 theorem. SOURCE DRAFT. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def Uextra630:Finset (Fin 21):={2,3,8,9,12}
def Vextra630:Finset (Fin 21):={4,5,6,7,12}

theorem testSpace_of_support630 {T:Tape730 (K:=K)} {A:M3Low223.Mat3 (K:=K)}
    {G:Finset (Fin 21)} (h:activeSlice T A⊆G):A∈testSpace T G:=by
  intro i hi
  by_contra hn
  exact hi (h (by simpa [activeSlice] using hn))

theorem test_remove_extra630 {T:Tape730 (K:=K)}
    (A:M3Low223.Mat3 (K:=K)) (E:Finset (Fin 21))
    (hA:A∈testSpace T assigned627) (he:∀i∈E,T.gamma A i=0):
    A∈testSpace T (assigned627\E):=by
  intro i hi
  by_cases ha:i∈assigned627
  · have hm:i∈E:=by by_contra hn;exact hi (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
    exact he i hm
  · exact hA i ha

theorem unknown_rank_upper630 {T:Tape730 (K:=K)}
    (X Y:M3Low223.Mat3 (K:=K)) (p q r s:Fin 3)
    (hx:X p q=1) (hxy:X r s=0) (hyx:Y p q=0) (hy:Y r s=1)
    (hX:X∈testSpace T assigned627) (hY:Y∈testSpace T assigned627):
    Module.finrank K (labelSpan (K:=K) T.W unknown627)≤7:=by
  have hspan:Submodule.span K (Set.range (![X,Y]:Fin 2→M3Low223.Mat3 (K:=K)))≤testSpace T assigned627:=by
    apply Submodule.span_le.mpr
    rintro a ⟨i,rfl⟩
    fin_cases i
    · exact hX
    · exact hY
  have hh:=Submodule.finrank_mono hspan
  rw [finrank_span_eq_card (twoPivotIndependent627 X Y p q r s hx hxy hyx hy),Fintype.card_fin] at hh
  have hd:=unknown_supported_dim627 T
  have hsum:2+Module.finrank K (labelSpan (K:=K) T.W unknown627)≤9:=calc
    _ ≤ Module.finrank K (testSpace T assigned627)+Module.finrank K (labelSpan (K:=K) T.W unknown627) :=
      Nat.add_le_add_right hh _
    _ =9:=hd
  omega

theorem Utest_kills_extra630 {T:Tape730 (K:=K)} (C:ExactTable630 T)
    (A:M3Low223.Mat3 (K:=K)) (hA:A∈testSpace T.rotate assigned627)
    (h0:A 0 1=0) (h1:A 1 0=0):∀i∈Uextra630,T.alpha A i=0:=by
  have hn:∀ (i:Fin 21), 13 ≤ i.val → T.alpha A i=0:=by
    intro i hi
    exact hA i (by simp [assigned627];omega)
  obtain ⟨h00,h02,h11,h12,h22⟩:=Uprobe_equations630 C A hn h0 h1
  have h22':A 2 2=0:=(mul_eq_zero.mp h22).resolve_left (chart_z6_ne630 C)
  intro i hi
  have hii:i=2∨i=3∨i=8∨i=9∨i=12:=by simpa [Uextra630] using hi
  rcases hii with rfl|rfl|rfl|rfl|rfl
  all_goals simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate]
  all_goals rw [C.U _ (by decide)]
  all_goals simp [Utable630,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,h0,h1,h00,h02,h11,h12,h22']

theorem Vtest_kills_extra630 {T:Tape730 (K:=K)} (C:ExactTable630 T)
    (A:M3Low223.Mat3 (K:=K)) (hA:A∈testSpace T.rotate.rotate assigned627)
    (h0:A 0 1=0) (h1:A 1 0=0):∀i∈Vextra630,T.rotate.alpha A i=0:=by
  have hn:∀ (i:Fin 21), 13 ≤ i.val → T.rotate.alpha A i=0:=by
    intro i hi
    exact hA i (by simp [assigned627];omega)
  obtain ⟨h00,h11,h21,h20,h02⟩:=Vprobe_equations630 C A hn h0 h1
  have h02':A 0 2=0:=(mul_eq_zero.mp h02).resolve_left (chart_z5_ne630 C)
  intro i hi
  have hii:i=4∨i=5∨i=6∨i=7∨i=12:=by simpa [Vextra630] using hi
  rcases hii with rfl|rfl|rfl|rfl|rfl
  all_goals simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate]
  all_goals rw [C.V _ (by decide)]
  all_goals simp [Vtable630,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    vec0,vec1,vec2,h0,h1,h00,h11,h21,h20,h02']

theorem unknown_U_rank630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Module.finrank K (labelSpan (K:=K) T.U unknown627)=7:=by
  classical
  let X:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec0 p0_630
  let Y:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec1 p1_630
  have hx:X 0 1=1:=by simp [X,p0_630,Matrix.vecMulVec_apply,vec0]
  have hxy:X 1 0=0:=by simp [X,p0_630,Matrix.vecMulVec_apply,vec0]
  have hyx:Y 0 1=0:=by simp [Y,p1_630,Matrix.vecMulVec_apply,vec1]
  have hy:Y 1 0=1:=by simp [Y,p1_630,Matrix.vecMulVec_apply,vec1]
  have hXS:activeSlice T.rotate X=A0set630:=C.stations.A0
  have hYS:activeSlice T.rotate Y=A1set630:=C.stations.A1
  obtain ⟨hX,hY⟩:=two_old_tests627 (T:=T.rotate) X Y (by rw [hXS];decide) (by rw [hYS];decide)
  have hu:=unknown_rank_upper630 (T:=T.rotate) X Y 0 1 1 0 hx hxy hyx hy hX hY
  change Module.finrank K (labelSpan (K:=K) T.U unknown627)≤7 at hu
  by_contra hn
  have hd:=unknown_supported_dim627 T.rotate
  change Module.finrank K (testSpace T.rotate assigned627)+
    Module.finrank K (labelSpan (K:=K) T.U unknown627)=9 at hd
  have h3:2<Module.finrank K (testSpace T.rotate assigned627):=by omega
  obtain ⟨A,hA,hAn,h0,h1⟩:=twoPivotNormalized627 (testSpace T.rotate assigned627)
    X Y 0 1 1 0 hx hxy hyx hy hX hY h3
  have hG:(assigned627\Uextra630).card≤8:=by decide
  have hX':X∈testSpace T.rotate (assigned627\Uextra630):=
    testSpace_of_support630 (by rw [hXS];decide)
  have hY':Y∈testSpace T.rotate (assigned627\Uextra630):=
    testSpace_of_support630 (by rw [hYS];decide)
  have hA':A∈testSpace T.rotate (assigned627\Uextra630):=
    test_remove_extra630 A Uextra630 hA (by
      intro i hi;exact Utest_kills_extra630 C A hA h0 h1 i hi)
  exact threeTestsContrad627 C.exact.rotate X Y A 0 1 1 0 hx hxy hyx hy hAn h0 h1
    (assigned627\Uextra630) hG hX' hY' hA'

theorem unknown_V_rank630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Module.finrank K (labelSpan (K:=K) T.V unknown627)=7:=by
  classical
  let X:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec0 vec1
  let Y:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec1 vec0
  have hx:X 0 1=1:=by simp [X,Matrix.vecMulVec_apply,vec0,vec1]
  have hxy:X 1 0=0:=by simp [X,Matrix.vecMulVec_apply,vec0,vec1]
  have hyx:Y 0 1=0:=by simp [Y,Matrix.vecMulVec_apply,vec0,vec1]
  have hy:Y 1 0=1:=by simp [Y,Matrix.vecMulVec_apply,vec0,vec1]
  have hXS:activeSlice T.rotate.rotate X=B0set630:=C.stations.B0
  have hYS:activeSlice T.rotate.rotate Y=B1set630:=C.stations.B1
  obtain ⟨hX,hY⟩:=two_old_tests627 (T:=T.rotate.rotate) X Y (by rw [hXS];decide) (by rw [hYS];decide)
  have hu:=unknown_rank_upper630 (T:=T.rotate.rotate) X Y 0 1 1 0 hx hxy hyx hy hX hY
  change Module.finrank K (labelSpan (K:=K) T.V unknown627)≤7 at hu
  by_contra hn
  have hd:=unknown_supported_dim627 T.rotate.rotate
  change Module.finrank K (testSpace T.rotate.rotate assigned627)+
    Module.finrank K (labelSpan (K:=K) T.V unknown627)=9 at hd
  have h3:2<Module.finrank K (testSpace T.rotate.rotate assigned627):=by omega
  obtain ⟨A,hA,hAn,h0,h1⟩:=twoPivotNormalized627 (testSpace T.rotate.rotate assigned627)
    X Y 0 1 1 0 hx hxy hyx hy hX hY h3
  have hG:(assigned627\Vextra630).card≤8:=by decide
  have hX':X∈testSpace T.rotate.rotate (assigned627\Vextra630):=
    testSpace_of_support630 (by rw [hXS];decide)
  have hY':Y∈testSpace T.rotate.rotate (assigned627\Vextra630):=
    testSpace_of_support630 (by rw [hYS];decide)
  have hA':A∈testSpace T.rotate.rotate (assigned627\Vextra630):=
    test_remove_extra630 A Vextra630 hA (by
      intro i hi;exact Vtest_kills_extra630 C A hA h0 h1 i hi)
  exact threeTestsContrad627 C.exact.rotate.rotate X Y A 0 1 1 0 hx hxy hyx hy hAn h0 h1
    (assigned627\Vextra630) hG hX' hY' hA'

#print axioms unknown_U_rank630
#print axioms unknown_V_rank630
end M3Low630
