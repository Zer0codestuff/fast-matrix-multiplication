import ChartOneProjectedGeometry730
import Chart730ZeroGeneral
/-! Literal three-extra projected W bases in generalized chart0 PV
and chart1 z=0 PU. The two-extra bases are transferred from the
actual chart1 projected geometry. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

def extraThree730 : Fin 3→{j:Fin 21 // j∈({9,10,11}:Finset (Fin 21))}:=
  ![⟨9,by decide⟩,⟨10,by decide⟩,⟨11,by decide⟩]

def extraTwo730 : Fin 2→{j:Fin 21 // j∈({9,10}:Finset (Fin 21))}:=
  ![⟨9,by decide⟩,⟨10,by decide⟩]

theorem projected_three_transfer730 (f:Fin 21→Mat3 (K:=K))
    (h:LinearIndependent K (![f 9,f 10,f 11]:Fin 3→Mat3 (K:=K))):
    LinearIndependent K (fun i:{j // j∈({9,10,11}:Finset (Fin 21))}=>f i.val):=by
  classical
  let e:=Equiv.ofBijective extraThree730 (by decide)
  have he:(![f 9,f 10,f 11]:Fin 3→Mat3 (K:=K))=(fun i=>f i.val)∘e:=by
    funext j;fin_cases j <;>rfl
  have hh:=h.comp e.symm e.symm.injective
  convert hh using 1
  funext j
  rw [he,Function.comp_apply,Function.comp_apply,e.apply_symm_apply]

theorem projected_two_transfer730 (f:Fin 21→Mat3 (K:=K))
    (h:LinearIndependent K (![f 9,f 10]:Fin 2→Mat3 (K:=K))):
    LinearIndependent K (fun i:{j // j∈({9,10}:Finset (Fin 21))}=>f i.val):=by
  classical
  let e:=Equiv.ofBijective extraTwo730 (by decide)
  have he:(![f 9,f 10]:Fin 2→Mat3 (K:=K))=(fun i=>f i.val)∘e:=by
    funext j;fin_cases j <;>rfl
  have hh:=h.comp e.symm e.symm.injective
  convert hh using 1
  funext j
  rw [he,Function.comp_apply,Function.comp_apply,e.apply_symm_apply]

theorem chartZero_PV_three_projected730 {T:Tape730 (K:=K)} (C:Chart730ZeroGeneral T):
    LinearIndependent K (fun i:{j // j∈({9,10,11}:Finset (Fin 21))}=>colProj730 vec1 1 (T.V i.val)):=by
  apply projected_three_transfer730 (fun i=>colProj730 vec1 1 (T.V i))
  have h9:colProj730 vec1 1 (T.V 9)=Matrix.vecMulVec vec2 vecJ:=by
    rw [C.V9,colProj_outer730];congr 1;funext j;fin_cases j <;>simp [vec1,vec2]
  have h10:colProj730 vec1 1 (T.V 10)=Matrix.vecMulVec vec2 vec1:=by
    rw [C.V10,colProj_outer730];congr 1;funext j;fin_cases j <;>simp [vec1,vec2]
  have h11:colProj730 vec1 1 (T.V 11)=Matrix.vecMulVec vec2 vec0:=by
    rw [C.V11,colProj_outer730];congr 1;funext j;fin_cases j <;>simp [vec1,vec2]
  simp only [h9,h10,h11]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  rw [Fin.sum_univ_three] at hc
  have h2:=congrFun (congrFun hc 2) 2
  have h1:=congrFun (congrFun hc 2) 1
  have h0:=congrFun (congrFun hc 2) 0
  simp [vec2,vecJ,vec1,vec0,Matrix.vecMulVec_apply] at h2 h1 h0
  fin_cases j <;> first | exact h2 | simpa [h2] using h1 | simpa [h2] using h0

theorem chartOne_PU_three_projected730 {T:Tape730 (K:=K)} (C:Chart730One T) (hz:C.z=0):
    LinearIndependent K (fun i:{j // j∈({9,10,11}:Finset (Fin 21))}=>colProj730 ![1,0,1] 0 (T.U i.val).transpose):=by
  let t:Fin 3→K:=![1,0,1]
  apply projected_three_transfer730 (fun i=>colProj730 t 0 (T.U i).transpose)
  have h9:colProj730 t 0 (T.U 9).transpose=Matrix.vecMulVec (-vec2) vec0:=by
    rw [C.U9,Matrix.transpose_vecMulVec,colProj_outer730];congr 1
    funext j;fin_cases j <;>simp [t,vec2] <;> ring
  have h10:colProj730 t 0 (T.U 10).transpose=Matrix.vecMulVec vec2 vec1:=by
    rw [C.U10,Matrix.transpose_vecMulVec,colProj_outer730];congr 1
    funext j;fin_cases j <;>simp [t,vec2]
  have h11:colProj730 t 0 (T.U 11).transpose=Matrix.vecMulVec vec2 vec2:=by
    rw [C.U11,hz,neg_zero,Matrix.transpose_vecMulVec,colProj_outer730];congr 1
    funext j;fin_cases j <;>simp [t,vec2]
  simp only [h9,h10,h11]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  rw [Fin.sum_univ_three] at hc
  have h2:=congrFun (congrFun hc 2) 2
  have h1:=congrFun (congrFun hc 2) 1
  have h0:=congrFun (congrFun hc 2) 0
  simp [vec2,vec1,vec0,Matrix.vecMulVec_apply] at h2 h1 h0
  fin_cases j <;> assumption

#print axioms projected_three_transfer730
#print axioms projected_two_transfer730
#print axioms chartZero_PV_three_projected730
#print axioms chartOne_PU_three_projected730
end M3Low223
