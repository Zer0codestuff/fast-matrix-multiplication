import UProbeEquations627
import VProbeEquations627
import UnknownNormal627
/-! Six explicit probes suffice: no symbolic maximal-minor
classification, division by parameters, or characteristic restriction. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem unknown_Utest_shape627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (A:M3Low223.Mat3 (K:=K)) (hA:A∈testSpace T.rotate assigned627)
    (h0:A 0 0=0) (h1:A 1 0=0):
    ∃p:Vec3 K,A=Matrix.vecMulVec vec2 p ∧ P.p.z8*p 1=0 ∧ P.p.z5*p 2=0:=by
  have hn:∀i:Fin 21,13≤ i.val→T.alpha A i=0:=by
    intro i hi
    exact hA i (by simp [assigned627];omega)
  obtain ⟨e0,e1,e2,e3,e4,e5⟩:=Uprobe_equations627 P A hn h0 h1
  simp only [one_mul] at e0 e1 e2 e3 e4 e5
  let p:=A 2
  refine ⟨p,?_,e4,e5⟩
  ext i j;fin_cases i <;> fin_cases j <;> simp [p,Matrix.vecMulVec_apply,vec2,h0,h1,e0,e1,e2,e3]

theorem unknown_Vtest_shape627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (B:M3Low223.Mat3 (K:=K)) (hB:B∈testSpace T.rotate.rotate assigned627)
    (h0:B 1 0=0) (h1:B 0 1=0):
    ∃t:Vec3 K,B=Matrix.vecMulVec t vec2 ∧ P.p.z7*t 0=0 ∧ P.p.z10*t 1=0:=by
  have hn:∀i:Fin 21,13≤ i.val→T.rotate.alpha B i=0:=by
    intro i hi
    exact hB i (by simp [assigned627];omega)
  obtain ⟨e0,e1,e2,e3,e4,e5⟩:=Vprobe_equations627 P B hn h0 h1
  simp only [one_mul] at e0 e1 e2 e3 e4 e5
  have e10:B 2 0=0:=by simpa [e0] using e1
  have e30:B 2 1=0:=by simpa [e2] using e3
  have e40:P.p.z10*B 1 2=0:=by simpa [e2] using e4
  have e50:P.p.z7*B 0 2=0:=by simpa [e0] using e5
  let t:=B.col 2
  refine ⟨t,?_,e50,e40⟩
  ext i j;fin_cases i <;> fin_cases j <;> simp [t,Matrix.vecMulVec_apply,vec2,h0,h1,e0,e2,e10,e30]

#print axioms unknown_Utest_shape627
#print axioms unknown_Vtest_shape627
end M3Low627
