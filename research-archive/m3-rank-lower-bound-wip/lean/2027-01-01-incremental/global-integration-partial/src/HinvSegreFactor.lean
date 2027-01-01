import HinvPrimitiveKernelFamily
import HinvSmoothKernelDegree

/-! A basepoint-free sextic curve in a smooth split quadric
factors into two basepoint-free binary polynomial ruling maps.
The degree split is exact in every characteristic. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

def segreCoords {R:Type*} [Mul R] (a b:Fin 2→R):Fin 4→R:=
  ![a 0*b 0,a 0*b 1,a 1*b 0,a 1*b 1]

def segreMat {R:Type*} (k:Fin 4→R):Matrix (Fin 2) (Fin 2) R:=
  !![k 0,k 1;k 2,k 3]

theorem segre_factor_binary
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hbase:BinaryBasepointFree k) (hQ:k 0*k 3=k 1*k 2):
    ∃ (a b:Fin 2→MvPolynomial (Fin 2) F) (m n:Nat),
      m+n=6∧BinaryBasepointFree a∧BinaryBasepointFree b∧
      (∀i,(a i).IsHomogeneous m)∧(∀i,(b i).IsHomogeneous n)∧k=segreCoords a b := by
  let M:=segreMat k
  have hM:M≠0:=by
    intro hz
    obtain ⟨i,hi⟩:=hbase ![1,0] (by intro h0;have h1:=congrFun h0 0;simp at h1)
    have hzero:k i=0:=by
      fin_cases i
      · exact congrFun (congrFun hz 0) 0
      · exact congrFun (congrFun hz 0) 1
      · exact congrFun (congrFun hz 1) 0
      · exact congrFun (congrFun hz 1) 1
    exact hi (by rw [hzero,map_zero])
  have hm:∀i i' j j',M i j*M i' j'=M i' j*M i j':=by
    intro i i' j j'
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      simp [M,segreMat,mul_comm (k 2) (k 1),mul_comm (k 3) (k 0),hQ] <;> ring
  have hMh:∀i j,(M i j).IsWeightedHomogeneous (1:Fin 2→Nat) 6:=by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact hk 0 | exact hk 1 | exact hk 2 | exact hk 3
  obtain ⟨a,b,m,n,ha,hb,hprim,hmn,hA,hB,he⟩:=weighted_primitive_rankOne_columns (1:Fin 2→Nat) M hM 6 hm hMh
  have hEq:k=segreCoords a b:=by
    funext i
    fin_cases i
    · exact he 0 0
    · exact he 0 1
    · exact he 1 0
    · exact he 1 1
  have hBa:BinaryBasepointFree a:=by
    intro x hx
    by_contra hn
    push Not at hn
    obtain ⟨i,hi⟩:=hbase x hx
    rw [hEq] at hi
    fin_cases i <;> simp [segreCoords,map_mul,hn] at hi
  have hBb:BinaryBasepointFree b:=by
    intro x hx
    by_contra hn
    push Not at hn
    obtain ⟨i,hi⟩:=hbase x hx
    rw [hEq] at hi
    fin_cases i <;> simp [segreCoords,map_mul,hn] at hi
  exact ⟨a,b,m,n,hmn,hBa,hBb,hA,hB,hEq⟩

theorem segreCoords_nonzero (a b:Fin 2→F) (ha:a≠0) (hb:b≠0):
    segreCoords a b≠0 := by
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ha
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hb
  intro hz
  have hh: a i*b j=0:=by
    fin_cases i <;> fin_cases j
    · exact congrFun hz 0
    · exact congrFun hz 1
    · exact congrFun hz 2
    · exact congrFun hz 3
  exact mul_ne_zero hi hj hh

theorem segreCoords_left_line_reflect (a a' b:Fin 2→F) (hb:b≠0)
    (h:segreCoords a' b∈F∙segreCoords a b):a'∈F∙a := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hb
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  funext i
  change c*a i=a' i
  apply mul_right_cancel₀ hj
  fin_cases i <;> fin_cases j
  · have hh:=congrFun hc 0;simpa [segreCoords,Pi.smul_apply,smul_eq_mul,mul_assoc] using hh
  · have hh:=congrFun hc 1;simpa [segreCoords,Pi.smul_apply,smul_eq_mul,mul_assoc] using hh
  · have hh:=congrFun hc 2;simpa [segreCoords,Pi.smul_apply,smul_eq_mul,mul_assoc] using hh
  · have hh:=congrFun hc 3;simpa [segreCoords,Pi.smul_apply,smul_eq_mul,mul_assoc] using hh

theorem segreCoords_right_line_reflect (a b b':Fin 2→F) (ha:a≠0)
    (h:segreCoords a b'∈F∙segreCoords a b):b'∈F∙b := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ha
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  funext j
  change c*b j=b' j
  apply mul_left_cancel₀ hi
  fin_cases i <;> fin_cases j
  · have hh:=congrFun hc 0;simpa [segreCoords,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm] using hh
  · have hh:=congrFun hc 1;simpa [segreCoords,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm] using hh
  · have hh:=congrFun hc 2;simpa [segreCoords,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm] using hh
  · have hh:=congrFun hc 3;simpa [segreCoords,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm] using hh

set_option pp.fullNames true
#print axioms segre_factor_binary
#print axioms segreCoords_nonzero
#print axioms segreCoords_left_line_reflect
#print axioms segreCoords_right_line_reflect
end M3Integration
