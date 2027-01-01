import HinvBinaryQuadricSplit
import HinvHyperplaneTerminal
import Mathlib.Algebra.MvPolynomial.Funext

/-! A split determinant response relation gives a linear relation
on the complete sextic normal, using the integral binary
polynomial ring, not an assertion about a finite sample. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

def linearScalarPolynomial {n:Nat} (L:(Fin n→F)→ₗ[F]F)
    (k:Fin n→MvPolynomial (Fin 2) F):MvPolynomial (Fin 2) F:=
  ∑i:Fin n,C (L (Pi.single i 1))*k i

theorem linearScalarPolynomial_eval {n:Nat} (L:(Fin n→F)→ₗ[F]F)
    (k:Fin n→MvPolynomial (Fin 2) F) (x:Fin 2→F):
    eval x (linearScalarPolynomial L k)=L (fun j=>eval x (k j)) := by
  have he:(∑i:Fin n,eval x (k i) • Pi.single i (1:F))=(fun j=>eval x (k j)):=by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_rhs=>rw [←he,map_sum]
  simp [linearScalarPolynomial,map_sum,map_mul,map_smul,smul_eq_mul,mul_comm]

theorem hinv_split_response_impossible
    (M:(Fin 4→F)→ₗ[F]MatThree F) (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hbase:BinaryBasepointFree k) (hK:SexticKernelData M k)
    (hQ:∃y:Fin 4→F,(R y).det≠0)
    (hzero:∀x:Fin 2→F,(R (fun j=>eval x (k j))).det=0)
    (hA:∀y:Fin 4→F,y≠0→(R y).det=0→(M y).det=0→(M y).adjugate≠0)
    (L L':(Fin 4→F)→ₗ[F]F) (hFactor:∀y,(R y).det=L y*L' y):False := by
  obtain ⟨y,hy⟩:=hQ
  have hL:L≠0:=by intro hz;apply hy;rw [hFactor,hz,LinearMap.zero_apply,zero_mul]
  have hL':L'≠0:=by intro hz;apply hy;rw [hFactor,hz,LinearMap.zero_apply,mul_zero]
  let p:=linearScalarPolynomial L k
  let q:=linearScalarPolynomial L' k
  have hprod:p*q=0:=by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero,linearScalarPolynomial_eval,linearScalarPolynomial_eval,←hFactor,hzero]
  rcases mul_eq_zero.mp hprod with hp|hq
  · apply hinv_linear_relation_impossible M k hk hbase hK L hL
    · intro x
      rw [←linearScalarPolynomial_eval]
      change eval x p=0
      rw [hp,map_zero]
    · intro y hy hl hd
      exact hA y hy (by rw [hFactor,hl,zero_mul]) hd
  · apply hinv_linear_relation_impossible M k hk hbase hK L' hL'
    · intro x
      rw [←linearScalarPolynomial_eval]
      change eval x q=0
      rw [hq,map_zero]
    · intro y hy hl hd
      exact hA y hy (by rw [hFactor,hl,mul_zero]) hd

theorem hinv_response_image_le_two_impossible
    (M:(Fin 4→F)→ₗ[F]MatThree F) (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hbase:BinaryBasepointFree k) (hK:SexticKernelData M k)
    (hQ:∃y:Fin 4→F,(R y).det≠0)
    (hzero:∀x:Fin 2→F,(R (fun j=>eval x (k j))).det=0)
    (hA:∀y:Fin 4→F,y≠0→(R y).det=0→(M y).det=0→(M y).adjugate≠0)
    (hRank:Module.finrank F R.range≤2):False := by
  obtain ⟨A,B,l,m,hR⟩:=linear_map_range_le_two_decompose R hRank
  obtain ⟨u,v,h⟩:=binary_response_det_factor A B
  exact hinv_split_response_impossible M R k hk hbase hK hQ hzero hA
    (u 0 • l+u 1 • m) (v 0 • l+v 1 • m) (fun y=>by
      rw [hR,h]
      rfl)

set_option pp.fullNames true
#print axioms linearScalarPolynomial_eval
#print axioms hinv_split_response_impossible
#print axioms hinv_response_image_le_two_impossible
end M3Integration
