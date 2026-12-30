import NormalTripleRowCoordinates
import RankOnePairGeometry
/-! Independent physical normal rows classify rank-one combinations by
proportional column clusters; no projective intersection bound needed. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K]

theorem normal_rankone_expansion_columns
    (a b:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (t r:Fin 3→Fin 3→K) (ht:∀ j,t j≠0) (hr:LinearIndependent K r)
    (c:Fin 3→K) (he:∑ j,c j • Matrix.vecMulVec (t j) (r j)=Matrix.vecMulVec a b) :
    ∀ j,c j≠0→K∙t j=K∙a := by
  obtain ⟨v,hv⟩:=dual_three_rows r hr
  intro j hj
  have hz:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec (v j)) he
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,hv] at hz
  have hleft:(∑ k:Fin 3,c k • ((if k=j then (1:K) else 0) • t k))=c j • t j:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj; simp [hkj]
    · simp
  change (∑ k:Fin 3,c k • ((if k=j then (1:K) else 0) • t k))=dotProduct b (v j) • a at hz
  rw [hleft] at hz
  have hcoef:dotProduct b (v j)≠0:=by
    intro h0
    rw [h0,zero_smul] at hz
    exact smul_ne_zero hj (ht j) hz
  have hL:K∙(c j • t j)=K∙t j:=Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hj) _
  have hR:K∙(dotProduct b (v j) • a)=K∙a:=Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hcoef) _
  rw [← hL,← hR,hz]

theorem normal_rankone_expansion_row_cluster
    (a b:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (t r:Fin 3→Fin 3→K) (ht:∀ j,t j≠0) (hr:LinearIndependent K r)
    (c:Fin 3→K) (he:∑ j,c j • Matrix.vecMulVec (t j) (r j)=Matrix.vecMulVec a b)
    (R:Submodule K (Fin 3→K))
    (hR:∀ j,(K∙t j=K∙a)→ r j∈R) : b∈R := by
  obtain ⟨p,hp⟩:=exists_nonzero_coord ha
  have hrow:∑ j:Fin 3,(c j*t j p) • r j=a p • b:=by
    funext q
    have hh:=congrFun (congrFun he p) q
    change (∑ j:Fin 3,c j*(t j p*r j q))=a p*b q at hh
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc] using hh
  have hsum:(∑ j:Fin 3,(c j*t j p) • r j)∈R:=by
    apply R.sum_mem
    intro j hj
    by_cases hz:c j=0
    · simp [hz]
    · exact R.smul_mem _ (hR j (normal_rankone_expansion_columns a b ha hb t r ht hr c he j hz))
  rw [hrow] at hsum
  have hh:=R.smul_mem (a p)⁻¹ hsum
  rw [smul_smul,inv_mul_cancel₀ hp,one_smul] at hh
  exact hh

#print axioms normal_rankone_expansion_columns
#print axioms normal_rankone_expansion_row_cluster
end M3Foundation
