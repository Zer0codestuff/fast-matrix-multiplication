import FiniteNormalGeometry
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs

/-! No ruling line of nonzero rank-one normals can carry an everywhere
invertible linear 2×2 response map. This polynomial formulation is
stronger for formalization than first proving projective finiteness. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module Polynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem determinant_pencil_has_root (A B:Matrix (Fin 2) (Fin 2) K)
    (hB:B.det≠0) : ∃ t:K,(A+t • B).det=0 := by
  let c:=A 0 0*B 1 1+B 0 0*A 1 1-A 0 1*B 1 0-B 0 1*A 1 0
  let p:Polynomial K:=C A.det+C c*X+C B.det*X^2
  have hc:p.coeff 2=B.det := by
    simp [p,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]
  have hdeg:p.degree≠0 := by
    intro he
    have hh: (2:WithBot Nat)≤p.degree := Polynomial.le_degree_of_ne_zero (show p.coeff 2≠0 by rw [hc];exact hB)
    rw [he] at hh
    exact (by decide:¬(2:WithBot Nat)≤0) hh
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_root p hdeg
  refine ⟨t,?_⟩
  have he:p.eval t=(A+t • B).det := by
    simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_pow]
    simp [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,c]
    ring
  exact he.symm.trans ht

def normalDetGuard (W:Submodule K (MatThree K))
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ u v:Fin 3→K,u≠0→v≠0→Matrix.vecMulVec u v∈W→(F (Matrix.vecMulVec u v)).det≠0

theorem normalDetGuard_no_common_right
    (W:Submodule K (MatThree K))
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard W F)
    (u w v:Fin 3→K) (hw:w≠0) (hv:v≠0) (hu:u∉K∙w)
    (huv:Matrix.vecMulVec u v∈W) (hwv:Matrix.vecMulVec w v∈W) : False := by
  classical
  have hB:(F (Matrix.vecMulVec w v)).det≠0:=hF w v hw hv hwv
  obtain ⟨t,ht⟩:=determinant_pencil_has_root (F (Matrix.vecMulVec u v)) _ hB
  have ha:u+t • w≠0 := by
    intro he
    apply hu
    have h':u=-(t • w) := by
      calc u=(u+t • w)-t • w := by abel
        _=_ := by rw [he,zero_sub]
    exact Submodule.mem_span_singleton.mpr ⟨-t,by rw [neg_smul,←h']⟩
  have he:Matrix.vecMulVec (u+t • w) v=Matrix.vecMulVec u v+t • Matrix.vecMulVec w v := by
    change commonRightLin v (u+t • w)=_
    rw [map_add,map_smul]
    rfl
  have hmem:=W.add_mem huv (W.smul_mem t hwv)
  exact hF (u+t • w) v ha hv (he.symm ▸ hmem)
    (by rw [he,map_add,map_smul];exact ht)

theorem normalDetGuard_eval_rank_ge_two
    (E:Submodule K (MatThree K))
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K)
    (hF:normalDetGuard (frobNormalBank E) F)
    (v:Fin 3→K) (hv:v≠0) :
    2≤Module.finrank K (E.map (rightApply v)) := by
  classical
  by_contra hn
  let L:=E.map (rightApply v)
  let N:=laneAnnihilator L
  have hN:2≤Module.finrank K N := by
    have he:=laneAnnihilator_finrank L
    rw [Fintype.card_fin] at he
    change Module.finrank K N+Module.finrank K L=3 at he
    change ¬2≤Module.finrank K L at hn
    omega
  have hN0:N≠⊥ := by intro he;rw [he,finrank_bot] at hN;omega
  obtain ⟨w,hwN,hw⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN0
  have hsub:¬N≤K∙w := by
    intro h
    have he:=Submodule.finrank_mono h
    rw [finrank_span_singleton hw] at he
    omega
  have hex:∃ u,u∈N ∧ u∉K∙w := by by_contra! h; exact hsub h
  obtain ⟨u,huN,hu⟩:=hex
  have hnorm (x:Fin 3→K) (hx:x∈N):Matrix.vecMulVec x v∈frobNormalBank E := by
    apply (outer_frobNormal_iff E x v).mpr
    intro C hC
    have hL:C.mulVec v∈L:=⟨C,hC,rfl⟩
    exact (Submodule.mem_dualAnnihilator (dotLin x)).mp hx _ hL
  exact normalDetGuard_no_common_right _ F hF u w v hw hv hu (hnorm u huN) (hnorm w hwN)

#print axioms determinant_pencil_has_root
#print axioms normalDetGuard_no_common_right
#print axioms normalDetGuard_eval_rank_ge_two
end M3Integration
