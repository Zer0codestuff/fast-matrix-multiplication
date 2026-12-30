import NormalTraceAdjustment
import RestrictedGenericMask
/-! A stationary native test on a codimension-one residual tape must
share the row of a rank-one normal. Full physical pointbank support
and generic evaluation are used explicitly. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype I]

def fullColumnsOf (L : Submodule K (Matrix P Q K)) : Submodule K (P→K) where
  carrier := {a | ∀ r : Q→K,Matrix.vecMulVec a r∈L}
  zero_mem' := by intro r; simp
  add_mem' := by
    intro a b ha hb r
    have he:Matrix.vecMulVec (a+b) r=Matrix.vecMulVec a r+Matrix.vecMulVec b r := by
      ext p q; simp [Matrix.vecMulVec_apply,add_mul]
    rw [he]
    exact L.add_mem (ha r) (hb r)
  smul_mem' c a ha := by
    intro r
    have he:Matrix.vecMulVec (c • a) r=c • Matrix.vecMulVec a r := by
      ext p q; simp [Matrix.vecMulVec_apply,smul_eq_mul,mul_assoc]
    rw [he]
    exact L.smul_mem c (ha r)

theorem fullColumnsOf_le_eval_line (L : Submodule K (Matrix P Q K)) (eta : Q→K) (heta:eta≠0)
    (a : P→K) (hL : ∀ M∈L,M.mulVec eta∈K∙a) : fullColumnsOf L≤K∙a := by
  classical
  obtain ⟨q,hq⟩:=exists_nonzero_coord heta
  let r : Q→K:=Pi.single q (eta q)⁻¹
  have hr : dotProduct r eta=1 := by rw [single_dotProduct,inv_mul_cancel₀ hq]
  intro c hc
  have he:=hL (Matrix.vecMulVec c r) (hc r)
  rw [Matrix.vecMulVec_mulVec,hr,op_smul_eq_smul,one_smul] at he
  exact he

theorem normal_stationary_row_from_support
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N : Matrix (Fin 3) (Fin 3) K) (hN:N≠0)
    (h : T.RestrictedExact (normalTests (K∙N))) (hcard:Fintype.card I≤18)
    (eta a b : Fin 3→K) (heta:eta≠0) (ha:a≠0) (hb:b≠0)
    (G : Finset I) (hG:supported T G (K∙Matrix.vecMulVec a b))
    (heval:∀ i∈G,(T.U i).mulVec eta=a)
    (hgen:∀ i∈G,(T.U i).mulVec eta∈fullColumnsOf (activeU T G) →
      ∀ x,(T.U i).mulVec x∈fullColumnsOf (activeU T G)) :
    ∃ n : Fin 3→K,N=Matrix.vecMulVec n b := by
  classical
  apply normal_row_factor_from_kernel N b hb
  intro x hx
  by_contra hn
  let L:=activeU T G
  have haL : a∈fullColumnsOf L := by
    intro r
    obtain ⟨B,hB,he⟩:=normalTests_row_surjective N b hb x hx hn r
    have hC:=h.2 (Matrix.vecMulVec a b) B hB
    rw [Matrix.vecMulVec_mul,he] at hC
    rw [← hC]
    apply Submodule.sum_mem
    intro i hi
    by_cases hI:i∈G
    · exact L.smul_mem _ (activeU_mem T G i hI)
    · have hγ := hG (Matrix.vecMulVec a b) (Submodule.subset_span (by simp)) i hI
      simp [hγ]
  have hL : ∀ M∈L,M.mulVec eta∈K∙a := by
    have hsub : L≤(K∙a).comap (rightApply (S:=Fin 3) eta) := by
      apply Submodule.span_le.mpr
      rintro M ⟨i,rfl⟩
      change (T.U i).mulVec eta∈K∙a
      rw [heval i i.property]
      exact Submodule.subset_span (by simp)
    exact fun M hM=>hsub hM
  have hf:=fullColumnsOf_le_eval_line L eta heta a hL
  obtain ⟨p,hp⟩:=exists_nonzero_coord ha
  have hzero (i:I) (hi:i∈G) : T.U i*N=0 := by
    have hgen' : ∀ q : Fin 3,(fun p=>T.U i p q)∈K∙a := by
      intro q
      have hm : (T.U i).mulVec eta∈fullColumnsOf L := by rw [heval i hi]; exact haL
      have he := hf (hgen i hi hm (Pi.single q (1:K)))
      rw [Matrix.mulVec_single_one] at he
      exact he
    let r : Fin 3→K:=fun q=>T.U i p q/a p
    have hU : T.U i=Matrix.vecMulVec a r := by
      ext p' q
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hgen' q)
      have eqp := congrFun hc p
      have hrc:r q=c := by
        change T.U i p q/a p=c
        apply (div_eq_iff hp).mpr
        simpa [Pi.smul_apply,smul_eq_mul] using eqp.symm
      rw [Matrix.vecMulVec_apply,hrc]
      have hh:=congrFun hc p'
      change c*a p'=T.U i p' q at hh
      simpa [mul_comm] using hh.symm
    by_cases hr:r=0
    · simp [hU,hr]
    · have he:=normal_singleton_rankone_row_guard N hN h hcard i a r hr hU
      rw [hU,Matrix.vecMulVec_mul,he]
      simp
  let F : Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K := {
    toFun M:=M*N
    map_add' A B:=Matrix.add_mul A B N
    map_smul' c A:=Matrix.smul_mul c A N }
  have hker : L≤F.ker := by
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (hzero i i.property)
  have hN0 : N=0 := by
    ext q s
    have he:=LinearMap.mem_ker.mp (hker (haL (Pi.single q (1:K))))
    change Matrix.vecMulVec a (Pi.single q (1:K))*N=0 at he
    rw [Matrix.vecMulVec_mul,Matrix.single_one_vecMul] at he
    have hh:=congrFun (congrFun he p) s
    change a p*N q s=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left hp
  exact hN hN0

#print axioms fullColumnsOf_le_eval_line
#print axioms normal_stationary_row_from_support
end M3Foundation
