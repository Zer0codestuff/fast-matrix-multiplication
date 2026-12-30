import NormalTripleSaturation
import NormalTripleProjectionGuard
/-! Projected-response kernel estimate in the row-aggregate-two normal
case. The three vector parameters have only one free vector once the
first physical response is fixed, because two rows are independent. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

set_option backward.isDefEq.respectTransparency false in
theorem triple_first_response_rank
    (A:V→ₗ[K]Matrix (Fin 3) (Fin 3) K)
    (P:V→ₗ[K](Fin 3→Fin 3→K)) (hP:Function.Injective P)
    (b:Fin 3→Fin 3→K) (h12:LinearIndependent K (![b 0,b 1]:Fin 2→Fin 3→K))
    (hA:∀ x,A x=∑ j,Matrix.vecMulVec (P x j) (b j)) :
    Module.finrank K V≤Module.finrank K A.range+3 := by
  obtain ⟨a,c,ha0,ha1,hc0,hc1⟩:=dual_pair (b 0) (b 1) h12
  have ha0':dotProduct (b 0) a=1:=(dotProduct_comm _ _).trans ha0
  have ha1':dotProduct (b 1) a=0:=(dotProduct_comm _ _).trans ha1
  have hc0':dotProduct (b 0) c=0:=(dotProduct_comm _ _).trans hc0
  have hc1':dotProduct (b 1) c=1:=(dotProduct_comm _ _).trans hc1
  let G:A.ker→ₗ[K](Fin 3→K):={
    toFun x:=P x.val 2
    map_add' x y:=congrFun (map_add P x.val y.val) 2
    map_smul' d x:=congrFun (map_smul P d x.val) 2 }
  have h0(x:A.ker):P x.val 0+dotProduct (b 2) a • P x.val 2=0:=by
    have he: A x.val=0:=LinearMap.mem_ker.mp x.property
    rw [hA,Fin.sum_univ_three] at he
    have hh:=congrArg (fun C:Matrix (Fin 3) (Fin 3) K=>C.mulVec a) he
    simp only [Matrix.add_mulVec,Matrix.vecMulVec_mulVec,ha0',ha1',op_smul_eq_smul,one_smul,zero_smul,add_zero,zero_add,Matrix.zero_mulVec] at hh
    exact hh
  have h1(x:A.ker):P x.val 1+dotProduct (b 2) c • P x.val 2=0:=by
    have he: A x.val=0:=LinearMap.mem_ker.mp x.property
    rw [hA,Fin.sum_univ_three] at he
    have hh:=congrArg (fun C:Matrix (Fin 3) (Fin 3) K=>C.mulVec c) he
    simp only [Matrix.add_mulVec,Matrix.vecMulVec_mulVec,hc0',hc1',op_smul_eq_smul,one_smul,zero_smul,add_zero,zero_add,Matrix.zero_mulVec] at hh
    exact hh
  have hi:Function.Injective G:=by
    intro x y he
    change P x.val 2=P y.val 2 at he
    have hl0:=h0 x
    have hr0:=h0 y
    rw [he] at hl0
    have hl1:=h1 x
    have hr1:=h1 y
    rw [he] at hl1
    apply Subtype.ext
    apply hP
    funext j
    fin_cases j
    · exact add_right_cancel (hl0.trans hr0.symm)
    · exact add_right_cancel (hl1.trans hr1.symm)
    · exact he
  have hG:=LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hG
  have hd:=LinearMap.finrank_range_add_finrank_ker A
  omega

theorem normalPhi_kernel_expr
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=Fin 3) N)
    (theta r:Fin 2→Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (x:(normalPhi D theta r E).ker) (k:Fin 2) :
    (if k=0 then x.val.1.val else x.val.2.val)=
      ∑ j,Matrix.vecMulVec (normalPhiX D theta E x.val j) (Matrix.vecMul (r k) (D.basis j).val) := by
  apply sub_eq_zero.mp
  exact congrFun (LinearMap.mem_ker.mp x.property) k

set_option backward.isDefEq.respectTransparency false in
theorem normalPhi_plane_intersection_budget
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=Fin 3) N)
    (theta r:Fin 2→Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (R:Submodule K (Fin 3→K))
    (hb:LinearIndependent K (![Matrix.vecMul (r 0) (D.basis 0).val,
      Matrix.vecMul (r 0) (D.basis 1).val]:Fin 2→Fin 3→K))
    (hR:∀ j,Matrix.vecMul (r 0) (D.basis j).val∈R) :
    Module.finrank K (normalPhi D theta r E).ker≤Module.finrank K ↥(E⊓rowOnlyBank (P:=Fin 3) R)+3 := by
  let Z:=(normalPhi D theta r E).ker
  let P:Z→ₗ[K](Fin 3→Fin 3→K):=(normalPhiX D theta E).domRestrict Z
  let A:Z→ₗ[K]Matrix (Fin 3) (Fin 3) K:=E.subtype.comp ((LinearMap.fst K E E).comp Z.subtype)
  let b:=fun j:Fin 3=>Matrix.vecMul (r 0) (D.basis j).val
  have heq(x:Z):A x=∑ j,Matrix.vecMulVec (P x j) (b j):=by
    have hh:=normalPhi_kernel_expr D theta r E x 0
    rw [if_pos rfl] at hh
    exact hh
  have hd:=triple_first_response_rank (V:=↥Z) (K:=K) A P (normalPhiX_ker_injective D theta r E) b hb heq
  have hle:A.range≤E⊓rowOnlyBank (P:=Fin 3) R:=by
    rintro _ ⟨x,rfl⟩
    constructor
    · exact x.val.1.property
    · rw [heq]
      apply (rowOnlyBank (P:=Fin 3) R).sum_mem
      intro j hj p
      change (P x j p) • b j∈R
      exact R.smul_mem _ (hR j)
  have hr:=Submodule.finrank_mono hle
  change Module.finrank K Z≤_
  omega

#print axioms triple_first_response_rank
#print axioms normalPhi_plane_intersection_budget
end M3Foundation
