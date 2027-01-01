import RegularI5GroupMomentRanks
/-! A group whose exterior U rows share one literal line provides
independent relations among its literal V factors. The weighted
native relation uses arbitrary B; nondegenerate trace pairing lifts
it to the literal V bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem right_group_Vrank_bound_of_common_Urow
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (k p:Fin 3→K) (hp:p≠0)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,Matrix.vecMul k (T.U i)∈K∙p)
    (hNZ:∀ i∈J,Matrix.vecMul k (T.U i)≠0)
    (d:ℕ) (C:Fin d→Matrix (Fin 3) (Fin 3) K) (e:Fin d→J)
    (hC:∀ j,Matrix.vecMul k (C j)=0) (hOff:∀ j i,i∈G→i∉J→T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0):
    Module.finrank K (labelSpan (K:=K) T.V J)+d≤J.card:=by
  classical
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hp
  let r:J→K:=fun i=>Matrix.vecMul k (T.U i.val) q/p q
  have hr(i:J):r i•p=Matrix.vecMul k (T.U i.val):=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hDir i.val i.property)
    dsimp [r]
    rw [←hc]
    change ((c•p) q/p q)•p=c•p
    rw [Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hq]
  have hr0(i:J):r i≠0:=fun he=>hNZ i.val i.property (by rw [←hr,he,zero_smul])
  let U:=bankMap (K:=K) (fun i:J=>T.V i.val)
  let L:(Fin d→K)→ₗ[K](J→K):={
    toFun x:=fun i=>∑ j,x j*(r i*T.gamma (C j) i.val)
    map_add' x y:=by funext i;simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' t x:=by funext i;simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]}
  have hsum(j:Fin d):∑ i:J,(r i*T.gamma (C j) i.val)•T.V i.val=0:=by
    apply traceDualMap_injective
    apply LinearMap.ext
    intro B
    rw [map_sum,map_zero]
    simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,smul_eq_mul]
    have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>Matrix.vecMul k M) (h.mul_cycleCB (C j) B)
    rw [Matrix.vecMul_sum,←Matrix.vecMul_vecMul,hC,Matrix.zero_vecMul] at he
    simp only [Matrix.vecMul_smul] at he
    rw [←Finset.sum_subset (Finset.subset_univ J) (fun i _ hi=>by
      by_cases hg:i∈G
      · rw [hOff j i hg hi,mul_zero,zero_smul]
      · rw [hU i hg,smul_zero]),Finset.sum_subtype J (fun _=>Iff.rfl)] at he
    have hh:=congrFun he q
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    have hrr(i:J):Matrix.vecMul k (T.U i.val) q=r i*p q:=by
      exact (congrFun (hr i) q).symm
    simp only [hrr] at hh
    have h₀:(∑ i:J,(r i*T.gamma (C j) i.val)*traceDualMap (T.V i.val) B)*p q=0:=by
      rw [Finset.sum_mul]
      calc
        _ = ∑ i:J,(T.beta B i.val*T.gamma (C j) i.val)*(r i*p q):=by
          apply Finset.sum_congr rfl
          intro i hi
          change r i*T.gamma (C j) i.val*tracePairLin (T.V i.val) B*p q=_
          rw [tracePairLin_symm]
          change r i*T.gamma (C j) i.val*T.beta B i.val*p q=_
          ring
        _ = 0:=hh
    exact (mul_eq_zero.mp h₀).resolve_right hq
  have hL:L.range≤U.ker:=by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (∑ i:J,(∑ j,x j*(r i*T.gamma (C j) i.val))•T.V i.val)=0
    simp only [Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    rw [←Finset.smul_sum]
    have hh:=hsum j
    simp only [mul_smul] at hh
    rw [hh,smul_zero]
  have hLi:Function.Injective L:=by
    intro x y he
    funext j
    have hh:=congrFun he (e j)
    change (∑ l,x l*(r (e j)*T.gamma (C l) (e j).val))=(∑ l,y l*(r (e j)*T.gamma (C l) (e j).val)) at hh
    simp only [hDelta,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
    exact mul_right_cancel₀ (hr0 (e j)) hh
  have hdim:=Submodule.finrank_mono hL
  rw [LinearMap.finrank_range_of_inj hLi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hUdim:=U.finrank_range_add_finrank_ker
  rw [bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hUdim
  change Module.finrank K (labelSpan (K:=K) T.V J)+Module.finrank K U.ker=J.card at hUdim
  omega

#print axioms right_group_Vrank_bound_of_common_Urow
end M3Atoms
