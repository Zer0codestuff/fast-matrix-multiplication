import RegularStationSimpleCompression
import RegularI5HalfGroups
/-! Independent physical binary tests isolating one literal right
class supply independent relations among its literal U factors.
Their native subtotals lie in the same stationary physical plane;
at least one additional rank is lost on removing its nonzero
exterior U projection. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem right_group_Urank_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (k v:Fin 3→K) (hv:v≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (d:ℕ) (C:Fin d→Matrix (Fin 3) (Fin 3) K) (e:Fin d→J)
    (hC:∀ j,(C j).mulVec k=0) (hOff:∀ j i,i∈G→i∉J→T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0):
    Module.finrank K (labelSpan (K:=K) T.U J)+d≤J.card:=by
  classical
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hv
  letI : Fintype {i:I // i∈J} := (inferInstance : Fintype ↥J)
  let s:Fin 3→K:=Pi.single p (v p)⁻¹
  have hs:dotProduct s v=1:=by simp [s,single_dotProduct,inv_mul_cancel₀ hp]
  let r:J→K:=fun i=>dotProduct s ((T.V i.val).mulVec k)
  have hr(i:J):r i≠0:=by
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hDir i.val i.property)
    have ht0:t≠0:=fun he=>hNZ i.val i.property (by rw [he,zero_smul] at ht;exact ht.symm)
    change dotProduct s ((T.V i.val).mulVec k)≠0
    rw [←ht,dotProduct_smul,hs,smul_eq_mul,mul_one]
    exact ht0
  let U:=bankMap (K:=K) (fun i:J=>T.U i.val)
  let L:(Fin d→K)→ₗ[K](J→K):={
    toFun x:=fun i=>∑ j,x j*(r i*T.gamma (C j) i.val)
    map_add' x y:=by funext i;simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' t x:=by funext i;simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]}
  have hL:L.range≤U.ker:=by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (∑ i:J,(∑ j,x j*(r i*T.gamma (C j) i.val))•T.U i.val)=0
    simp only [Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    rw [←Finset.smul_sum]
    have hsum:∑ i:J,(r i*T.gamma (C j) i.val)•T.U i.val=0:=by
      let B:=Matrix.vecMulVec k s
      have he:=h.mul_cycleCB (C j) B
      have hb(i:I):T.beta B i=dotProduct s ((T.V i).mulVec k):=beta_outer_column_eval T k s i
      rw [Matrix.mul_vecMulVec,hC,Matrix.zero_vecMulVec] at he
      rw [←Finset.sum_subset (Finset.subset_univ J) (fun i _ hi=>by
        by_cases hg:i∈G
        · rw [hOff j i hg hi,mul_zero,zero_smul]
        · rw [hb,hV i hg,dotProduct_zero,zero_mul,zero_smul]),Finset.sum_subtype J (fun _=>Iff.rfl) (fun i:I=>(T.beta B i*T.gamma (C j) i)•T.U i)] at he
      simpa [r,hb] using he
      all_goals exact (inferInstance : Fintype ↥J)
    simp only [mul_smul] at hsum
    rw [hsum,smul_zero]
  have hLi:Function.Injective L:=by
    intro x y he
    funext j
    have hh:=congrFun he (e j)
    change (∑ l,x l*(r (e j)*T.gamma (C l) (e j).val))=(∑ l,y l*(r (e j)*T.gamma (C l) (e j).val)) at hh
    simp only [hDelta,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
    exact mul_right_cancel₀ (hr (e j)) hh
  have hdim:=Submodule.finrank_mono hL
  rw [LinearMap.finrank_range_of_inj hLi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hU:=U.finrank_range_add_finrank_ker
  rw [bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hU
  change Module.finrank K (labelSpan (K:=K) T.U J)+Module.finrank K U.ker=J.card at hU
  omega

theorem right_group_subtotal_range_le
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (k:Fin 3→K)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:Matrix.vecMul k C=0)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hOff:∀ i∈G,i∉J→T.gamma C i=0):
    (nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma C i)).range≤
      (labelSpan (K:=K) T.U J)⊓(leftApply (Q:=Fin 3) k).ker:=by
  classical
  let F:=nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma C i)
  let U:=labelSpan (K:=K) T.U J
  let P:=leftApply (Q:=Fin 3) k
  change F.range≤U⊓P.ker
  rintro _ ⟨B,rfl⟩
  refine ⟨?_,?_⟩
  · change (∑ i,( (if i∉G then 0 else T.gamma C i)*T.beta B i)•T.U i)∈U
    apply Submodule.sum_mem
    intro i hi
    by_cases hj:i∈J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hj⟩,rfl⟩)
    · by_cases hg:i∈G
      · simp [hg,hOff i hg hj]
      · simp [hg]
  · apply LinearMap.mem_ker.mpr
    change P (∑ i,((if i∉G then 0 else T.gamma C i)*T.beta B i)•T.U i)=0
    have he:=congrArg P (h.mul_cycleCB C B)
    rw [map_sum]
    simp only [map_smul]
    have hR:P (C*B)=0:=by
      rw [show P (C*B)=Matrix.vecMul k (C*B) from leftApply_eq_vecMul k (C*B)]
      rw [←Matrix.vecMul_vecMul,hC,Matrix.zero_vecMul]
    rw [map_sum,hR] at he
    simp only [map_smul] at he
    rw [←he]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hg:i∈G
    · simp [hg,mul_comm]
    · have hz:P (T.U i)=0:=by rw [show P (T.U i)=Matrix.vecMul k (T.U i) from leftApply_eq_vecMul k (T.U i)];exact hU i hg
      simp [hg,hz]

theorem right_group_subtotal_rank_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (k:Fin 3→K)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:Matrix.vecMul k C=0)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hOff:∀ i∈G,i∉J→T.gamma C i=0)
    (hExt:∃ i∈J,Matrix.vecMul k (T.U i)≠0):
    Module.finrank K (nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma C i)).range+1≤Module.finrank K (labelSpan (K:=K) T.U J):=by
  classical
  let F:=nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma C i)
  let U:=labelSpan (K:=K) T.U J
  let P:=leftApply (Q:=Fin 3) k
  have hF:F.range≤U⊓P.ker:=right_group_subtotal_range_le h G J hJG k C hC hU hOff
  have hd:=Submodule.finrank_mono hF
  have h1:1≤Module.finrank K (U.map P):=by
    obtain ⟨i,hi,hiz⟩:=hExt
    have hn:U.map P≠⊥:=by
      intro he
      have hh:P (T.U i)∈U.map P:=⟨T.U i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,rfl⟩
      rw [he,Submodule.mem_bot] at hh
      exact hiz (by rwa [←leftApply_eq_vecMul k (T.U i)])
    exact Nat.pos_of_ne_zero (fun hz=>hn (Submodule.finrank_eq_zero.mp hz))
  have hrank:=finrank_map_inf_ker U P
  change Module.finrank K F.range+1≤Module.finrank K U
  change Module.finrank K F.range≤Module.finrank K ↥(U⊓P.ker) at hd
  omega

#print axioms right_group_Urank_bound
#print axioms right_group_subtotal_rank_bound
end M3Atoms
