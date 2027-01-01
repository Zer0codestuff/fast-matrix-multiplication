import RegularI5GroupMomentRanks
/-! An inactive literal label is allowed in the binary dual test:
its B=k⊗s moment coefficient vanishes, so the active group relations
and literal U rank bound remain exact. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem right_group_Urank_bound_with_inactive
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (k v:Fin 3→K) (hv:v≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (d:ℕ) (C:Fin d→Matrix (Fin 3) (Fin 3) K) (e:Fin d→J)
    (hC:∀ j,(C j).mulVec k=0) (hOff:∀ j i,i∈G→i∉J→(T.V i).mulVec k=0∨T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0):
    Module.finrank K (labelSpan (K:=K) T.U J)+d≤J.card:=by
  classical
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hv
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
        · rcases hOff j i hg hi with hz|hz
          · rw [hb,hz,dotProduct_zero,zero_mul,zero_smul]
          · rw [hz,mul_zero,zero_smul]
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

#print axioms right_group_Urank_bound_with_inactive
end M3Atoms
