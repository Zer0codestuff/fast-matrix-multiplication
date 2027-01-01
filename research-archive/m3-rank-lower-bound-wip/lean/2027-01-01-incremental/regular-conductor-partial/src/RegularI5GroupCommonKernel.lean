import RegularI5GroupDualRanks
/-! A group of literal V rank at most three whose V_i k are one
nonzero right line has an actual common subtotal kernel of
codimension at most two. This avoids inferring any native lower
bound from a projected tensor. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def groupVKernelBank (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) (k:Fin 3→K):
    Submodule K (Matrix (Fin 3) (Fin 3) K):=labelSpan (K:=K) T.V J⊓(rightApply k).ker

theorem groupVKernelBank_dim_le_two
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) (k:Fin 3→K)
    (hV:Module.finrank K (labelSpan (K:=K) T.V J)≤3)
    (hNZ:∃ i∈J,(T.V i).mulVec k≠0):Module.finrank K (groupVKernelBank T J k)≤2:=by
  let V:=labelSpan (K:=K) T.V J
  let D:=rightApply (S:=Fin 3) k
  have hD:V.map D≠⊥:=by
    obtain ⟨i,hi,hiz⟩:=hNZ
    intro he
    have hh:D (T.V i)∈V.map D:=⟨T.V i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,rfl⟩
    rw [he,Submodule.mem_bot] at hh
    exact hiz hh
  have hd:1≤Module.finrank K (V.map D):=Nat.pos_of_ne_zero (fun he=>hD (Submodule.finrank_eq_zero.mp he))
  have he:=finrank_map_inf_ker V D
  change Module.finrank K V≤3 at hV
  change Module.finrank K ↥(V⊓D.ker)≤2
  omega

theorem right_group_common_kernel
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (j:J) (k v:Fin 3→K) (hv:v≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C.mulVec k=0)
    (hOff:∀ i∈G,i∉J→T.gamma C i=0):
    traceAnnihilator (groupVKernelBank T J k)≤
      (nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma C i)).ker:=by
  classical
  let L:=groupVKernelBank T J k
  let F:=nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma C i)
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hv
  let s:Fin 3→K:=Pi.single p (v p)⁻¹
  have hs:dotProduct s v=1:=by simp [s,single_dotProduct,inv_mul_cancel₀ hp]
  let B0:=Matrix.vecMulVec k s
  let c:J→K:=fun i=>T.beta B0 i.val
  have hc(i:J):c i•v=(T.V i.val).mulVec k:=by
    obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp (hDir i.val i.property)
    change T.beta B0 i.val•v=_
    rw [beta_outer_column_eval T k s i.val,←hr,dotProduct_smul,hs,smul_eq_mul,mul_one]
  have hc0(i:J):c i≠0:=fun he=>hNZ i.val i.property (by rw [←hc,he,zero_smul])
  have hDiff(i:J):T.V i.val-(c i/c j)•T.V j.val∈L:=by
    refine ⟨Submodule.sub_mem _ (Submodule.subset_span ⟨i,rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)),?_⟩
    apply LinearMap.mem_ker.mpr
    change (T.V i.val-(c i/c j)•T.V j.val).mulVec k=0
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,←hc,←hc,smul_smul,div_mul_cancel₀ _ (hc0 j),sub_self]
  have hF0:F B0=0:=by
    have hh:=h.mul_cycleCB C B0
    rw [show B0=Matrix.vecMulVec k s from rfl,Matrix.mul_vecMulVec,hC,Matrix.zero_vecMulVec] at hh
    change (∑ i,((if i∉G then 0 else T.gamma C i)*T.beta B0 i)•T.U i)=0
    rw [←hh]
    apply Finset.sum_congr rfl
    intro i hi
    change ((if i∉G then 0 else T.gamma C i)*T.beta B0 i)•T.U i=(T.beta B0 i*T.gamma C i)•T.U i
    by_cases hg:i∈G
    · simp [hg,mul_comm]
    · have hβ:T.beta B0 i=0:=by
        change T.beta (Matrix.vecMulVec k s) i=0
        rw [beta_outer_column_eval T k s i,hV i hg,dotProduct_zero]
      simp [hg,hβ]
  intro B hB
  have hbeta(i:J):T.beta B i.val=(c i/c j)*T.beta B j.val:=by
    have hh:tracePairLin (T.V i.val-(c i/c j)•T.V j.val) B=0:=(mem_traceAnnihilator_iff L B).mp hB _ (hDiff i)
    rw [tracePairLin_symm,map_sub,map_smul] at hh
    exact sub_eq_zero.mp hh
  let t:=T.beta B j.val/c j
  have hF:F B=t•F B0:=by
    change (∑ i,((if i∉G then 0 else T.gamma C i)*T.beta B i)•T.U i)=
      t•(∑ i,((if i∉G then 0 else T.gamma C i)*T.beta B0 i)•T.U i)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hI:i∈G
    · by_cases hJ:i∈J
      · have hb:=hbeta ⟨i,hJ⟩
        simp only [hI,not_true_eq_false,if_false,smul_smul]
        congr 1
        rw [hb]
        change T.gamma C i*(c ⟨i,hJ⟩/c j*T.beta B j.val)=t*(T.gamma C i*c ⟨i,hJ⟩)
        dsimp [t]
        ring
      · simp [hI,hOff i hI hJ]
    · simp [hI]
  apply LinearMap.mem_ker.mpr
  rw [hF,hF0,smul_zero]

#print axioms groupVKernelBank_dim_le_two
#print axioms right_group_common_kernel
end M3Atoms
