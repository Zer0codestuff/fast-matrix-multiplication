import RegularQ5GroupClosure
/-! Independent projected dyad group generators separate the native
moments group by group, even when there are three groups and only two
partial words.  No right-vector independence is assumed. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem literal_multi_group_moment_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k:Fin 3→K) (ha:a≠0) (hk:k≠0)
    (v:J→Fin 3→K) (co:J→I→K)
    (hgroup:∀ i,(T.W i).mulVec a≠0→(T.V i).mulVec k=∑ j,co j i•v j)
    (hLift:∀ j,LiteralMomentLift T eta a (co j))
    (hM:∀ j:J,∀ u:Fin 3→K,∑ i,(co j i*T.maskLin eta u i)•(T.W i).mulVec a=0) : False := by
  classical
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
  let u:Fin 3→K:=Pi.single p (a p)⁻¹
  let s:Fin 3→K:=unitVec 0
  let A:=Matrix.vecMulVec s u
  let B:=Matrix.vecMulVec k s
  have hu:dotProduct u a=1:=by simp [u,single_dotProduct,inv_mul_cancel₀ hp]
  have hs:dotProduct s s=1:=by simp [s,unitVec,dotProduct_single_one]
  have hBA:(B*A).mulVec a=k:=by
    rw [←Matrix.mulVec_mulVec]
    change (Matrix.vecMulVec k s).mulVec ((Matrix.vecMulVec s u).mulVec a)=k
    have hA:(Matrix.vecMulVec s u).mulVec a=s:=by rw [Matrix.vecMulVec_mulVec,hu,op_smul_eq_smul,one_smul]
    rw [hA,Matrix.vecMulVec_mulVec,hs,op_smul_eq_smul,one_smul]
  have hsum:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec a) (h.mul_eq A B)
  change (∑ i,(T.alpha A i*T.beta B i)•T.W i).mulVec a=(B*A).mulVec a at hsum
  rw [Matrix.sum_mulVec,hBA] at hsum
  simp_rw [Matrix.smul_mulVec] at hsum
  have heq:(∑ i,(T.alpha A i*T.beta B i)•(T.W i).mulVec a)=
      ∑ j,dotProduct s (v j)•(∑ i,(co j i*T.alpha A i)•(T.W i).mulVec a):=by
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hw:(T.W i).mulVec a=0
    · simp [hw]
    · rw [show T.beta B i=dotProduct s ((T.V i).mulVec k) from beta_outer_column_eval T k s i,hgroup i hw,dotProduct_sum]
      simp_rw [dotProduct_smul,smul_eq_mul]
      rw [Finset.mul_sum,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      ring
  rw [heq] at hsum
  have hz:(∑ j,dotProduct s (v j)•(∑ i,(co j i*T.alpha A i)•(T.W i).mulVec a))=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hLift j (hM j) A,smul_zero]
  exact hk (hsum.symm.trans hz)

theorem partial_dyad_moment_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta kMask a:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (hzero:∀ (w:partialSecondConductor T eta G) (i:I),i∉G→T.beta (PartialRep T eta G hB kMask w).val i=0)
    (wf wg:partialSecondConductor T eta G) (u:Fin 3→K) :
    ∑ i:G,(T.maskLin eta u i.val*T.maskLin eta kMask i.val)•
      Matrix.vecMulVec ((T.W i.val).mulVec a) (partialWordVector T eta G wf wg i)=0 := by
  have hh:=LinearMap.mem_ker.mp (partial_mask_moment_kernel h eta kMask G hB hzero u)
  have h0:=congrArg (fun F:partialSecondConductor T eta G→ₗ[K]Matrix (Fin 3) (Fin 3) K=>(F wf).mulVec a) hh
  have h1:=congrArg (fun F:partialSecondConductor T eta G→ₗ[K]Matrix (Fin 3) (Fin 3) K=>(F wg).mulVec a) hh
  simp only [LinearMap.zero_apply,Matrix.zero_mulVec] at h0 h1
  ext p q
  fin_cases q
  · have hh:=congrFun h0 p
    change ((∑ i:G,(T.maskLin eta u i.val*T.maskLin eta kMask i.val*wf.val i)•T.W i.val).mulVec a) p=0 at hh
    rw [Matrix.sum_mulVec] at hh
    simp_rw [Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    simpa [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,partialWordVector,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hh
  · have hh:=congrFun h1 p
    change ((∑ i:G,(T.maskLin eta u i.val*T.maskLin eta kMask i.val*wg.val i)•T.W i.val).mulVec a) p=0 at hh
    rw [Matrix.sum_mulVec] at hh
    simp_rw [Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    simpa [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,partialWordVector,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hh

theorem independent_dyad_group_moments
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta kMask a:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (hzero:∀ (w:partialSecondConductor T eta G) (i:I),i∉G→T.beta (PartialRep T eta G hB kMask w).val i=0)
    (wf wg:partialSecondConductor T eta G) (l:J→Fin 3→K) (b:J→Fin 2→K) (co:J→I→K)
    (hlnz:∀ j,l j≠0) (hLI:LinearIndependent K (fun j=>Matrix.vecMulVec (l j) (b j)))
    (hsupp:∀ j i,i∉G→co j i=0)
    (hleft:∀ j (i:G),co j i.val≠0→(T.W i.val).mulVec a∈K∙l j)
    (hgroup:∀ i:G,(T.W i.val).mulVec a≠0→T.maskLin eta kMask i.val•partialWordVector T eta G wf wg i=∑ j,co j i.val•b j) :
    ∀ j:J,∀ u:Fin 3→K,∑ i,(co j i*T.maskLin eta u i)•(T.W i).mulVec a=0 := by
  classical
  intro j u
  let M:J→Fin 3→K:=fun j=>∑ i:G,(co j i.val*T.maskLin eta u i.val)•(T.W i.val).mulVec a
  have hline (j:J):M j∈K∙l j:=by
    apply Submodule.sum_mem
    intro i hi
    by_cases hz:co j i.val=0
    · rw [hz,zero_mul,zero_smul];exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hleft j i hz)
  choose t ht using fun j=>Submodule.mem_span_singleton.mp (hline j)
  have he:∑ j,Matrix.vecMulVec (M j) (b j)=0:=by
    have hh:=partial_dyad_moment_zero h eta kMask a G hB hzero wf wg u
    have hs:(∑ i:G,(T.maskLin eta u i.val*T.maskLin eta kMask i.val)•Matrix.vecMulVec ((T.W i.val).mulVec a) (partialWordVector T eta G wf wg i))=
      ∑ j,Matrix.vecMulVec (M j) (b j):=by
      ext p q
      simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,M,Finset.sum_apply,Pi.smul_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hw:(T.W i.val).mulVec a=0
      · simp [hw]
      · have hv:=congrFun (hgroup i hw) q
        simp [Pi.smul_apply,smul_eq_mul,Finset.sum_apply] at hv
        rw [show T.maskLin eta u i.val*T.maskLin eta kMask i.val*((T.W i.val).mulVec a p*partialWordVector T eta G wf wg i q)=
          T.maskLin eta u i.val*(T.W i.val).mulVec a p*(T.maskLin eta kMask i.val*partialWordVector T eta G wf wg i q) by ring,hv,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
    rwa [hs] at hh
  have hz:∑ j,t j•Matrix.vecMulVec (l j) (b j)=0:=by
    rw [←he]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←ht j]
    ext p q
    simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have ht0:=Fintype.linearIndependent_iff.mp hLI t hz
  have hm0:M j=0:=by rw [←ht j,ht0 j,zero_smul]
  rw [←Finset.sum_subset (Finset.subset_univ G) (fun i _ hi=>by rw [hsupp j i hi,zero_mul,zero_smul])]
  rw [Finset.sum_subtype G (fun _=>Iff.rfl)]
  exact hm0

#print axioms literal_multi_group_moment_impossible
#print axioms independent_dyad_group_moments
end M3Atoms
