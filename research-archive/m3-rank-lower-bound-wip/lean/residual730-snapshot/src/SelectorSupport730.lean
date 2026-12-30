import ProjectedPairForbidden730
import SelectorProject730
/-! Quotient-free native projected identities for any exterior
selector, with the old missed triple separated from the extras.
No rank-one assertion about an extra literal is used. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

def projectedWord730 (T:Tape730 (K:=K)) (q p:Fin 3→K) (j0:Fin 3) (i:Fin 21):Mat3 (K:=K):=
  T.alpha (Matrix.vecMulVec q p) i•colProj730 q j0 (T.V i)

theorem projectedWord730_apply (T:Tape730 (K:=K)) (q p:Fin 3→K) (j0:Fin 3) (i:Fin 21) (j s:Fin 3):
    projectedWord730 T q p j0 i j s=T.alpha (Matrix.vecMulVec q p) i*crossCol q j0 j s (T.V i):=rfl

theorem projectedWord730_zero_iff (T:Tape730 (K:=K)) (q p:Fin 3→K) (j0:Fin 3) (hq:q j0≠0) (i:Fin 21):
    projectedWord730 T q p j0 i=0↔T.alpha (Matrix.vecMulVec q p) i=0∨T.V i∈pointBank q:=by
  rw [projectedWord730,smul_eq_zero,colProj730_eq_zero q j0 hq]

theorem projectedWord730_native {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p:Fin 3→K) (j0 j s:Fin 3):
    ∑ i,projectedWord730 T q p j0 i j s•T.W i=0:=native_crossCol_zero h q p j0 j s

theorem projectedWord730_sum_bank {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p:Fin 3→K) (j0:Fin 3) (L O:Finset (Fin 21)) (hd:Disjoint L O)
    (X:Fin 21) (hq:q j0≠0) (hX:T.V X∈pointBank q)
    (hs:∀i∉insert X (L∪O),T.alpha (Matrix.vecMulVec q p) i=0)
    (j s:Fin 3):
    (∑i:{a // a∈L},projectedWord730 T q p j0 i.val j s•T.W i.val)+
    (∑i:{a // a∈O},projectedWord730 T q p j0 i.val j s•T.W i.val)=0:=by
  classical
  let f:=projectedWord730 T q p j0
  have hL:∑ i∈L,f i j s•T.W i=∑i:{a // a∈L},projectedWord730 T q p j0 i.val j s•T.W i.val:=
    Finset.sum_subtype L (fun _=>Iff.rfl) (fun i=>f i j s•T.W i)
  have hO:∑ i∈O,f i j s•T.W i=∑i:{a // a∈O},projectedWord730 T q p j0 i.val j s•T.W i.val:=
    Finset.sum_subtype O (fun _=>Iff.rfl) (fun i=>f i j s•T.W i)
  rw [←hL,←hO,←Finset.sum_union hd]
  have he:∑i∈L∪O,f i j s•T.W i=∑i,f i j s•T.W i:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    have hh:f i=0:=by
      apply (projectedWord730_zero_iff T q p j0 hq i).mpr
      by_cases hix:i=X
      · exact Or.inr (hix ▸ hX)
      · exact Or.inl (hs i (by simp [hix,hnot]))
    rw [hh,Matrix.zero_apply,zero_smul]
  change ∑i∈L∪O,f i j s•T.W i=0
  rw [he]
  exact projectedWord730_native h q p j0 j s

theorem projected_old_aligned730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p:Fin 3→K) (j0:Fin 3) (L O:Finset (Fin 21)) (hd:Disjoint L O)
    (X:Fin 21) (hq:q j0≠0) (hX:T.V X∈pointBank q)
    (hs:∀i∉insert X (L∪O),T.alpha (Matrix.vecMulVec q p) i=0)
    (hLI:LinearIndependent K (fun i:{a // a∈L}=>T.W i.val))
    (M:Mat3 (K:=K)) (hM:M≠0)
    (ho:∀i∈O,projectedWord730 T q p j0 i∈K∙M):
    ∀i∈L,projectedWord730 T q p j0 i∈K∙M:=by
  classical
  let f:=projectedWord730 T q p j0
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hM
  obtain ⟨s,hs0⟩:=Function.ne_iff.mp hj
  have hn:M j s≠0:=hs0
  have he (i:Fin 21) (hi:i∈O) (a b:Fin 3):f i a b=(M a b/M j s)*f i j s:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (ho i hi)
    have h1:=congrFun (congrFun hc a) b
    have h2:=congrFun (congrFun hc j) s
    change c*M a b=f i a b at h1
    change c*M j s=f i j s at h2
    rw [←h1,←h2]
    field_simp [hn] <;> ring
  have hscale(a b:Fin 3):
      (∑ i:{j // j∈O},f i.val a b•T.W i.val)=(M a b/M j s)•(∑ i:{j // j∈O},f i.val j s•T.W i.val):=by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i.val i.property a b,smul_smul]
  have hzero(a b:Fin 3):∑i:{j // j∈L},(f i.val a b-(M a b/M j s)*f i.val j s)•T.W i.val=0:=by
    simp_rw [sub_smul,←smul_smul,Finset.sum_sub_distrib,←Finset.smul_sum]
    have h1:=projectedWord730_sum_bank h q p j0 L O hd X hq hX hs a b
    have h2:=projectedWord730_sum_bank h q p j0 L O hd X hq hX hs j s
    have hv1:(∑i:{j // j∈L},f i.val a b•T.W i.val)= -(∑i:{j // j∈O},f i.val a b•T.W i.val):=
      eq_neg_of_add_eq_zero_left h1
    have hv2:(∑i:{j // j∈L},f i.val j s•T.W i.val)= -(∑i:{j // j∈O},f i.val j s•T.W i.val):=
      eq_neg_of_add_eq_zero_left h2
    rw [hv1,hv2,hscale,smul_neg,sub_self]
  intro i hi
  refine Submodule.mem_span_singleton.mpr ⟨f i j s/M j s,?_⟩
  ext a b
  have hh:=Fintype.linearIndependent_iff.mp hLI
    (fun i:{j // j∈L}=>f i.val a b-(M a b/M j s)*f i.val j s) (hzero a b) ⟨i,hi⟩
  change f i j s/M j s*M a b=f i a b
  have he:=sub_eq_zero.mp hh
  rw [he]
  ring

theorem projected_all_zero_impossible730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p:Fin 3→K) (j0:Fin 3) (L O:Finset (Fin 21)) (hd:Disjoint L O)
    (X:Fin 21) (hq:q j0≠0) (hnq:q≠0) (hp:p≠0) (hX:T.V X∈pointBank q)
    (hs:∀i∉insert X (L∪O),T.alpha (Matrix.vecMulVec q p) i=0)
    (hLI:LinearIndependent K (fun i:{a // a∈L}=>T.W i.val))
    (ho:∀i∈O,projectedWord730 T q p j0 i=0)
    (hNo:(activeSlice T.rotate (Matrix.vecMulVec q p)).card≠3):False:=by
  classical
  have hL:∀i∈L,projectedWord730 T q p j0 i=0:=by
    intro i hi
    ext j s
    have hh:=projectedWord730_sum_bank h q p j0 L O hd X hq hX hs j s
    have h2:∑i:{a // a∈O},projectedWord730 T q p j0 i.val j s•T.W i.val=0:=by
      apply Finset.sum_eq_zero
      intro i hi;rw [ho i.val i.property,Matrix.zero_apply,zero_smul]
    rw [h2,add_zero] at hh
    exact Fintype.linearIndependent_iff.mp hLI _ hh ⟨i,hi⟩
  apply hNo
  let G:=activeSlice T.rotate (Matrix.vecMulVec q p)
  have hlo:3≤G.card:=rankOne_support_mass h.rotate q p hnq hp
  have hup:=exact_point_capacity3 h.rotate (by simp) q hnq G (by
    intro i hi
    have hα:T.alpha (Matrix.vecMulVec q p) i≠0:=by simpa [G,activeSlice,MatrixTape.alpha] using hi
    by_cases hix:i=X
    · exact hix▸hX
    by_cases hiL:i∈L
    · exact ((projectedWord730_zero_iff T q p j0 hq i).mp (hL i hiL)).resolve_left hα
    by_cases hiO:i∈O
    · exact ((projectedWord730_zero_iff T q p j0 hq i).mp (ho i hiO)).resolve_left hα
    exact False.elim (hα (hs i (by simp [hix,hiL,hiO]))))
  exact le_antisymm hup hlo

#print axioms projectedWord730_native
#print axioms projectedWord730_sum_bank
#print axioms projected_old_aligned730
#print axioms projected_all_zero_impossible730
end M3Low223
