import PlaneSplit

/-! Completion of a native restricted test identity by residual
coordinate terms. It permits unconditional reuse of the verified
supported-test lower bounds on projected, locally exact tapes. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def localAC (T:MatrixTape K P Q S I) (E:Submodule K (Matrix P S K)) : Prop :=
  ∀ C∈E,∀ A:Matrix Q P K,
    (∑ i,(T.gamma C i*T.alpha A i) • T.V i)=A*C

abbrev CompletionIndex (P Q S I:Type*) := Sum I ((P×Q)×(Q×S))

noncomputable def completeLocal (T:MatrixTape K P Q S I) :
    MatrixTape K P Q S (CompletionIndex P Q S I) := by
  classical
  exact
    ⟨Sum.elim T.U (fun k p q=>if k.1=(p,q) then 1 else 0),
     Sum.elim T.V (fun k q s=>if k.2=(q,s) then 1 else 0),
     Sum.elim T.W (fun k s p=>
       (if k.1.1=p ∧ k.1.2=k.2.1 ∧ k.2.2=s then 1 else 0)-
         ∑ i,T.U i k.1.1 k.1.2*T.V i k.2.1 k.2.2*T.W i s p)⟩

theorem completeLocal_exact (T:MatrixTape K P Q S I) :
    (completeLocal T).BrentExact := by
  classical
  intro p q q' s s' p'
  rw [Fintype.sum_sum_type]
  change (∑ i,T.U i p q*T.V i q' s*T.W i s' p')+
    (∑ k:(P×Q)×(Q×S),(if k.1=(p,q) then 1 else 0)*
      (if k.2=(q',s) then 1 else 0)*
      ((if k.1.1=p' ∧ k.1.2=k.2.1 ∧ k.2.2=s' then 1 else 0)-
        ∑ i,T.U i k.1.1 k.1.2*T.V i k.2.1 k.2.2*T.W i s' p'))=_
  rw [Fintype.sum_prod_type]
  simp_rw [ite_mul,one_mul,zero_mul]
  simp

theorem alpha_coordinate_matrix (T:MatrixTape K P Q S I) (p:P) (q:Q) (i:I)
    [DecidableEq P] [DecidableEq Q] :
    T.alpha (Matrix.single q p (1:K)) i=T.U i p q := by
  simp only [MatrixTape.alpha,MatrixTape.rotate,MatrixTape.gamma,Matrix.single_apply]
  simp [ite_mul,ite_and,Finset.sum_ite_irrel,eq_comm]

theorem completeLocal_gamma_residual (T:MatrixTape K P Q S I)
    (E:Submodule K (Matrix P S K)) (h:localAC T E)
    (C:Matrix P S K) (hC:C∈E) (k:(P×Q)×(Q×S)) :
    (completeLocal T).gamma C (Sum.inr k)=0 := by
  classical
  obtain ⟨⟨p,q⟩,⟨q',s⟩⟩ := k
  have hh := congrFun (congrFun (h C hC (Matrix.single q p 1)) q') s
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,alpha_coordinate_matrix] at hh
  have hnative : (Matrix.single q p (1:K)*C) q' s = if q=q' then C p s else 0 := by
    by_cases hq:q=q' <;> simp [Matrix.mul_apply,Matrix.single_apply,ite_mul,hq,eq_comm]
  rw [hnative] at hh
  change (∑ p',∑ s', C p' s' *
    ((if p=p' ∧ q=q' ∧ s=s' then 1 else 0)-
      ∑ i,T.U i p q*T.V i q' s*T.W i s' p'))=0
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  have hleft : (∑ p',∑ s',C p' s'*(if p=p' ∧ q=q' ∧ s=s' then 1 else 0)) =
      if q=q' then C p s else 0 := by
    by_cases hq:q=q' <;> simp [hq,mul_ite,ite_and,eq_comm]
  rw [hleft]
  have hright : (∑ p',∑ s',∑ i,C p' s' *
    (T.U i p q*T.V i q' s*T.W i s' p')) =
    ∑ i,T.gamma C i*T.U i p q*T.V i q' s := by
    calc
      _ = ∑ p',∑ i,∑ s',C p' s' *
          (T.U i p q*T.V i q' s*T.W i s' p') := by
        congr 1
        funext p'
        rw [Finset.sum_comm]
      _ = ∑ i,∑ p',∑ s',C p' s' *
          (T.U i p q*T.V i q' s*T.W i s' p') := Finset.sum_comm
      _ = _ := by
        simp only [MatrixTape.gamma,Finset.sum_mul]
        congr 1
        funext i
        congr 1
        funext p'
        congr 1
        funext s'
        ring
  rw [hright,hh,sub_self]

theorem completeLocal_support (T:MatrixTape K P Q S I)
    (E:Submodule K (Matrix P S K)) (h:localAC T E)
    (G:Finset I) (hG:supported T G E) :
    supported (completeLocal T) (G.map Function.Embedding.inl) E := by
  classical
  intro C hC i hi
  cases i with
  | inl j =>
      change T.gamma C j=0
      apply hG C hC j
      intro hj
      exact hi (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  | inr k => exact completeLocal_gamma_residual T E h C hC k

/-- Local rather than whole-tape form of the native three-test bound. -/
theorem local_native_three (T:MatrixTape K P Q S I)
    (E:Submodule K (Matrix P S K)) (h:localAC T E)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3) (hE:Module.finrank K E=3)
    (G:Finset I) (hG:supported T G E) : 9≤G.card := by
  have hh:=native_three (completeLocal_exact T) hp hs (G.map Function.Embedding.inl) E
    (completeLocal_support T E h G hG) hE
  rw [Finset.card_map,hq] at hh
  exact hh

#print axioms completeLocal_exact
#print axioms alpha_coordinate_matrix
#print axioms completeLocal_gamma_residual
#print axioms completeLocal_support
#print axioms local_native_three
end M3SharpPlane
