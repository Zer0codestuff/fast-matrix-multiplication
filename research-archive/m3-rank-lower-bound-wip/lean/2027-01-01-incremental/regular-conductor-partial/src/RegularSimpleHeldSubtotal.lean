import RegularAtomSixBank
import TraceAnnihilator
/-! A rank-one native held-pair subtotal has a genuine simple
replacement, obtained by taking a coordinate functional in its
one-dimensional image. No external classification of tensors. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def nativeHeldSubtotal (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (c:I→K):
    Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K where
  toFun B:=∑ i,(c i*T.beta B i)•T.U i
  map_add' B C:=by
    simp only [←MatrixTape.betaLin_apply,map_add,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' t B:=by
    simp only [←MatrixTape.betaLin_apply,map_smul,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    simp only [RingHom.id_apply]
    ring

theorem rank_one_matrix_map_factor
    (F:Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K)
    (hr:Module.finrank K F.range≤1):
    ∃ X Y:Matrix (Fin 3) (Fin 3) K,∀ B,F B=tracePairLin B Y•X:=by
  classical
  by_cases hz:F=0
  · exact ⟨0,0,fun B=>by change F B=tracePairLin B 0•0;rw [hz];simp⟩
  have hR:F.range≠⊥:=fun he=>hz (LinearMap.range_eq_bot.mp he)
  obtain ⟨X,hX,hX0⟩:=(Submodule.ne_bot_iff _).mp hR
  have hEq:K∙X=F.range:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hX) (by rwa [finrank_span_singleton hX0])
  obtain ⟨p,q,hpq⟩:∃ p q,X p q≠0:=by
    by_contra! hbad;exact hX0 (Matrix.ext fun p q=>hbad p q)
  let L:Matrix (Fin 3) (Fin 3) K→ₗ[K]K:={
    toFun B:=F B p q/(X p q)
    map_add' B C:=by rw [map_add,Matrix.add_apply,add_div]
    map_smul' t B:=by rw [map_smul,Matrix.smul_apply,smul_eq_mul,mul_div_assoc];rfl}
  obtain ⟨Y,hY⟩:=traceDualMap_surjective L
  refine ⟨X,Y,fun B=>?_⟩
  have hB:F B∈K∙X:=hEq.symm ▸ (show F B∈F.range from ⟨B,rfl⟩)
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hB
  have he:tracePairLin B Y=L B:=by
    rw [tracePairLin_symm]
    exact congrArg (fun M:Module.Dual K (Matrix (Fin 3) (Fin 3) K)=>M B) hY
  have hLB:L B=t:=by
    change F B p q/X p q=t
    rw [←ht,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hpq]
  rw [he,hLB,ht]

theorem rank_one_held_subtotal_factor
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (c:I→K)
    (hr:Module.finrank K (nativeHeldSubtotal T c).range≤1):
    ∃ X Y:Matrix (Fin 3) (Fin 3) K,∀ B,nativeHeldSubtotal T c B=tracePairLin B Y•X:=
  rank_one_matrix_map_factor (nativeHeldSubtotal T c) hr

theorem rank_one_held_subtotal_simple
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (c:I→K)
    (hr:Module.finrank K (nativeHeldSubtotal T c).range≤1):
    ∃ X Y:Matrix (Fin 3) (Fin 3) K,∀ p q q' s,
      ∑ i,c i*(T.U i p q*T.V i q' s)=X p q*Y q' s:=by
  classical
  let F:=nativeHeldSubtotal T c
  obtain ⟨X,Y,hXY⟩:=rank_one_held_subtotal_factor T c hr
  refine ⟨X,Y,fun p q q' s=>?_⟩
  let B:=Matrix.vecMulVec (unitVec (K:=K) s) (unitVec (K:=K) q')
  have he:=congrFun (congrFun (hXY B) p) q
  have hbeta(i:I):T.beta B i=T.V i q' s:=by
    change tracePairLin B (T.V i)=_
    rw [tracePairLin_symm,show B=Matrix.vecMulVec (unitVec (K:=K) s) (unitVec (K:=K) q') from rfl,tracePairLin_outer]
    simp [B,unitVec,Matrix.vecMul,dotProduct_single_one,single_dotProduct]
  have hY:tracePairLin B Y=Y q' s:=by
    rw [tracePairLin_symm,show B=Matrix.vecMulVec (unitVec (K:=K) s) (unitVec (K:=K) q') from rfl,tracePairLin_outer]
    simp [B,unitVec,Matrix.vecMul,dotProduct_single_one,single_dotProduct]
  change (∑ i,(c i*T.beta B i)•T.U i) p q=(tracePairLin B Y•X) p q at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hbeta,hY] at he
  calc
    _ = ∑ i,(c i*T.V i q' s)*T.U i p q:=by apply Finset.sum_congr rfl;intro i hi;ring
    _ = Y q' s*X p q:=he
    _ = _:=mul_comm _ _

#print axioms rank_one_held_subtotal_factor
#print axioms rank_one_held_subtotal_simple
end M3Atoms
