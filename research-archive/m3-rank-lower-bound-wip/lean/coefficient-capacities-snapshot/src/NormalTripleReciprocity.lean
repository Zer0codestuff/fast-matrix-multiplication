import RestrictedConductor
import NormalTripleColumnGuard
/-! Exact concision and reciprocity on a nonrectangular codimension-
three residual. The physical disjointness guard replaces the stronger
rank-one-column-span avoidance. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I]

theorem normal_triple_alpha_injective
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hrect:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a) :
    Function.Injective T.alphaLin := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro A hA
  by_contra hA0
  have hex:∃ p:Fin 3,(fun q=>A q p)≠0:=by
    by_contra! h
    apply hA0
    ext q p
    exact congrFun (h p) q
  obtain ⟨p,hp⟩:=hex
  let a:Fin 3→K:=fun q=>A q p
  have hz:∀ B∈normalTests N,B.mulVec a=0:=by
    intro B hB
    have hh:B*A=0:=by
      rw [← h.1 A B hB]
      apply Finset.sum_eq_zero
      intro i hi
      have hzero:=congrFun hA i
      change T.alpha A i=0 at hzero
      simp [hzero]
    funext j
    exact congrFun (congrFun hh j) p
  have hbank:normalColumnBank a≤N:=by
    rintro _ ⟨r,rfl⟩
    apply normalTests_detect N
    intro B hB
    change traceLinearMap B (Matrix.vecMulVec a r)=0
    rw [trace_outer_normal,hz B hB,dotProduct_zero]
  have he:normalColumnBank a=N:=by
    apply Submodule.eq_of_le_of_finrank_le hbank
    rw [hN,normalColumnBank_finrank a hp,Fintype.card_fin]
  exact hrect a hp he.symm

theorem normal_triple_gamma_injective [IsAlgClosed K]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hrect:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r)) :
    Function.Injective T.gammaLin := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro C hC
  by_contra hC0
  have hex:∃ p:Fin 3,(fun q=>C p q)≠0:=by
    by_contra! h
    apply hC0
    ext p q
    exact congrFun (h p) q
  obtain ⟨p,hp⟩:=hex
  let r:Fin 3→K:=fun q=>C p q
  have hz:∀ B∈normalTests N,Matrix.vecMul r B=0:=by
    intro B hB
    have hh:C*B=0:=by
      rw [← h.2 C B hB]
      apply Finset.sum_eq_zero
      intro i hi
      have hzero:=congrFun hC i
      change T.gamma C i=0 at hzero
      simp [hzero]
    funext j
    exact congrFun (congrFun hh p) j
  have houter:∀ a:Fin 3→K,Matrix.vecMulVec a r∈N:=by
    intro a
    apply normalTests_detect N
    intro B hB
    rw [trace_outer_normal,Matrix.dotProduct_mulVec,hz B hB,zero_dotProduct]
  have hbank:rowOnlyBank (P:=Fin 3) (K∙r)≤N:=by
    intro Y hY
    obtain ⟨q,hq⟩:=exists_nonzero_coord hp
    let a:Fin 3→K:=fun p=>Y p q/r q
    have he:Y=Matrix.vecMulVec a r:=by
      ext p j
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hY p)
      have hh:=congrFun hc q
      have hj:=congrFun hc j
      change c*r q=Y p q at hh
      change c*r j=Y p j at hj
      change Y p j=(Y p q/r q)*r j
      rw [← hh,mul_div_cancel_right₀ _ hq,hj]
    rw [he]
    exact houter a
  have he:rowOnlyBank (P:=Fin 3) (K∙r)=N:=by
    apply Submodule.eq_of_le_of_finrank_le hbank
    rw [hN,rowOnlyBank_finrank,finrank_span_singleton hp,Fintype.card_fin,mul_one]
  exact hrect r hp he.symm

theorem normalTests_zero_finrank_of_disjoint
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta)) :
    Module.finrank K ↥(normalTests N⊓(rightApply (S:=Fin 3) eta).ker)+Module.finrank K N+3=9 := by
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq N (normalColumnBank eta)
  rw [heta.eq_bot,finrank_bot,add_zero,normalColumnBank_finrank eta heta0,Fintype.card_fin] at hd
  have hh:=normalTests_finrank (N⊔normalColumnBank eta)
  rw [normalTests_sup,normalTests_columnBank,Fintype.card_fin] at hh
  omega

theorem MatrixTape.RestrictedExact.conductor_reciprocity_disjoint
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta)) (d:I→K)
    (C:(Fin 3→K)→Matrix (Fin 3) (Fin 3) K)
    (hC:∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i) (u v:Fin 3→K) :
    Matrix.vecMul v (C u)=Matrix.vecMul u (C v) := by
  have he := N.sub_mem (h.cycle_defect (outerColumnLin eta v) (C u))
    (h.cycle_defect (outerColumnLin eta u) (C v))
  have hs : (∑ i,(T.gamma (C u) i*T.alpha (outerColumnLin eta v) i) • T.V i) =
      ∑ i,(T.gamma (C v) i*T.alpha (outerColumnLin eta u) i) • T.V i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hC,hC]
    change (T.maskLin eta u i*d i*T.maskLin eta v i) • T.V i =
      (T.maskLin eta v i*d i*T.maskLin eta u i) • T.V i
    congr 1
    ring
  rw [hs] at he
  have he' : outerColumnLin eta v*C u-outerColumnLin eta u*C v∈N := by
    convert he using 1
    abel
  rw [outerColumnLin_apply,outerColumnLin_apply,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,
    ← Matrix.vecMulVec_sub] at he'
  have hm:Matrix.vecMulVec eta (Matrix.vecMul v (C u)-Matrix.vecMul u (C v))∈normalColumnBank eta:=
    ⟨_,rfl⟩
  have hh:Matrix.vecMulVec eta (Matrix.vecMul v (C u)-Matrix.vecMul u (C v))∈N⊓normalColumnBank eta:=⟨he',hm⟩
  rw [heta.eq_bot,Submodule.mem_bot] at hh
  obtain ⟨q,hq⟩:=exists_nonzero_coord heta0
  funext s
  have hh':eta q*(Matrix.vecMul v (C u) s-Matrix.vecMul u (C v) s)=0:=congrFun (congrFun hh q) s
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hq)

#print axioms normal_triple_alpha_injective
#print axioms normal_triple_gamma_injective
#print axioms MatrixTape.RestrictedExact.conductor_reciprocity_disjoint
end M3Foundation
