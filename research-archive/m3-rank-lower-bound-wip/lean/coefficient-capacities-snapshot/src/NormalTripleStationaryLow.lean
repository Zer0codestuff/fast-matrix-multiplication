import NormalTripleConductorCount
import NormalRestrictedBank
import MMRank.GenericMatrixDirections
import MatrixLLD
/-! Stationary first-conductor words on nonrectangular residuals
have literal rank-one first coefficients, despite the missing normal. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.RestrictedExact.normal_stationary_rep_outer_disjoint
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hγ:Function.Injective T.gammaLin)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (u₀ : Fin 3→K) (h1 : ∀ j,T.maskLin eta u₀ j=1)
    (d:I→K) (hd:d∈T.conductorD eta) (i:I) (hi:d i≠0)
    (hclass:∀ j,d j≠0→∀ u,T.maskLin eta u j=T.maskLin eta u i) :
    ∃ b : Fin 3→K,b≠0∧T.gamma (Matrix.vecMulVec ((T.U i).mulVec eta) b)=d := by
  classical
  obtain ⟨C,hC⟩:=T.exists_conductor_rep eta d hd
  have hCu₀:T.gamma (C u₀)=d := by funext j; rw [hC,h1,one_mul]
  have hCeq (u:Fin 3→K) : C u=T.maskLin eta u i • C u₀ := by
    apply hγ
    rw [map_smul]
    funext j
    change T.gamma (C u) j=T.maskLin eta u i*T.gamma (C u₀) j
    rw [hC,hCu₀]
    by_cases hj:d j=0
    · simp [hj]
    · rw [hclass j hj u]
  let a:=(T.U i).mulVec eta
  let b:=Matrix.vecMul u₀ (C u₀)
  have he:C u₀=Matrix.vecMulVec a b := by
    ext p s
    have hh:=h.conductor_reciprocity_disjoint eta heta0 heta d C hC u₀ (Pi.single p 1)
    rw [hCeq (Pi.single p 1),T.maskLin_dot,single_dotProduct,one_mul,Matrix.vecMul_smul] at hh
    have hp:=congrFun hh s
    change (Matrix.vecMul (Pi.single p 1) (C u₀)) s=a p*b s at hp
    simpa [Matrix.single_one_vecMul,Matrix.vecMulVec_apply] using hp
  have hb:b≠0 := by
    intro hb0
    have hC0:C u₀=0 := by rw [he,hb0]; ext p s; simp [Matrix.vecMulVec_apply]
    rw [hC0] at hCu₀
    exact hi (by rw [← hCu₀]; simp [MatrixTape.gamma])
  exact ⟨b,hb,he ▸ hCu₀⟩


theorem nonrect_row_test_nonzero
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hrect:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (r:Fin 3→K) (hr:r≠0) :
    ∃ B∈normalTests N,Matrix.vecMul r B≠0 := by
  classical
  by_contra! h
  have houter:∀ a:Fin 3→K,Matrix.vecMulVec a r∈N:=by
    intro a
    apply normalTests_detect N
    intro B hB
    rw [trace_outer_normal,Matrix.dotProduct_mulVec,h B hB,zero_dotProduct]
  have hbank:rowOnlyBank (P:=Fin 3) (K∙r)≤N:=by
    intro Y hY
    obtain ⟨q,hq⟩:=exists_nonzero_coord hr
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
    rw [hN,rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]
  exact hrect r hr he.symm

theorem normal_stationary_support_low
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hrect:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (eta a b:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C=Matrix.vecMulVec a b)
    (G:Finset I) (hG:∀ i∉G,T.gamma C i=0)
    (heval:∀ i∈G,(T.U i).mulVec eta=a)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta) :
    ∀ i∈G,(T.U i).rank≤1 := by
  classical
  intro i hi
  by_contra! hr
  have hprop (j:↥G):∃ c:K,T.U j.val=c • T.U i:=by
    apply matrix_proportional_of_pointwise_cross _ _ (by omega)
    apply hgen i j.val
    intro p q
    rw [heval i hi,heval j.val j.property,mul_comm]
  choose c hc using hprop
  obtain ⟨B,hB,hB0⟩:=nonrect_row_test_nonzero N hN hrect b hb
  have hh:=h.2 C B hB
  have hs : (∑ i:I,(T.gamma C i*T.beta B i) • T.U i)=
      ∑ i∈G,(T.gamma C i*T.beta B i) • T.U i:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hnot
    simp [hG j hnot]
  rw [hs,Finset.sum_subtype G (fun _=>Iff.rfl) (fun j:I=>(T.gamma C j*T.beta B j) • T.U j)] at hh
  simp_rw [hc,smul_smul,← Finset.sum_smul] at hh
  let z:=∑ j:↥G,T.gamma C j.val*T.beta B j.val*c j
  have hz:z≠0:=by
    intro he
    change z • T.U i=C*B at hh
    rw [he,zero_smul,hC,Matrix.vecMulVec_mul] at hh
    obtain ⟨p,hp⟩:=exists_nonzero_coord ha
    obtain ⟨q,hq⟩:=exists_nonzero_coord hB0
    have heq:=congrFun (congrFun hh p) q
    change 0=a p*Matrix.vecMul b B q at heq
    exact mul_ne_zero hp hq heq.symm
  have hrank: (C*B).rank≤1:=by rw [hC,Matrix.vecMulVec_mul]; exact Matrix.rank_vecMulVec_le _ _
  rw [← hh,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hz)] at hrank
  omega

theorem normal_low_eval_column
    (U:Matrix (Fin 3) (Fin 3) K) (eta a:Fin 3→K) (ha:a≠0)
    (hr:U.rank≤1) (he:U.mulVec eta=a) :
    ∃ b:Fin 3→K,U=Matrix.vecMulVec a b := by
  classical
  obtain ⟨x,y,hxy⟩:=MMRank.exists_vecMulVec_of_rank_le_one U hr
  rw [← hxy,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at he
  have hdot:dotProduct y eta≠0:=by
    intro hz; rw [hz,zero_smul] at he; exact ha he.symm
  refine ⟨(dotProduct y eta)⁻¹ • y,?_⟩
  rw [← hxy,← he]
  ext p q
  simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [hdot]

#print axioms normal_stationary_support_low
#print axioms normal_low_eval_column
end M3Foundation
