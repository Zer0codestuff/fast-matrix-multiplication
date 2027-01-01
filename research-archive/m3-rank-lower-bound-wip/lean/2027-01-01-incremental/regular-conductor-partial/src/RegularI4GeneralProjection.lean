import RegularI4Q5Projection
import RegularStationRulingAssembly
/-! Native projected rank budget for four omitted labels, without any
fixed literal plane hypothesis. For the sole extra label each row in
ann(a) has its own literal quotient row. Choose two independent rows
whose extra-mask evaluations are nonzero; the two exact native
response copies require no shared inner direction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem independent_ann_rows_nonzero_at (a x:Fin 3→K) (ha:a≠0) (hx:x∉K∙a):
    ∃ p q:Fin 3→K,p≠0∧q∉K∙p∧dotProduct p a=0∧dotProduct q a=0∧dotProduct p x≠0∧dotProduct q x≠0:=by
  obtain ⟨p0,p,h00,h01,h10,h11⟩:=dual_probes_of_nonprop a x ha hx
  have hp:p≠0:=by intro he;rw [he,zero_dotProduct] at h11;exact zero_ne_one h11
  let E:=(dotLin a).ker
  have hE:Module.finrank K E=2:=dotLin_kernel_finrank_two a ha
  have hex:∃ q:Fin 3→K,q∈E∧q∉K∙p:=by
    by_contra! h
    have hd:=Submodule.finrank_mono (show E≤K∙p from h)
    rw [hE,finrank_span_singleton hp] at hd
    omega
  obtain ⟨q,hq,hqp⟩:=hex
  have hqa:dotProduct q a=0:=by rw [dotProduct_comm];exact hq
  by_cases hz:dotProduct q x=0
  · refine ⟨p,q+p,hp,?_,h10,?_,by rw [h11];exact one_ne_zero,?_⟩
    · intro he
      exact hqp ((Submodule.add_mem_iff_left (K∙p) (Submodule.mem_span_singleton_self p)).mp he)
    · rw [add_dotProduct,hqa,h10,zero_add]
    · rw [add_dotProduct,hz,h11,zero_add];exact one_ne_zero
  · exact ⟨p,q,hp,hqp,h10,hqa,by rw [h11];exact one_ne_zero,hz⟩

theorem I4_individual_quotient_rows
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (G:Finset I) (hG:Gᶜ.card=4)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta):
    ∃ p q r t:Fin 3→K,p≠0∧q∉K∙p∧dotProduct p a=0∧dotProduct q a=0∧dotProduct r eta≠0∧dotProduct t eta≠0∧
      (∀ i∉G,Matrix.vecMul p (T.U i)∈K∙r)∧(∀ i∉G,Matrix.vecMul q (T.U i)∈K∙t):=by
  obtain ⟨e,he0,heG,hcover,hExtra⟩:=I4_unique_extra_outside_station h eta a s ha hs G hG h3 hsub hcap
  let x:=(T.U e).mulVec eta
  have hx:x∉K∙a:=by
    intro hx
    have hh:=hcap a ha (insert e (activeSlice T (Matrix.vecMulVec a s))) (fun i hi=>by
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hx
      · exact station_eval_point_membership h eta a s ha hs h3 i hi)
    rw [Finset.card_insert_of_notMem he0,h3] at hh
    omega
  obtain ⟨p,q,hp,hqp,hpa,hqa,hpx,hqx⟩:=independent_ann_rows_nonzero_at a x ha hx
  let r:=Matrix.vecMul p (T.U e)
  let t:=Matrix.vecMul q (T.U e)
  have hr:dotProduct r eta≠0:=by change dotProduct (Matrix.vecMul p (T.U e)) eta≠0;rw [←Matrix.dotProduct_mulVec];exact hpx
  have ht:dotProduct t eta≠0:=by change dotProduct (Matrix.vecMul q (T.U e)) eta≠0;rw [←Matrix.dotProduct_mulVec];exact hqx
  have hOld(b:Fin 3→K)(hb:dotProduct b a=0)(i:I)(hi:i∉G):Matrix.vecMul b (T.U i)∈K∙Matrix.vecMul b (T.U e):=by
    by_cases hie:i=e
    · subst i;exact Submodule.mem_span_singleton_self _
    have hU:=rankOne_support3_bank h a s ha hs (by simp) h3
    obtain ⟨c,hc⟩:=pointBank_outer_exists a (T.U i) (hU ▸ activeU_mem T _ i (hcover i hi hie))
    rw [hc,Matrix.vecMul_vecMulVec,hb,zero_smul]
    exact Submodule.zero_mem _
  exact ⟨p,q,r,t,hp,hqp,hpa,hqa,hr,ht,hOld p hpa,hOld q hqa⟩

theorem I4_individual_projection_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (G:Finset I) (hG:Gᶜ.card=4) (hB:Function.Injective (partialBetaLin T G))
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wf wg:partialSecondConductor T eta G):
    Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))+
      2*Module.finrank K (partialSecondResponseSpace T eta G hB)≤
      Module.finrank K (partialSecondSpanMap T eta G).range:=by
  obtain ⟨p,q,r,t,hp,hqp,hpa,hqa,hr,ht,hrowP,hrowQ⟩:=I4_individual_quotient_rows h eta a s ha hs G hG h3 hsub hcap
  obtain ⟨x,y,hx0,hx1,hy0,hy1⟩:=dual_probes_of_nonprop p q hp hqp
  have hb:=response_projection_budget (partialSecondSpanMap T eta G).range (partialSecondResponseSpace T eta G hB)
    a p q x y hpa hqa (by rw [dotProduct_comm];exact hx0) (by rw [dotProduct_comm];exact hy0)
    (by rw [dotProduct_comm];exact hx1) (by rw [dotProduct_comm];exact hy1)
    (partial_response_full_outer_mem_of_one_quotient_row h eta G hB p r hr hrowP)
    (partial_response_full_outer_mem_of_one_quotient_row h eta G hB q t ht hrowQ)
  have hd:=projected_dyad_rank_le T eta G wf wg a
  omega

#print axioms I4_individual_projection_budget
end M3Atoms
