import RegularI5ThinMomentSource
import RegularI5ExtraMoment
import RegularI5OldMomentLine
import RegularI5FixedQuotient
/-! Identifying the actual fixed R2 thin tester space with its common
inner line enables literal specialization of a nonzero all-old
moment. The resulting retained row map has literal rank one, with
no assertion that an arbitrary moving row is generic. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fixed_I5_inner_kernel_line
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (a k p theta:Fin 3→K)
    (ha:a≠0) (hk:k≠0) (hp:p∉K∙k) (hka:dotProduct k a=0) (hpa:dotProduct p a=0)
    (htheta:theta≠0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta p) i=0)
    (e f:I) (he:e∉G) (hf:f∉G)
    (hRowE:Matrix.vecMul p (T.U e)≠0) (hRowInd:Matrix.vecMul p (T.U f)∉K∙Matrix.vecMul p (T.U e)):
    stationInnerKernel T Gᶜ a=K∙theta:=by
  have ht:theta∈stationInnerKernel T Gᶜ a:=by
    intro i hi
    have hiG:=Finset.mem_compl.mp hi
    apply two_annihilator_ray_given k p a hk hp ha hka hpa
    · rw [Matrix.dotProduct_mulVec,hU i hiG,zero_dotProduct]
    · rw [Matrix.dotProduct_mulVec,←alpha_outer_eval]
      exact hA i hiG
  let r:=Matrix.vecMul p (T.U e)
  let s:=Matrix.vecMul p (T.U f)
  have hr:dotProduct r theta=0:=by rw [←alpha_outer_eval];exact hA e he
  have hs:dotProduct s theta=0:=by rw [←alpha_outer_eval];exact hA f hf
  apply le_antisymm
  · intro x hx
    apply two_annihilator_ray_given r s theta hRowE hRowInd htheta hr hs
    · obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hx e (Finset.mem_compl.mpr he))
      change dotProduct (Matrix.vecMul p (T.U e)) x=0
      rw [←Matrix.dotProduct_mulVec,←hc,dotProduct_smul,hpa,smul_zero]
    · obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hx f (Finset.mem_compl.mpr hf))
      change dotProduct (Matrix.vecMul p (T.U f)) x=0
      rw [←Matrix.dotProduct_mulVec,←hc,dotProduct_smul,hpa,smul_zero]
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ht

theorem stationThinTester_eq_outer
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (O:Finset I) (a theta:Fin 3→K)
    (ht:theta≠0) (hK:stationInnerKernel T O a=K∙theta) (A:Matrix (Fin 3) (Fin 3) K):
    A∈stationThinTester T O a↔∃ v:(dotLin a).ker,A=Matrix.vecMulVec theta v.val:=by
  constructor
  · intro hA
    have hc:A∈pointBank theta:=by have hc:=hA.1;rw [hK] at hc;exact hc
    obtain ⟨v,hv⟩:=pointBank_outer_exists theta A hc
    have hh:A.mulVec a=0:=hA.2
    rw [hv,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hh
    have hz:dotProduct v a=0:=(smul_eq_zero.mp hh).resolve_right ht
    exact ⟨⟨v,by apply LinearMap.mem_ker.mpr;change dotProduct a v=0;rw [dotProduct_comm];exact hz⟩,hv⟩
  · rintro ⟨v,rfl⟩
    refine ⟨?_,?_⟩
    · change Matrix.vecMulVec theta v.val∈columnBank (stationInnerKernel T O a)
      rw [hK]
      intro j
      refine Submodule.mem_span_singleton.mpr ⟨v.val j,?_⟩
      funext i
      simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    · change (Matrix.vecMulVec theta v.val).mulVec a=0
      rw [Matrix.vecMulVec_mulVec,show dotProduct v.val a=0 by rw [dotProduct_comm];exact v.property,op_smul_eq_smul,zero_smul]

open Classical in
theorem old_moment_nonzero_literal_row_rank_one
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k theta u:Fin 3→K)
    (hu:u≠0) (htheta:theta≠0) (G:Finset I)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ w:(dotLin a).ker,∀ i:G,T.maskLin eta u i.val*T.alpha (Matrix.vecMulVec theta w.val) i.val=
      T.maskLin eta k i.val*T.maskLin eta (L w) i.val)
    (hLine:L.range≤K∙u) (hL0:L≠0)
    (hK:stationInnerKernel T Gᶜ a=K∙theta) (hGen:FixedI5MomentGeneric T eta a k Gᶜ):
    let H:=G.filter (fun i=>T.maskLin eta u i≠0)
    (retainedRowProbe T H k).range≤K∙retainedRowProbe T H k eta:=by
  classical
  let H:=G.filter (fun i=>T.maskLin eta u i≠0)
  let P:=retainedRowProbe T H k
  let D:=stationThinMomentBank T Gᶜ H a
  have hCoeff(w:(dotLin a).ker):∃ c:K,L w=c•u:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hLine ⟨w,rfl⟩)
    exact ⟨c,hc.symm⟩
  have he(w:(dotLin a).ker)(c:K)(hc:L w=c•u):
      retainedAlphaFull T H (Matrix.vecMulVec theta w.val)=c•P eta:=by
    funext i
    rw [retainedAlphaFull_apply]
    by_cases hi:i∈H
    · rw [if_pos hi]
      obtain ⟨hiG,hn⟩:=Finset.mem_filter.mp hi
      have hh:=hL w ⟨i,hiG⟩
      rw [hc,map_smul,Pi.smul_apply,smul_eq_mul] at hh
      change T.alpha (Matrix.vecMulVec theta w.val) i=c*(if i∈H then dotProduct k ((T.U i).mulVec eta) else 0)
      rw [if_pos hi,←T.maskLin_dot]
      apply mul_left_cancel₀ hn
      linear_combination hh
    · rw [if_neg hi]
      change 0=c*(if i∈H then _ else 0)
      rw [if_neg hi,mul_zero]
  have hD:D≤K∙P eta:=by
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨w,rfl⟩:=(stationThinTester_eq_outer T Gᶜ a theta htheta hK A).mp hA
    obtain ⟨c,hc⟩:=hCoeff w
    rw [he w c hc]
    exact (K∙P eta).smul_mem _ (Submodule.mem_span_singleton_self _)
  have hNonzero:∃ w:(dotLin a).ker,L w≠0:=by
    by_contra! h
    apply hL0
    apply LinearMap.ext
    intro x
    exact h x
  obtain ⟨w,hw⟩:=hNonzero
  obtain ⟨c,hc⟩:=hCoeff w
  have hc0:c≠0:=fun hz=>hw (by rw [hc,hz,zero_smul])
  have hMem:c•P eta∈D:=by
    rw [←he w c hc]
    exact ⟨Matrix.vecMulVec theta w.val,(stationThinTester_eq_outer T Gᶜ a theta htheta hK _).mpr ⟨w,rfl⟩,rfl⟩
  have hP:P eta∈D:=by
    have hh:=D.smul_mem c⁻¹ hMem
    rwa [smul_smul,inv_mul_cancel₀ hc0,one_smul] at hh
  exact (hGen H hP).trans hD

theorem literal_retained_row_rank_one_factors
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta k:Fin 3→K) (H:Finset I) (hH:H.Nonempty)
    (hm:∀ i∈H,T.maskLin eta k i≠0)
    (hRank:(retainedRowProbe T H k).range≤K∙retainedRowProbe T H k eta):
    ∃ r:Fin 3→K,r≠0∧∀ i∈H,Matrix.vecMul k (T.U i)∈K∙r:=by
  classical
  obtain ⟨i0,hi0⟩:=hH
  let r:=Matrix.vecMul k (T.U i0)
  have hr0:r≠0:=by
    intro he
    apply hm i0 hi0
    rw [T.maskLin_dot,Matrix.dotProduct_mulVec,show Matrix.vecMul k (T.U i0)=r from rfl,he,zero_dotProduct]
  refine ⟨r,hr0,fun i hi=>?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨T.maskLin eta k i/T.maskLin eta k i0,?_⟩
  funext q
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hRank ⟨unitVec q,rfl⟩)
  have hh(j:I)(hj:j∈H):c*T.maskLin eta k j=Matrix.vecMul k (T.U j) q:=by
    have hh:=congrFun hc j
    change c*(if j∈H then dotProduct k ((T.U j).mulVec eta) else 0)=
      (if j∈H then dotProduct k ((T.U j).mulVec (unitVec q)) else 0) at hh
    rw [if_pos hj,if_pos hj,←T.maskLin_dot,Matrix.dotProduct_mulVec] at hh
    simpa [unitVec,dotProduct_single_one] using hh
  have h0:=hh i0 hi0
  have h1:=hh i hi
  change T.maskLin eta k i/T.maskLin eta k i0*(Matrix.vecMul k (T.U i0)) q=Matrix.vecMul k (T.U i) q
  rw [←h0,←h1]
  field_simp [hm i0 hi0]

#print axioms fixed_I5_inner_kernel_line
#print axioms stationThinTester_eq_outer
#print axioms old_moment_nonzero_literal_row_rank_one
#print axioms literal_retained_row_rank_one_factors
end M3Atoms
