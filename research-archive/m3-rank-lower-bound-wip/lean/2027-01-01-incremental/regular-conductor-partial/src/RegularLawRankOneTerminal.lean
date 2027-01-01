import RegularLawRankTerminal
import GenericDyadGroups
import LiteralLineCapacity
/-! Proportional m,n cases and the literal three-label common evaluation
ray. Native six-direction row tests or a single remaining label give
contradictions without a near-conic twenty-point theorem. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem retainedRowProbe_eval_zero (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I) (r x:Fin 3→K)
    (hz:retainedRowProbe T H r x=0):∀ i∈H,T.alpha (Matrix.vecMulVec x r) i=0:=by
  intro i hi
  have hh:=congrFun hz i
  change (if i∈H then dotProduct r ((T.U i).mulVec x) else 0)=0 at hh
  rw [if_pos hi,Matrix.dotProduct_mulVec] at hh
  rw [alpha_outer_eval]
  exact hh

theorem rank_one_row_probe_native_six
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (H J0:Finset I) (hcard:(H∪J0)ᶜ.card≤4) (r:Fin 3→K) (hr:r≠0)
    (hOld:∀ i∈J0,Matrix.vecMul r (T.U i)=0)
    (hQ:Module.finrank K (retainedRowProbe T H r).range≤1):False:=by
  let Q:=retainedRowProbe T H r
  let E:=Q.ker.map (outerRightLin r)
  have hd:=Q.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  change Module.finrank K (retainedRowProbe T H r).range+Module.finrank K Q.ker=3 at hd
  have hdim:2≤Module.finrank K Q.ker:=by omega
  let G:=(H∪J0)ᶜ
  have hE:supported T.rotate G E:=by
    intro C hC i hi
    obtain ⟨x,hx,rfl⟩:=hC
    have hx0:Q x=0:=hx
    have hi0:i∈H∪J0:=by by_contra hn;exact hi (Finset.mem_compl.mpr hn)
    change T.alpha (Matrix.vecMulVec x r) i=0
    rcases Finset.mem_union.mp hi0 with hi|hi
    · exact retainedRowProbe_eval_zero T H r x hx0 i hi
    · rw [alpha_outer_eval,hOld i hi,zero_dotProduct]
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr
  have hle:Q.ker≤colAggregate E:=by
    intro x hx
    let C:Matrix (Fin 3) (Fin 3) K:=Matrix.vecMulVec ((r j)⁻¹•x) r
    have hC:C∈E:=⟨(r j)⁻¹•x,Submodule.smul_mem _ _ hx,rfl⟩
    apply Submodule.subset_span
    refine ⟨C,hC,j,?_⟩
    funext p
    change x p=(r j)⁻¹*x p*r j
    field_simp [hj]
  have hmass:=native_col_mass_partial G E (nativeThirdExact_of_exact h.rotate E) hE
  rw [Fintype.card_fin] at hmass
  have hh:=Submodule.finrank_mono hle
  change G.card≤4 at hcard
  omega

theorem proportional_mn_nonzero_t_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (H J0:Finset I) (hcard:(H∪J0)ᶜ.card≤4)
    (eta k r v:Fin 3→K) (hr:r≠0) (hOld:∀ i∈J0,Matrix.vecMul r (T.U i)=0)
    (hgen:PairQuotientGeneric eta (retainedRowProbe T H k) (retainedRowProbe T H r) (retainedRowProbe T H k v))
    (ht:retainedRowProbe T H k v≠0)
    (he:∃ c:K,retainedRowProbe T H k v=c•retainedRowProbe T H r eta):False:=by
  let P:=retainedRowProbe T H k
  let Q:=retainedRowProbe T H r
  let t:=P v
  obtain ⟨c,hc⟩:=he
  have hc0:c≠0:=by intro hz;apply ht;rw [hc,hz,zero_smul]
  have hQe:Q eta∈K∙t:=by
    refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
    change c⁻¹•P v=Q eta
    rw [hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]
  have hQ:Q.range≤K∙t:=by rintro _ ⟨x,rfl⟩;exact hgen.2.1 hQe x
  have hd:=Submodule.finrank_mono hQ
  rw [finrank_span_singleton ht] at hd
  exact rank_one_row_probe_native_six h H J0 hcard r hr hOld hd

theorem generic_eval_three_literal_point
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (eta a:Fin 3→K) (ha:a≠0) (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hn:∀ i,(T.U i).mulVec eta≠0)
    (J:Finset I) (hJ:J.card=3) (hEval:∀ i∈J,(T.U i).mulVec eta∈K∙a):∀ i∈J,T.U i∈pointBank a:=by
  classical
  let group:I→Option (Fin 1):=fun i=>if i∈J then some (0:Fin 1) else none
  have hGroup:M3Integration.groupLabels group (0:Fin 1)=J:=by ext i; simp [M3Integration.groupLabels,group]
  have hgrp:∀ j:Fin 1,∀ i∈M3Integration.groupLabels group j,∃ c:K,c≠0∧(T.U i).mulVec eta=c•a:=by
    intro j i hi'
    fin_cases j
    change i∈groupLabels group (0:Fin 1) at hi'
    rw [hGroup] at hi'
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hEval i hi')
    exact ⟨c,fun hz=>hn i (by rw [←hc,hz,zero_smul]),hc.symm⟩
  rcases generic_group_low_high T eta hdir group (fun _=>a) (fun _=>ha) hn hgrp (0:Fin 1) with hLow|hHigh
  · intro i hmem
    apply hLow i
    rwa [hGroup]
  · obtain ⟨U,d,hd,hU⟩:=hHigh
    have hSpan:labelSpan (K:=K) T.U J≤K∙U:=by
      apply Submodule.span_le.mpr
      rintro M ⟨i,rfl⟩
      have hh:=hd i.val (by rw [hGroup];exact i.property)
      exact Submodule.mem_span_singleton.mpr ⟨d i.val,hh.symm⟩
    have hDim:Module.finrank K (labelSpan (K:=K) T.U J)≤1:=(Submodule.finrank_mono hSpan).trans ((finrank_span_le_card _).trans (by simp))
    have hh:=literalLineCapacity_U h hi J hDim
    omega

#print axioms generic_eval_three_literal_point
#print axioms proportional_mn_nonzero_t_impossible
end M3Atoms
