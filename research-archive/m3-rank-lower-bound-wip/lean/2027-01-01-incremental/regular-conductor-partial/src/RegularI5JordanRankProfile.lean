import RegularI5JordanRankOneEval
import RegularI5JordanMomentTerminal
import RegularI5ProjectedProbeNonzero
/-! Full Jordan fixed R2 q5 projected rank profile. A rank-one
station evaluation is impossible, so the two native row-direction
copies saturate the available geometric bank. For f(theta) nonzero
the rank is seven and its literal projection is injective; for
f(theta)=0 the rank is six after the new-moment obstruction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.jordan_I5_R2_q5_rank_profile
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (R:FixedI5R2Q5Source c 0) (hOrig:R.low.wf=restrictedSecondWord T eta (regularOutside T eta (unitVec 0)) z)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4):
    let G:=regularOutside T eta (unitVec 0)
    let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes R.low.wf R.low.wg)
    let R2:=((pairDropRows jordanAxes).comp (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta)).range
    Module.finrank K (L.map (projectedPairEval R.a))=2∧
    ((dotProduct c.f R.theta=0∧Module.finrank K L=6∧Module.finrank K R2=1)∨
      (dotProduct c.f R.theta≠0∧Module.finrank K L=7∧Module.finrank K R2=2)):=by
  let G:=regularOutside T eta (unitVec 0)
  let k:=unitVec (K:=K) 0
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes R.low.wf R.low.wg)
  let R1:=(partialSecondResponseSpace T eta G R.low.hB).map (projectedResponsePair jordanAxes R.low.wf R.low.wg)
  let R2:=((pairDropRows jordanAxes).comp (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta)).range
  have hk:k≠0:=unitVec_nonzero 0
  have hAxes:∀ j:Fin 2,jordanAxes j≠0:=by intro j;fin_cases j <;>decide
  have hCov:∀ j:Fin 3,j=0∨∃ i:Fin 2,jordanAxes i=j:=by intro j;fin_cases j;exact Or.inl rfl;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩
  have hR1:Module.finrank K R1=3:=c.projected_response_rank_exact_three G R.low.hB jordanAxes 0 hCov hAxes R.low.wf R.low.wg
    R.low.hf R.low.hg R.low.hframe R.hl
  have hP:=fixed_I5_projected_rank_budget h eta R.a k R.p R.theta hk R.hp R.hka R.hpa G R.low.hB jordanAxes
    R.low.wf R.low.wg R.hU R.hA
  have hBudget0:Module.finrank K (L.map (projectedPairEval R.a))+Module.finrank K R1+Module.finrank K R2≤Module.finrank K L:=hP
  have hL7:Module.finrank K L≤7:=c.projected_I5_bank_rank_le_seven G R.hg R.low.hB jordanAxes k hk
    (by intro j;simp [k,unitVec,Pi.single_apply,hAxes j]) R.low.wf R.low.wg R.low.hf R.low.hg R.low.hV R.low.hmask
  have hCase:(dotProduct c.f R.theta=0∧Module.finrank K L≤6∧1≤Module.finrank K R2)∨
      (dotProduct c.f R.theta≠0∧Module.finrank K L≤7∧2≤Module.finrank K R2):=by
    by_cases hF:dotProduct c.f R.theta=0
    · left
      have hG:dotProduct c.g R.theta≠0:=by
        intro hg
        apply R.htheta
        rw [←c.project_ker heta]
        apply LinearMap.mem_ker.mpr
        funext j
        fin_cases j
        · exact hF
        · exact hg
      obtain ⟨rel,hu,hv⟩:=c.jordan_selected_common_row_relation heta he G R.low.hB R.low.hmask0 R.low.wg R.low.hg R.low.hzero R.low.hInj R.hq
      have hframe:=R.low.hframe
      rw [hOrig] at hframe
      have hSix:=c.jordan_I5_fzero_projected_rank_le_six R.a R.p R.theta R.ha R.hp R.hpa R.hka hF hG
        G R.hg R.low.hB R.low.wg rel hu hv R.low.hg hframe R.low.hzero R.hU R.hA R.low.hmask R.low.hM
      have hNZ:=c.fzero_projected_probe_nonzero heta G R.low.hB jordanAxes 0 hAxes R.low.wf R.low.wg R.low.hf R.low.hg hR1 R.theta hF hG
      refine ⟨hF,?_,hNZ⟩
      change Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes R.low.wf R.low.wg))≤6
      rwa [hOrig]
    · right
      have hRank:=c.jordan_true_projected_probe_rank_two G R.low.hB R.low.wg R.theta hF
      refine ⟨hF,hL7,?_⟩
      change 2≤Module.finrank K ((pairDropRows jordanAxes).comp (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta)).range
      rwa [hOrig]
  have hBudget:Module.finrank K L≤Module.finrank K R1+Module.finrank K R2+2:=by rcases hCase with h|h <;>omega
  have hEval:2≤Module.finrank K (L.map (projectedPairEval R.a)):=by
    by_contra! hBad
    exact c.jordan_I5_rank_one_eval_impossible R hOrig heta he (by change Module.finrank K (L.map (projectedPairEval R.a))≤1;omega)
  have hEval2:Module.finrank K (L.map (projectedPairEval R.a))=2:=by rcases hCase with h|h <;>omega
  change Module.finrank K (L.map (projectedPairEval R.a))=2∧
    ((dotProduct c.f R.theta=0∧Module.finrank K L=6∧Module.finrank K R2=1)∨
      (dotProduct c.f R.theta≠0∧Module.finrank K L=7∧Module.finrank K R2=2))
  refine ⟨hEval2,?_⟩
  rcases hCase with h|h
  · exact Or.inl ⟨h.1,by omega,by omega⟩
  · exact Or.inr ⟨h.1,by omega,by omega⟩

#print axioms RegularResponseRows.jordan_I5_R2_q5_rank_profile
end M3Atoms
