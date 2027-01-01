import RegularI5RankOneEvalTerminal
import RegularI5ExtraMomentTerminal
import RegularI5ProjectedProbeNonzero
/-! Full semisimple fixed R2 q5 projected rank profile. A rank-one
station evaluation is impossible, so the two native row-direction
copies saturate the available geometric bank. For f(theta) nonzero
the rank is seven and its literal projection is injective; for
f(theta)=0 the rank is six after the new-moment obstruction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_I5_R2_q5_rank_profile
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (R:FixedI5R2Q5Source c 2) (hOrig:R.low.wg=restrictedSecondWord T eta (regularOutside T eta (unitVec 2)) z)
    (heta:eta≠0) (hI:Fintype.card I=21) (he:Module.finrank K (T.conductorE eta)=4)
    (ht:Module.finrank K (T.secondZ eta)=1) (hz:z.val≠0)
    (u0:Fin 3→K) (hn:∀ i,T.maskLin eta u0 i=1)
    (hPair:StationPairProbeGeneric T eta R.a (unitVec 2))
    (hGen:FixedI5MomentGeneric T eta R.a (unitVec 2) (regularOutside T eta (unitVec 2))ᶜ)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta):
    let G:=regularOutside T eta (unitVec 2)
    let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes R.low.wf R.low.wg)
    let R2:=((pairDropRows semiAxes).comp (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta)).range
    Module.finrank K (L.map (projectedPairEval R.a))=2∧
    ((dotProduct c.f R.theta=0∧Module.finrank K L=6∧Module.finrank K R2=1)∨
      (dotProduct c.f R.theta≠0∧Module.finrank K L=7∧Module.finrank K R2=2)):=by
  let G:=regularOutside T eta (unitVec 2)
  let k:=unitVec (K:=K) 2
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes R.low.wf R.low.wg)
  let R1:=(partialSecondResponseSpace T eta G R.low.hB).map (projectedResponsePair semiAxes R.low.wf R.low.wg)
  let R2:=((pairDropRows semiAxes).comp (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta)).range
  have hk:k≠0:=unitVec_nonzero 2
  have hAxes:∀ j:Fin 2,semiAxes j≠2:=by intro j;fin_cases j <;>decide
  have hCov:∀ j:Fin 3,j=2∨∃ i:Fin 2,semiAxes i=j:=by intro j;fin_cases j;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl
  have hR1:Module.finrank K R1=3:=c.projected_response_rank_exact_three G R.low.hB semiAxes 2 hCov hAxes R.low.wf R.low.wg
    R.low.hf R.low.hg R.low.hframe R.hl
  have hP:=fixed_I5_projected_rank_budget h eta R.a k R.p R.theta hk R.hp R.hka R.hpa G R.low.hB semiAxes
    R.low.wf R.low.wg R.hU R.hA
  have hBudget0:Module.finrank K (L.map (projectedPairEval R.a))+Module.finrank K R1+Module.finrank K R2≤Module.finrank K L:=hP
  have hL7:Module.finrank K L≤7:=c.projected_I5_bank_rank_le_seven G R.hg R.low.hB semiAxes k hk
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
      obtain ⟨rel,hu,hv⟩:=c.semi_selected_common_row_relation heta he G R.low.hB R.low.hmask0 R.low.wf R.low.hf R.low.hzero R.low.hInj R.hq
      have hframe:=R.low.hframe
      have hf:=R.low.hf
      have hg:=R.low.hg
      rw [hOrig] at hframe hg
      have hSix:=c.semi_I5_fzero_projected_rank_le_six heta hI R.a R.p R.theta R.ha R.hp R.hpa R.hka R.htheta hF hG
        G R.hg R.low.hB R.low.wf (restrictedSecondWord T eta G z) rel hf hg hframe R.low.hzero R.hU R.hA
        R.extras.e R.extras.f R.extras.heG R.extras.hfG R.hRowE R.hRowInd R.low.hmask R.low.hmask0 R.low.hM R.hcap R.hplane hdir hGen
      have hNZ:=c.fzero_projected_probe_nonzero heta G R.low.hB semiAxes 2 hAxes R.low.wf R.low.wg R.low.hf R.low.hg hR1 R.theta hF hG
      refine ⟨hF,?_,hNZ⟩
      change Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes R.low.wf R.low.wg))≤6
      rwa [hOrig]
    · right
      have hRank:=c.semi_true_projected_probe_rank_two G R.low.hB R.low.wf R.theta hF
      refine ⟨hF,hL7,?_⟩
      change 2≤Module.finrank K ((pairDropRows semiAxes).comp (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta)).range
      rwa [hOrig]
  have hBudget:Module.finrank K L≤Module.finrank K R1+Module.finrank K R2+2:=by rcases hCase with h|h <;>omega
  have hEval:2≤Module.finrank K (L.map (projectedPairEval R.a)):=by
    by_contra! hBad
    exact c.semi_I5_rank_one_eval_impossible R hOrig heta hI he ht hz u0 hn hPair (by change Module.finrank K (L.map (projectedPairEval R.a))≤1;omega) hBudget
  have hEval2:Module.finrank K (L.map (projectedPairEval R.a))=2:=by rcases hCase with h|h <;>omega
  change Module.finrank K (L.map (projectedPairEval R.a))=2∧
    ((dotProduct c.f R.theta=0∧Module.finrank K L=6∧Module.finrank K R2=1)∨
      (dotProduct c.f R.theta≠0∧Module.finrank K L=7∧Module.finrank K R2=2))
  refine ⟨hEval2,?_⟩
  rcases hCase with h|h
  · exact Or.inl ⟨h.1,by omega,by omega⟩
  · exact Or.inr ⟨h.1,by omega,by omega⟩

#print axioms RegularResponseRows.semi_I5_R2_q5_rank_profile
end M3Atoms
