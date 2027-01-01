import RegularI5PureSevenConnector
import RegularI5SemiRankProfile
/-! Genuine fixed I5 R2 q5 semisimple f(theta)=0 closure, both
projected normal ranks, including the corrected unique-inactive
branch. All geometric generic hypotheses are those on the fixed
normalized source. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_I5_R2_q5_fzero_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (R:FixedI5R2Q5Source c 2)
    (hOrig:R.low.wg=restrictedSecondWord T eta (regularOutside T eta (unitVec 2)) z)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (ht:Module.finrank K (T.secondZ eta)=1) (hz:z.val≠0)
    (u0:Fin 3→K) (hn:∀ i,T.maskLin eta u0 i=1)
    (hPair:StationPairProbeGeneric T eta R.a (unitVec 2))
    (hGen:FixedI5MomentGeneric T eta R.a (unitVec 2) (regularOutside T eta (unitVec 2))ᶜ)
    (hEvalGen:RegularEvalMax T eta)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta)
    (hF:dotProduct c.f R.theta=0):False:=by
  let G:=regularOutside T eta (unitVec 2)
  have hNZ:=normalized_eval_nonzero T eta u0 hn
  obtain ⟨hRank,hCases⟩:=c.semi_I5_R2_q5_rank_profile R hOrig heta hi he ht hz u0 hn hPair hGen hdir
  obtain ⟨_,hL,hR2⟩:=hCases.resolve_right (fun hh=>hh.1 hF)
  obtain ⟨rel,hu,hv⟩:∃ rel:RegularCommonRowRelation T eta G R.low.hB R.low.wf R.low.wg c.f,rel.u 2=0∧rel.v 2=0:=by
    rw [hOrig]
    exact c.semi_selected_common_row_relation heta he G R.low.hB R.low.hmask0 R.low.wf R.low.hf R.low.hzero R.low.hInj R.hq
  obtain ⟨P⟩:=c.semi_fzero_pure_frame_profile R hOrig hm hi.le hAtoms heta rel hF hRank hL (by omega)
  have hSup:=c.semi_fzero_rank_one_support_in_zero_set R hOrig hi heta he hGen hEvalGen hdir hNZ rel hu P hF hL (by omega)
  exact c.semi_fzero_pure_seven_impossible R hm hi.le hAtoms heta rel P hF hSup

#print axioms RegularResponseRows.semi_I5_R2_q5_fzero_impossible
end M3Atoms
