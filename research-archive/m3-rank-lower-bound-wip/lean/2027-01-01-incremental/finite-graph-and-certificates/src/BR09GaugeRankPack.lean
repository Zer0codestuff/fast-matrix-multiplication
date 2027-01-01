import BR09PolyCorePack
import BR09OldGaugeProof0Pack
import BR09OldGaugeProof1Pack
import BR09OldGaugeProof2Pack
import BR09OldGaugeProof3Pack


/- SOURCE R09GaugeRankTransport.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3Graph.R09
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem oldGauge_rankNine (x y:Fin 3→K) (hx:∀i,x i≠0)
    (h:RankNine (evalTensor (fun i=>eval x y (oldGaugeVar i)) canonicalBase)):
    RankNine (mixedEvalTensor x y original):=by
  have h0:RankNine (mixedEvalTensor x y oldGaugeStage0):=by
    have he:mixedEvalTensor x y oldGaugeStage0=mixedEvalTensor x y canonicalAtOld:=by
      funext a b c;exact eqCheck_correct x y (oldGaugeCheck0_all a b c)
    rw [canonicalAtOld_eval x y hx] at he
    exact he.symm ▸ h
  have h1:RankNine (mixedEvalTensor x y oldGaugeStage1):=by
    have he:mixedEvalTensor x y oldGaugeStage1=mixedEvalTensor x y (mixedFirstMap oldGaugeMap0 oldGaugeStage0):=by
      funext a b c;exact eqCheck_correct x y (oldGaugeCheck1_all a b c)
    rw [mixedFirstMap_eval x y hx] at he
    exact he.symm ▸ rankNine_firstMap _ _ h0
  have h2:RankNine (mixedEvalTensor x y oldGaugeStage2):=by
    have he:mixedEvalTensor x y oldGaugeStage2=mixedEvalTensor x y (mixedSecondMap oldGaugeMap1 oldGaugeStage1):=by
      funext a b c;exact eqCheck_correct x y (oldGaugeCheck2_all a b c)
    rw [mixedSecondMap_eval x y hx] at he
    exact he.symm ▸ rankNine_secondMap _ _ h1
  have he:mixedEvalTensor x y original=mixedEvalTensor x y (mixedThirdMap oldGaugeMap2 oldGaugeStage2):=by
    funext a b c;exact eqCheck_correct x y (oldGaugeCheck3_all a b c)
  rw [mixedThirdMap_eval x y hx] at he
  exact he.symm ▸ rankNine_thirdMap _ _ h2
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.oldGauge_rankNine
