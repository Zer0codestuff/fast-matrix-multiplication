import BR09CaseCorePack
import BR09DihedProof0Pack
import BR09DihedProof1Pack
import BR09DihedProof2Pack
import BR09DihedProof3Pack
import BR09DihedProof4Pack
import BR09CanonicalRotatePack


/- SOURCE R09SymmetryRankTransport.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3Graph.R09
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem canon_rotate (p q r u v w:K) (h:CanonRankNine p q r u v w):
    CanonRankNine q r p w u v:=by
  let x:Fin 6→K:=![p,q,r,u,v,w]
  have hr:=rankNine_rotate x canonicalBase 1 h
  have he:evalTensor x (rotatedTensor canonicalBase 1)=evalTensor ![q,r,p,w,u,v] canonicalBase:=by
    funext a b c
    have hh:=eqCheck_correct (nilBase (K:=K)) x (cyclicCheck_all a b c)
    change evalP x (rotatedTensor canonicalBase 1 a b c)=evalP x (substitute cycleVars (canonicalBase a b c)) at hh
    rw [substitute_eval] at hh
    have hv:(fun i=>evalP x (cycleVars i))=(![q,r,p,w,u,v]:Fin 6→K):=by
      funext i;fin_cases i <;>simp [cycleVars,x]
    simpa [evalTensor,hv] using hh
  change RankNine (evalTensor ![q,r,p,w,u,v] canonicalBase)
  rw [←he]
  exact hr

theorem rankNine_swap (f:Tensor3 K) (h:RankNine f):RankNine (fun a b c=>f b a c):=by
  obtain ⟨U,V,W,h⟩:=h
  exact ⟨V,U,W,fun a b c=>by simpa [mul_comm,mul_left_comm,mul_assoc] using h b a c⟩

theorem canon_dihedral (p q r u v w:K) (hp:p≠0) (hq:q≠0) (hr:r≠0) (h:CanonRankNine p q r u v w):
    CanonRankNine r q p (1-q-u) (1-r-w) (1-p-v):=by
  let x:Fin 3→K:=![p,q,r]
  let y:Fin 3→K:=![u,v,w]
  have hx:∀i,x i≠0:=by intro i;fin_cases i <;>simp [x,hp,hq,hr]
  have hid:(fun i=>eval x y (idMixedVars i))=(![p,q,r,u,v,w]:Fin 6→K):=by
    funext i;fin_cases i <;>simp [idMixedVars,eval_mixedBaseVar,eval_mixedShearVar,x,y]
  have hv:(fun i=>eval x y (dihedMixedVars i))=(![r,q,p,1-q-u,1-r-w,1-p-v]:Fin 6→K):=by
    funext i;fin_cases i <;>simp [dihedMixedVars,eval_mixedBaseVar,eval_mixedShearVar,x,y]
  have h0:RankNine (mixedEvalTensor x y dihedStage0):=by
    have he:mixedEvalTensor x y dihedStage0=fun a b c=>evalTensor ![p,q,r,u,v,w] canonicalBase b a c:=by
      funext a b c
      have hh:=eqCheck_correct x y (dihedCheck0_all a b c)
      rw [mixedSubstitute_eval x y hx,hid] at hh
      exact hh
    exact he.symm ▸ rankNine_swap _ h
  have h1:RankNine (mixedEvalTensor x y dihedStage1):=by
    have he:mixedEvalTensor x y dihedStage1=mixedEvalTensor x y (mixedFirstMap dihedMap0 dihedStage0):=by
      funext a b c; exact eqCheck_correct x y (dihedCheck1_all a b c)
    rw [mixedFirstMap_eval x y hx] at he
    exact he.symm ▸ rankNine_firstMap _ _ h0
  have h2:RankNine (mixedEvalTensor x y dihedStage2):=by
    have he:mixedEvalTensor x y dihedStage2=mixedEvalTensor x y (mixedSecondMap dihedMap1 dihedStage1):=by
      funext a b c; exact eqCheck_correct x y (dihedCheck2_all a b c)
    rw [mixedSecondMap_eval x y hx] at he
    exact he.symm ▸ rankNine_secondMap _ _ h1
  have h3:RankNine (mixedEvalTensor x y dihedStage3):=by
    have he:mixedEvalTensor x y dihedStage3=mixedEvalTensor x y (mixedThirdMap dihedMap2 dihedStage2):=by
      funext a b c; exact eqCheck_correct x y (dihedCheck3_all a b c)
    rw [mixedThirdMap_eval x y hx] at he
    exact he.symm ▸ rankNine_thirdMap _ _ h2
  have he:mixedEvalTensor x y dihedStage3=evalTensor ![r,q,p,1-q-u,1-r-w,1-p-v] canonicalBase:=by
    funext a b c
    have hh:=eqCheck_correct x y (dihedCheck4_all a b c)
    rw [mixedSubstitute_eval x y hx,hv] at hh
    exact hh
  change RankNine (evalTensor ![r,q,p,1-q-u,1-r-w,1-p-v] canonicalBase)
  rw [←he]
  exact h3

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.canon_rotate
#print axioms M3Graph.R09Loc.canon_dihedral
