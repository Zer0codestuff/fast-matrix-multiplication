import BR09OriginalCheck0Pack
import BR09OriginalCheck1Pack
import BR09OriginalCheck2Pack
import BR09OriginalCheck3Pack
import BR09OriginalCheck4Pack
import BR09OriginalCheck5Pack


/- SOURCE R09OriginalFinal.lean -/
namespace M3Graph.R09
open M3MixedLaurent M3Native
set_option maxHeartbeats 0
theorem initialRows_all:initialRowsCheck (List.finRange 60)=true:=by
  apply List.all_eq_true.mpr
  intro i hi
  let Ls:List (List (Fin 60)):=[[0,1,2,3,4,5,6,7,8,9],[10,11,12,13,14,15,16,17,18,19],[20,21,22,23,24,25,26,27,28,29],[30,31,32,33,34,35,36,37,38,39],[40,41,42,43,44,45,46,47,48,49],[50,51,52,53,54,55,56,57,58,59]]
  have he:Ls.flatten=List.finRange 60:=by decide
  rw [←he] at hi
  obtain ⟨L,hL,hLi⟩:=List.mem_flatten.mp hi
  have hh:initialRowsCheck L=true:=by
    simp [Ls] at hL
    rcases hL with h0|h1|h2|h3|h4|h5
    · subst L
      exact initialRows0
    · subst L
      exact initialRows1
    · subst L
      exact initialRows2
    · subst L
      exact initialRows3
    · subst L
      exact initialRows4
    · subst L
      exact initialRows5
  exact List.all_eq_true.mp hh i hLi

variable {K:Type*} [Field K]
theorem initial_eval (x y:Fin 3→K):
    evalMat x y stage0=(residualKoszul (projectedTensor x y)).submatrix rowIndex colIndex:=by
  rw [←direct_eval]
  ext i j
  change eval x y (stage0 i j)=eval x y (direct i j)
  rw [←directCompact_eval x y i j]
  exact eqCheck_correct x y (List.all_eq_true.mp (List.all_eq_true.mp initialRows_all i (by simp)) j (by simp))

end M3Graph.R09
#print axioms M3Graph.R09.initial_eval
