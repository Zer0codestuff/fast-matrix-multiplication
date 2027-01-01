import BR09OldPrepackBlocksPack


/- SOURCE R09OldPrepackSubblocks.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open M3Graph.R09Loc.Fast

/-- A bounded 10-column checker can itself be divided into smaller exact
column sets without changing its proposition. Exact flatten coverage is
required; no unverified cell can be omitted. -/
theorem prepackBlock_from_subblocks (A50:LMat 3 3 10) (E:LMat 3 3 60)
    (AP EP:OldPMat) (TP:Fin 60→OldPTrace) (i:Fin 60) (L:List (Fin 60))
    (subblocks:List (List (Fin 60)))
    (hcover:subblocks.flatten=L)
    (hsub:∀B∈subblocks,prepackDAGBlock A50 E AP EP TP i B=true):
    prepackDAGBlock A50 E AP EP TP i L=true:=by
  unfold prepackDAGBlock
  apply List.all_eq_true.mpr
  intro j hj
  have hj':j∈subblocks.flatten:=by rw [hcover];exact hj
  obtain ⟨B,hB,hjB⟩:=List.mem_flatten.mp hj'
  exact List.all_eq_true.mp (hsub B hB) j hjB
end M3Graph.R09
#print axioms M3Graph.R09.prepackBlock_from_subblocks
