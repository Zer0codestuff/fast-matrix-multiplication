import BR09OldPrepackCorePack


/- SOURCE R09OldPrepackBlocks.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open M3Graph.R09Loc.Fast

/-- Bounded-cell certificates are a fallback if a full row exceeds the
kernel interpreter's memory limit. This lemma reassembles every checked
cell and the exact trace order; missing columns cannot pass. -/
def prepackDAGBlock (A50:LMat 3 3 10) (E:LMat 3 3 60)
    (AP EP:OldPMat) (TP:Fin 60→OldPTrace) (i:Fin 60) (L:List (Fin 60)):Bool:=
  L.all fun j=>
    fastEq (prepackTraceEntry (prepackSource AP EP i) j (TP i))
      (mergeMul prepackMon8 (EP i j)) && oldDAGTargetCellG A50 E i j
theorem prepackDAG_from_blocks (A50:LMat 3 3 10) (E:LMat 3 3 60)
    (tr:Fin 60→TraceRow 3 3 60) (AP EP:OldPMat) (TP:Fin 60→OldPTrace) (i:Fin 60)
    (blocks:List (List (Fin 60)))
    (horder:((tr i).all fun t=>t.1 ≤ i)=true)
    (htrace:prepackTrace (tr i) (TP i)=true)
    (hcover:blocks.flatten=List.finRange 60)
    (hblocks:∀L∈blocks,prepackDAGBlock A50 E AP EP TP i L=true):
    prepackDAGCheck A50 E tr AP EP TP i=true:=by
  have hc (j:Fin 60):
      fastEq (prepackTraceEntry (prepackSource AP EP i) j (TP i))
        (mergeMul prepackMon8 (EP i j))=true ∧ oldDAGTargetCellG A50 E i j=true:=by
    have hj:j∈blocks.flatten:=by rw [hcover];exact List.mem_finRange j
    obtain ⟨L,hL,hjL⟩:=List.mem_flatten.mp hj
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (hblocks L hL) j hjL)
  unfold prepackDAGCheck
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,List.all_eq_true.mpr (fun j _=>(hc j).2)⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨Bool.and_eq_true_iff.mpr ⟨horder,htrace⟩,List.all_eq_true.mpr (fun j _=>(hc j).1)⟩
end M3Graph.R09
#print axioms M3Graph.R09.prepackDAG_from_blocks
