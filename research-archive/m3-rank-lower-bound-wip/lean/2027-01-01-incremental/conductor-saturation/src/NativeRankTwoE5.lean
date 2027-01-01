import LargeSymmetryPencil
import SingularAlgebraPack
import SecondBlockBasis
/-! Native rank-two second response rules out five first-conductor
physical dimensions, uniformly in the source field. -/
open scoped Matrix
namespace M3Foundation
open Module M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem MatrixTape.BrentExact.second_rankTwo_forbids_e_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z:T.secondZ eta) (hz:z.val≠0) (u:Fin 3→K)
    (hR:(h.secondRep eta u z).val.rank=2) :
    Module.finrank K (T.conductorE eta)≤4:=by
  classical
  by_contra! he
  obtain ⟨a,b,hspan⟩:=exists_basisTriple_extending (K:=K) (V:=Fin 3→K)
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) eta heta
  let A:=secondPencilMatrix h eta a z
  let B:=secondPencilMatrix h eta b z
  have hjoint (v:Fin 3→K) (ha:A.mulVec v=0) (hb:B.mulVec v=0):v=0:=by
    by_contra hv
    apply h.secondRep_nonzero eta h1 hnz v hv z hz
    apply pairEval_eq_zero_of_basis eta a b hspan _ (h.secondRep_zero eta v z)
    exact Prod.ext ((secondPencilMatrix_apply h eta a z v).symm.trans ha)
      ((secondPencilMatrix_apply h eta b z v).symm.trans hb)
  let E:=T.physicalE eta
  have hE:5≤Module.finrank K E:=by
    change 5≤Module.finrank K (T.physicalE eta)
    rw [h.finrank_physicalE]
    omega
  have hEA:E≤symmetryBank A:=by
    intro C hC
    apply (mem_symmetryBank_iff _ _).mpr
    intro i j
    exact (native_physicalE_jointSymmetry h eta a b heta z hC i j).1
  have hEB:E≤symmetryBank B:=by
    intro C hC
    apply (mem_symmetryBank_iff _ _).mpr
    intro i j
    exact (native_physicalE_jointSymmetry h eta a b heta z hC i j).2
  let M:=(h.secondRep eta u z).val
  have h0:M.mulVec eta=0:=h.secondRep_zero eta u z
  have ha:M.mulVec a=A.mulVec u:=(secondPencilMatrix_apply h eta a z u).symm
  have hb:M.mulVec b=B.mulVec u:=(secondPencilMatrix_apply h eta b z u).symm
  rcases large_symmetry_pencil_scalar A B hjoint E hEA hEB hE with ⟨c,hc⟩|⟨c,hc⟩
  · have hB:M.mulVec b∈K∙(A.mulVec u):=by
      rw [hb,hc,Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hA:M.mulVec a∈K∙(A.mulVec u):=by rw [ha];exact Submodule.mem_span_singleton_self _
    have hh:=matrix_rank_le_one_of_three_probes M eta a b (A.mulVec u) hspan h0 hA hB
    change M.rank=2 at hR
    omega
  · have hA:M.mulVec a∈K∙(B.mulVec u):=by
      rw [ha,hc,Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hB:M.mulVec b∈K∙(B.mulVec u):=by rw [hb];exact Submodule.mem_span_singleton_self _
    have hh:=matrix_rank_le_one_of_three_probes M eta a b (B.mulVec u) hspan h0 hA hB
    change M.rank=2 at hR
    omega

#print axioms MatrixTape.BrentExact.second_rankTwo_forbids_e_five
end M3Foundation
