import OddOldWordSupportA

/-! Universal lower support of each old central row coordinate. The
argument uses exactly the two native common-column B tests, the
physical point/plane capacities, and actual saturated no-cross. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin M3Integration
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem other_Bsolo_off_rowplane666 (R:NormalOdd666 K) (j:Fin 2)
    (G:Finset (Fin 21)) (hV:activeV R.T.rotate.rotate G=rowOnlyBank
      (Submodule.span K ({basisE (oppositeAxis j),basisE 2}:Set V)))
    (hi:oddBsolo666 (flipOld666 j)∈G):False:=by
  classical
  let k:=flipOld666 j
  let i:=oddBsolo666 k
  have hB:i∈oddSetsB k:=by fin_cases j <;> decide
  obtain ⟨v,hv⟩:=atom_held_right_dyad R.exact.rotate.rotate (basisE (oldAxis k)) (basisE (oppositeAxis k))
    (oddBasisNZ _) (oddBasisNZ _) (R.B3 k) i (by change i∈activeSlice R.T.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis k)) (basisE (oppositeAxis k))); rw [R.Beq];exact hB)
  change R.T.U i=Matrix.vecMulVec v (basisE (oppositeAxis k)) at hv
  have hmem:R.T.U i∈rowOnlyBank (Submodule.span K ({basisE (oppositeAxis j),basisE 2}:Set V)):=by
    rw [←hV]
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hz:∀p:Fin 3,v p=0:=by
    intro p
    have hh:=hmem p
    obtain ⟨c,d,hcd⟩:=Submodule.mem_span_pair.mp hh
    have he:=congrFun hcd (oldAxis j)
    change ((c•(basisE (oppositeAxis j):V)+d•(basisE 2:V)):V) (oldAxis j)=R.T.U i p (oldAxis j) at he
    rw [hv,Matrix.vecMulVec_apply] at he
    have h0:(basisE (oppositeAxis j):V) (oldAxis j)=0:=by fin_cases j <;> simp [basisE,oldAxis,oppositeAxis]
    have h2:(basisE (2:Fin 3):V) (oldAxis j)=0:=by fin_cases j <;> simp [basisE,oldAxis]
    have h1:(basisE (oppositeAxis k):V) (oldAxis j)=1:=by rw [show k=flipOld666 j from rfl,opp_flip666];simp [basisE]
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h0,h2,h1,mul_zero,zero_add,mul_one] using he.symm
  have hU:=minimal_U_nonzero (exact_minimal21 R.exact (by simp)) i
  exact hU (by rw [hv,show v=0 from funext hz,Matrix.zero_vecMulVec])


#print axioms other_Bsolo_off_rowplane666
end M3Odd222
