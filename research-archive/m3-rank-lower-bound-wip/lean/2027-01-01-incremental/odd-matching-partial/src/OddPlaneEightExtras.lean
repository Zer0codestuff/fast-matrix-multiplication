import OddExtraCount
import OddZSelector

open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223

variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem both_AC_extras_impossible666 (R:NormalOdd666 K)
    (I₀:Finset (Fin 21)) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀))
    (hZ:D.Z.card=1) (he:I₀=oddBunion∪{1,3}):False:=by
  classical
  have hAi (j:Fin 2):R.T.V (if j=0 then 6 else 7)∈rowOnlyBank (K∙(basisE 2:V)):=by
    apply singleton_exterior_Z666 R.exact (basisE (oldAxis j)) (basisE (oppositeAxis j)) (basisE 2)
      (oddBasisNZ _) (oddBasisNZ _) (oddSetsA j) I₀ (R.Aeq j) (oddSetsA_card j) hplane hn
    rw [he]
    fin_cases j <;> decide
  have hZ6:6∈D.Z:=(D.Zexact 6).mpr ⟨by rw [he];decide,by simpa using hAi 0⟩
  have hZ7:7∈D.Z:=(D.Zexact 7).mpr ⟨by rw [he];decide,by simpa using hAi 1⟩
  have hcard:=Finset.card_le_card (show ({6,7}:Finset (Fin 21))⊆D.Z by
    intro i hi;rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hZ6
    · exact (Finset.mem_singleton.mp hi).symm ▸ hZ7)
  have hd:({6,7}:Finset (Fin 21)).card=2:=by decide
  rw [hZ,hd] at hcard
  omega

#print axioms both_AC_extras_impossible666
end M3Odd222
