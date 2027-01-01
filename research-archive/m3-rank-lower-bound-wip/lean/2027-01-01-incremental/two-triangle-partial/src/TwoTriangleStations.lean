import ReciprocalTriple

/-! Six explicit ordered actual stations. Their third slot is always
the unique solo. The ordering is chosen so each station is one of the
two normalized reciprocal shear patterns. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns222}

def Aidx (j:Fin 2):Fin 3→Fin 11:=![![0,2,5],![1,3,6]] j
def Bidx (j:Fin 2):Fin 3→Fin 11:=![![1,4,7],![0,3,8]] j
def Cidx (j:Fin 2):Fin 3→Fin 11:=![![1,2,9],![0,4,10]] j

theorem Aidx_inj:∀j,Function.Injective (Aidx j):=by decide
theorem Bidx_inj:∀j,Function.Injective (Bidx j):=by decide
theorem Cidx_inj:∀j,Function.Injective (Cidx j):=by decide

theorem Aidx_mem:∀j i,labAt (labelTwoTriangle (Aidx j i)) 0=j:=by decide
theorem Bidx_mem:∀j i,labAt (labelTwoTriangle (Bidx j i)) 1=j:=by decide
theorem Cidx_mem:∀j i,labAt (labelTwoTriangle (Cidx j i)) 2=j:=by decide

namespace TriangleNormal
variable (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)


noncomputable def Astation (j:Fin 2):
    ReciprocalTriple (fun i=>N.V L (Aidx j i)) (fun i=>N.W L (Aidx j i))
      (triColStd j) (triRowStd j):=by
  apply ReciprocalTriple.ofProducts _ _ _ _ (triCol_ne j) (triRow_ne j)
  · intro i;exact N.V_A L _ j (Aidx_mem j i)
  · intro i;exact N.W_A L _ j (Aidx_mem j i)
  · intro i k hne
    exact N.Across L _ _ j (Aidx_mem j k) (Aidx_mem j i)
      (fun he=>hne ((Aidx_inj j he).symm))
  · intro i
    exact ⟨N.T.alpha (normalA j) (L.designated (Aidx j i)),
      N.Aown L _ j (Aidx_mem j i)⟩

noncomputable def Bstation (j:Fin 2):
    ReciprocalTriple (fun i=>N.W L (Bidx j i)) (fun i=>N.U L (Bidx j i))
      (triColStd (flip2 j)) (triRowStd (flip2 j)):=by
  apply ReciprocalTriple.ofProducts _ _ _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j))
  · intro i;exact N.W_B L _ j (Bidx_mem j i)
  · intro i;exact N.U_B L _ j (Bidx_mem j i)
  · intro i k hne
    exact N.Bcross L _ _ j (Bidx_mem j k) (Bidx_mem j i)
      (fun he=>hne ((Bidx_inj j he).symm))
  · intro i
    exact ⟨N.T.beta (normalB j) (L.designated (Bidx j i)),
      N.Bown L _ j (Bidx_mem j i)⟩

noncomputable def Cstation (j:Fin 2):
    ReciprocalTriple (fun i=>N.U L (Cidx j i)) (fun i=>N.V L (Cidx j i))
      (triColStd (flip2 j)) (triRowStd (flip2 j)):=by
  apply ReciprocalTriple.ofProducts _ _ _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j))
  · intro i;exact N.U_C L _ j (Cidx_mem j i)
  · intro i;exact N.V_C L _ j (Cidx_mem j i)
  · intro i k hne
    exact N.Ccross L _ _ j (Cidx_mem j k) (Cidx_mem j i)
      (fun he=>hne ((Cidx_inj j he).symm))
  · intro i
    exact ⟨N.T.gamma (normalC j) (L.designated (Cidx j i)),
      N.Cown L _ j (Cidx_mem j i)⟩

end TriangleNormal
#print axioms TriangleNormal.Astation
#print axioms TriangleNormal.Bstation
#print axioms TriangleNormal.Cstation
end M3TwoTriangle
