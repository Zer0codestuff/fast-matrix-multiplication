import PlaneSixCode730
import PlaneSixPair730
/-! Local mass equality in nonold ratio fibres even though the
full relation space is one dimension larger than the probe code.
The single exceptional coordinate is confined to the marked old fibre. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem local_group_mass730 (T:Tape730 (K:=K)) (r:(Fin 3→K))
    (J:Finset (Fin 21)) (u t:{i // i∈J}→K) (l:K)
    (hu:∀i,u i≠0)
    (hclosed:∀v∈(exteriorBeta T r J).range,fibreLin t l v∈(exteriorBeta T r J).range)
    (hlocal:((exteriorBeta T r J).range.map (diagLin u))⊓fibreSupported t l=
      exteriorRelations T J⊓fibreSupported t l):
    Module.finrank K (activeU T (groupLabels J t l))+
      Module.finrank K (exteriorBeta T r (groupLabels J t l)).range=(groupLabels J t l).card:=by
  let D:Submodule K ({i // i∈J}→K):=(exteriorBeta T r J).range
  have he:=map_fibre_rank (bankMap (K:=K) (fun i:{i // i∈J}=>T.U i)) t l
  change Module.finrank K ((fibreSupported t l).map (bankMap _))+
    Module.finrank K ↥(exteriorRelations T J⊓fibreSupported t l)=Nat.card {j // t j=l} at he
  rw [fibre_U_image,←hlocal,←diag_map_intersection_finrank D (D.map (diagLin u)) u t l hu rfl,
    fibre_beta_rank T r J t l hclosed,←groupLabels_card J t l] at he
  exact he

theorem hyperplane_local_group730 (T:Tape730 (K:=K)) (r:(Fin 3→K))
    (J:Finset (Fin 21)) (u t:{i // i∈J}→K) (l:K) (j:{i // i∈J}) (hj:t j≠l)
    (he:(exteriorBeta T r J).range.map (diagLin u)=exteriorRelations T J⊓(LinearMap.proj j).ker):
    ((exteriorBeta T r J).range.map (diagLin u))⊓fibreSupported t l=
      exteriorRelations T J⊓fibreSupported t l:=by
  rw [he]
  apply le_antisymm
  · intro z hz;exact ⟨hz.1.1,hz.2⟩
  · intro z hz
    exact ⟨⟨hz.1,LinearMap.mem_ker.mpr (hz.2 j hj)⟩,hz.2⟩

#print axioms local_group_mass730
#print axioms hyperplane_local_group730
end M3Low223
