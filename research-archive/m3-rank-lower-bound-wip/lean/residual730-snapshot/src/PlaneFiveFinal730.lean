import PlaneFiveCodeReciprocity730
import PlaneFiveFiber730
import PlaneFiveProduct730
import CriticalTerminal
/-! Final physical exact-five paired-plane contradiction.
All restricted code ranks, growth, product and fibre caps are derived
from the actual chart of an exact length-21 tape. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem chartOne_both_exact5_impossible730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (hu5:plane730 T.reverse vec1=pu5set730)
    (hv5:plane730 T.rotate.rotate ![1,0,1]=pv5set730):False:=by
  classical
  obtain ⟨P⟩:=chartOne_PU_exact5_probe730 h C hu5
  obtain ⟨Q⟩:=chartOne_PV_exact5_probe730 h C hv5
  let G:=common730
  let I:Type:={i:Fin 21 // i∈G}
  let D:Submodule K (I→K):=(exteriorBeta T.reverse vec1 G).range
  let E:Submodule K (I→K):=(exteriorBeta T.rotate.rotate (![1,0,1]:Fin 3→K) G).range
  let R:Submodule K (I→K):=exteriorRelations T.rotate.rotate G
  let u:I→K:=fun j=>T.reverse.gamma (Matrix.vecMulVec P.x vec1) j.val
  let v:I→K:=fun j=>T.reverse.gamma (Matrix.vecMulVec P.y vec1) j.val
  let s:I→K:=fun j=>T.rotate.rotate.gamma (Matrix.vecMulVec Q.x ![1,0,1]) j.val
  have hD:Module.finrank K D=5:=P.rank5
  have hR:Module.finrank K R=6:=Q.rank6
  have hs:s∈D:=PV_mask_in_PU730 T Q.x
  have hu:u∈E:=PU_mask_in_PV730 T P.x
  have hv:v∈E:=PU_mask_in_PV730 T P.y
  have hR':R=D.map (weightMap u)⊔D.map (weightMap v):=by
    change exteriorRelations T.rotate.rotate common730=probeCode T.reverse vec1 common730 P.x⊔probeCode T.reverse vec1 common730 P.y
    rw [P.growth,common730_relations]
  have hE:E.map (weightMap s)≤R:=by
    change probeCode T.rotate.rotate (![1,0,1]:Fin 3→K) common730 Q.x≤exteriorRelations T.rotate.rotate common730
    rw [←Q.growth]
    exact le_sup_left
  have hrel:R≤D*E:=by
    rw [hR']
    exact sup_le (weighted_map_le_product730 D E u hu) (weighted_map_le_product730 D E v hv)
  have hp:D*E=⊤:=native_common_product730 h G common730_card 9 10 ![-1,1,1] vec2
    (by simp [dotProduct,Fin.sum_univ_three,vec2])
    D E (fun p=>PV_alpha_word730 T ![-1,1,1] p (by simp [dotProduct,Fin.sum_univ_three]))
    (fun t=>PU_beta_word730 T t vec2 (by simp [dotProduct,Fin.sum_univ_three,vec1,vec2]))
    (common_native_word_kill730 C) hR hrel
  obtain ⟨S,S',R',hS,h1,hR',h6,hS',hprod⟩:=
    exact_five_normalized730 D E R u v s P.ux Q.ux hD hR hs hE hR' hp
  have hI:Fintype.card I=13:=by
    change Fintype.card {i:Fin 21 // i∈common730}=13
    rw [Fintype.card_coe]
    exact common730_card
  have he:diagLin (fun j:I=>v j/u j)=M3CriticalFive.diagMul (fun j:I=>v j/u j):=by
    ext z j
    rfl
  rw [he] at hR'
  exact M3CriticalFive.shared_exact_five_impossible S R' S' (fun j=>v j/u j)
    hI hS h1 hR' h6 hS' hprod (PU_ratio_fibre_cap730 h hu5 P)

#print axioms chartOne_both_exact5_impossible730
end M3Low223
