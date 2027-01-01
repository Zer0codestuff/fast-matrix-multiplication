import PairFiveTerminal627

/-! The two exact-five case of 776 uses the existing paired native
product and critical-growth theorem. Only the common middle physical
probes are generalized from the fixed coordinate e₂; all original
rank, support, and ratio-fibre hypotheses remain explicit. -/
noncomputable section
namespace M3Critical776
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem paired_exact5_general776 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r b q₀ r₀:Vec3 K) (hr:r≠0) (horth:dotProduct r b=0)
    (G I₀:Finset (Fin 21)) (hG:G.card=13) (h5:I₀.card=5)
    (hI₀:I₀=plane730 T.reverse r) (hd:Disjoint G I₀)
    (P:FiveProbe627 T.reverse r G) (Q:FiveProbe627 T.rotate.rotate b G)
    (hro:dotProduct r r₀=0) (hbo:dotProduct b q₀=0)
    (hqr:dotProduct r₀ q₀=1)
    (j0 j1:Fin 21)
    (hkill:∀p t:Vec3 K,∀i∉G,i≠j0→i≠j1→
      T.alpha (Matrix.vecMulVec q₀ p) i*T.beta (Matrix.vecMulVec t r₀) i=0):False:=by
  classical
  let I:Type:={i:Fin 21 // i∈G}
  let D:Submodule K (I→K):=(exteriorBeta T.reverse r G).range
  let E:Submodule K (I→K):=(exteriorBeta T.rotate.rotate b G).range
  let R:Submodule K (I→K):=exteriorRelations T.rotate.rotate G
  let u:I→K:=fun j=>T.reverse.gamma (Matrix.vecMulVec P.x r) j.val
  let v:I→K:=fun j=>T.reverse.gamma (Matrix.vecMulVec P.y r) j.val
  let s:I→K:=fun j=>T.rotate.rotate.gamma (Matrix.vecMulVec Q.x b) j.val
  have hD:Module.finrank K D=5:=P.rank5
  have hR:Module.finrank K R=6:=Q.rank6
  have horth':dotProduct b r=0:=by rwa [dotProduct_comm]
  have hs:s∈D:=PV_mask_in_PU627 T G r b Q.x horth
  have hu:u∈E:=PU_mask_in_PV627 T G r b P.x horth'
  have hv:v∈E:=PU_mask_in_PV627 T G r b P.y horth'
  have hR':R=D.map (weightMap u)⊔D.map (weightMap v):=by
    change exteriorRelations T.rotate.rotate G=probeCode T.reverse r G P.x⊔probeCode T.reverse r G P.y
    rw [P.growth,common730_relations]
  have hE:E.map (weightMap s)≤R:=by
    change probeCode T.rotate.rotate b G Q.x≤exteriorRelations T.rotate.rotate G
    rw [←Q.growth]
    exact le_sup_left
  have hrel:R≤D*E:=by
    rw [hR']
    exact sup_le (weighted_map_le_product730 D E u hu) (weighted_map_le_product730 D E v hv)
  have hp:D*E=⊤:=native_common_product730 h G hG j0 j1 q₀ r₀ hqr
    D E (fun p=>PV_alpha_word627 T G b q₀ p hbo)
    (fun t=>PU_beta_word627 T G r t r₀ hro) hkill hR hrel
  obtain ⟨S,S',R',hS,h1,hR',h6,hS',hprod⟩:=
    exact_five_normalized730 D E R u v s P.ux Q.ux hD hR hs hE hR' hp
  have hI:Fintype.card I=13:=by
    change Fintype.card {i:Fin 21 // i∈G}=13
    rw [Fintype.card_coe]
    exact hG
  have he:diagLin (fun j:I=>v j/u j)=M3CriticalFive.diagMul (fun j:I=>v j/u j):=by
    ext z j
    rfl
  rw [he] at hR'
  exact M3CriticalFive.shared_exact_five_impossible S R' S' (fun j:I=>v j/u j)
    hI hS h1 hR' h6 hS' hprod (ratio_fibre627 h.reverse r hr I₀ G h5 hI₀ hd P)

#print axioms paired_exact5_general776
end M3Critical776
