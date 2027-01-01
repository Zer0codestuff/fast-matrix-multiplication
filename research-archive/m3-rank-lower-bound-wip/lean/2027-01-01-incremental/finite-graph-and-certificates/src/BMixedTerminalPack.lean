import BR09LiteralRlargePack
import BMixedNativeModelPack
import BMixedCodeTerminalPack


/- SOURCE R09MixedTerminal.lean -/
namespace M3Graph.R09Loc
open M3R09Linear M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [M3R09Linear.LinearCertificate]
/-- Complete final mixed-degenerate terminal. Exact assigned factors and
thin capacities are inherited from the same literal chart, not postulated
for an arbitrary residual rank decomposition. -/
theorem literal_mixed_shear_impossible (q r:K) (hq1:q≠1) (hr1:r≠1):¬LiteralHold 1 q r 0 0 (1-r):=by
  rintro ⟨_,hq,hr,D,hU,hV,hW⟩
  let U:=basisResidualBank D
  let M:=mixedSliceAt q r
  let B:Fin 3→Submodule K (Fin 9→K):=fun t=>fullCode (U t)
  let S:Fin 3→Submodule K (Fin 9→K):=fun t=>testCode (U t) testS
  let R:Fin 3→Submodule K (Fin 9→K):=fun t=>testCode (U t) testR
  have models:=mixed_literal_models q r hq hr D hU hV hW
  have hA:SliceModel (U 0) (U 1) (U 2) (mixedSliceA q r):=models 0
  have hB:SliceModel (U 1) (U 2) (U 0) (mixedSliceB q r):=models 1
  have hC:SliceModel (U 2) (U 0) (U 1) (mixedSliceC r q):=models 2
  have hNA_S:=mixedSliceA_noRankOne_S q r hq hr hr1
  have hNA_R:=mixedSliceA_noRankOne_R q r hq hr
  have hNB:=mixedSliceB_noRankOne q r hq hr hq1 hr1
  have hNC:=mixedSliceC_noRankOne r q hr hq hr1 hq1
  have hBdim:Module.finrank K (B 1)=6:=by
    change Module.finrank K (testEval (U 1)).range=6
    rw [LinearMap.finrank_range_of_inj (hB.injective hNB)]
    simp [Test6,Module.finrank_fintype_fun_eq_card]
  have hCdim:Module.finrank K (B 2)=6:=by
    change Module.finrank K (testEval (U 2)).range=6
    rw [LinearMap.finrank_range_of_inj (hC.injective hNC)]
    simp [Test6,Module.finrank_fintype_fun_eq_card]
  have hS0:Module.finrank K (S 0)=3:=(hA.restricted_dim testS hNA_S).trans testS_dim
  have hS1:Module.finrank K (S 1)=3:=(hB.restricted_dim testS (fun x _ hx=>hNB x hx)).trans testS_dim
  have hR0:Module.finrank K (R 0)=2:=(hA.restricted_dim testR hNA_R).trans testR_dim
  have hR2:Module.finrank K (R 2)=2:=(hC.restricted_dim testR (fun x _ hx=>hNC x hx)).trans testR_dim
  have hRlarge (t:Fin 3) (ht:t≠1):6≤(bankSupp (R t)).card:=by
    let X:Fin 3→K:=![1,q,r]
    have hX:∀i,X i≠0:=by intro i;fin_cases i <;>simp [X,hq,hr]
    have he:(![actualZ D 47,actualZ D 192,actualZ D 202]:Fin 3→K)=terminalShear true X:=by
      funext i;fin_cases i <;>simp [terminalShear,X,hU,hV,hW]
    exact transformedRlarge X hX true D he t (Or.inr ht)
  have hOneS0:NoOne (S 0):=hA.noOne_on testS hNA_S
  have hOneS1:NoOne (S 1):=hB.noOne_on testS (fun x _ hx=>hNB x hx)
  have hOneB1:NoOne (B 1):=hB.noOne_full hNB
  have hOneB2:NoOne (B 2):=hC.noOne_full hNC
  have hOneR0:NoOne (R 0):=hA.noOne_on testR hNA_R
  have hOneR2:NoOne (R 2):=hC.noOne_on testR (fun x _ hx=>hNC x hx)
  have hTwoB1:NoTwoThree (B 1):=hB.noTwo_from_pairPlane hNB (mixedB_pairPlane q r hq hr hq1 hr1 (U 1))
  have hTwoB2:NoTwoThree (B 2):=hC.noTwo_from_pairPlane hNC (mixedC_pairPlane q r hq hr hq1 hr1 (U 2) (hRlarge 2 (by decide)))
  have hTwoS0:NoTwoThree (S 0):=hA.noTwoS_from_unchanged testS testL testS_dim testL_dim mixedUPlaneA_le
    (mixedA_Simage q r hq hr hq1 hr1) (mixedA_Uimage q r hq hr) hNA_S
  have hTwoS1:NoTwoThree (S 1):=noTwoThree_submodule (testCode_le (U 1) testS) hTwoB1
  have hprod0:S 0*R 2≤laneAnnihilator (B 1):=hA.product_ann testS testR (fun x hx z hz=>mixedSliceA_SR_ann q r x z hx hz)
  have hprod1:S 1*R 0≤laneAnnihilator (B 2):=hB.product_ann testS testR (fun x hx z hz=>mixedSliceB_SR_ann q r x z hx hz)
  have hSfull0:Module.finrank K (codeRestrict (B 1) (bankSupp (S 0)))=6:=by
    have hl:=testImage_le_literal (U 0) (U 1) (U 2) _ hA testS (bankSupp (S 0))
      (fun x hx=>wordSupp_subset_bankSupp (S 0) _ ⟨x,hx,rfl⟩)
    have hh:=(mixedA_Simage q r hq hr hq1 hr1).trans (Submodule.finrank_mono hl)
    rw [literalSpan_restrictDim] at hh
    have hup:Module.finrank K (codeRestrict (B 1) (bankSupp (S 0)))≤Module.finrank K (B 1):=Submodule.finrank_map_le _ _
    rw [hBdim] at hup
    exact le_antisymm hup hh
  have hSfull1:Module.finrank K (codeRestrict (B 2) (bankSupp (S 1)))=6:=by
    have hl:=testImage_le_literal (U 1) (U 2) (U 0) _ hB testS (bankSupp (S 1))
      (fun x hx=>wordSupp_subset_bankSupp (S 1) _ ⟨x,hx,rfl⟩)
    have hh:=(mixedB_Simage q r hq hr hq1 hr1).trans (Submodule.finrank_mono hl)
    rw [literalSpan_restrictDim] at hh
    have hup:Module.finrank K (codeRestrict (B 2) (bankSupp (S 1)))≤Module.finrank K (B 2):=Submodule.finrank_map_le _ _
    rw [hCdim] at hup
    exact le_antisymm hup hh
  have hguard0:RSupportGuard (B 1) (R 2):=by
    rintro _ ⟨x,hx,rfl⟩ hx0 L hL
    have hx':x≠0:=by intro he;exact hx0 (by rw [he,map_zero])
    have hl:2≤(mixedSliceC r q x).rank:=by by_contra he;exact hx' (hNC x (by omega))
    exact hl.trans (slice_rank_le_prev_restrict hC x L hL)
  have hguard1:RSupportGuard (B 2) (R 0):=by
    rintro _ ⟨x,hx,rfl⟩ hx0 L hL
    have hx':x≠0:=by intro he;exact hx0 (by rw [he,map_zero])
    have hl:2≤(mixedSliceA q r x).rank:=by by_contra he;exact hx' (hNA_R x hx (by omega))
    exact hl.trans (slice_rank_le_prev_restrict hA x L hL)
  have cfg0:ProductConfig (B 0) (B 1) (B 2) (S 0) (R 2):=
    ⟨by decide,hBdim,testCode_le (U 0) testS,testCode_le (U 2) testR,hS0,hR2,hOneS0,hOneB1,hOneR2,hTwoS0,hTwoB1,hRlarge 2 (by decide),hprod0,hSfull0,hguard0⟩
  have cfg1:ProductConfig (B 1) (B 2) (B 0) (S 1) (R 0):=
    ⟨by decide,hCdim,testCode_le (U 1) testS,testCode_le (U 0) testR,hS1,hR0,hOneS1,hOneB2,hOneR0,hTwoS1,hTwoB2,hRlarge 0 (by decide),hprod1,hSfull1,hguard1⟩
  exact mixed_cyclic_codes_impossible (B:=B) (S:=S) (R:=R)
    ⟨cfg0,cfg1,mixedB_ann_transfer q r hq hr hq1 hr1 _ _ _ hB,
      mixedC_ann_transfer r q hr hq hr1 hq1 _ _ _ hC,mixedA_Sann q r hq hr1 _ _ _ hA⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.literal_mixed_shear_impossible
