import BZeroLocalTransferPack
import BProductCodePack


/- SOURCE R09ZeroAbstractTerminal.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
/-- Complete abstract local obstruction for the three exact zero-shear
residual slice models. The only additional geometric premise is the
literal support lower bound for each R pencil. -/
theorem zero_model_impossible (X:Fin 3→K) (hX:∀i,X i≠0) (U:Fin 3→Bank9 K)
    (hmodel:∀t:Fin 3,SliceModel (U t) (U (t+1)) (U (t+2)) (zeroSliceLM (X t) (X (t+1)) (X (t+2))))
    (hRlarge:∀t:Fin 3,6≤(bankSupp (testCode (U t) testR)).card):False:=by
  let M:Fin 3→(Test6 K)→ₗ[K]Matrix (Fin 6) (Fin 6) K:=fun t=>zeroSliceLM (X t) (X (t+1)) (X (t+2))
  let B:Fin 3→Submodule K (Fin 9→K):=fun t=>fullCode (U t)
  let S:Fin 3→Submodule K (Fin 9→K):=fun t=>testCode (U t) testS
  let R:Fin 3→Submodule K (Fin 9→K):=fun t=>testCode (U t) testR
  have hn (t:Fin 3):∀x,(M t x).rank≤1→x=0:=zeroSliceLM_no_rank_one _ _ _ (hX t) (hX (t+1)) (hX (t+2))
  have hinj (t:Fin 3):Function.Injective (testEval (U t)):=(hmodel t).injective (hn t)
  have hB (t:Fin 3):Module.finrank K (B t)=6:=by
    change Module.finrank K (testEval (U t)).range=6
    rw [LinearMap.finrank_range_of_inj (hinj t)]
    simp [Test6,Module.finrank_fintype_fun_eq_card]
  have hS (t:Fin 3):Module.finrank K (S t)=3:=by
    change Module.finrank K ((testS (K:=K)).map (testEval (U t)))=3
    rw [←(Submodule.equivMapOfInjective (testEval (U t)) (hinj t) testS).finrank_eq,testS_dim]
  have hR (t:Fin 3):Module.finrank K (R t)=2:=by
    change Module.finrank K ((testR (K:=K)).map (testEval (U t)))=2
    rw [←(Submodule.equivMapOfInjective (testEval (U t)) (hinj t) testR).finrank_eq,testR_dim]
  have hOneB (t:Fin 3):NoOne (B t):=(hmodel t).noOne_full (hn t)
  have hOneS (t:Fin 3):NoOne (S t):=(hmodel t).noOne_on testS (fun x _ hx=>hn t x hx)
  have hOneR (t:Fin 3):NoOne (R t):=(hmodel t).noOne_on testR (fun x _ hx=>hn t x hx)
  have hTwoB (t:Fin 3):NoTwoThree (B t):=(hmodel t).noTwo_from_pairPlane (hn t)
    (zeroSlice_pairPlane _ _ _ (hX t) (hX (t+1)) (hX (t+2)) (U t) (hRlarge t))
  have hTwoS (t:Fin 3):NoTwoThree (S t):=noTwoThree_submodule (testCode_le (U t) testS) (hTwoB t)
  have hprod (t:Fin 3):S t*R (t+2)≤laneAnnihilator (B (t+1)):=(hmodel t).product_ann testS testR
    (fun x hx z hz=>zeroSlice_SR_ann _ _ _ x z hx hz)
  have hSfull (t:Fin 3):Module.finrank K (codeRestrict (B (t+1)) (bankSupp (S t)))=6:=by
    have hle:testImage (M t) testS≤literalSpan (U (t+1)) (bankSupp (S t)):=
      testImage_le_literal (U t) (U (t+1)) (U (t+2)) (M t) (hmodel t) testS _
        (fun x hx=>wordSupp_subset_bankSupp (S t) _ ⟨x,hx,rfl⟩)
    have hlow:6≤Module.finrank K (testImage (M t) testS):=zeroSlice_Simage_rank _ _ _ (hX t) (hX (t+1)) (hX (t+2))
    have hh:=hlow.trans (Submodule.finrank_mono hle)
    rw [literalSpan_restrictDim] at hh
    have hup:Module.finrank K (codeRestrict (B (t+1)) (bankSupp (S t)))≤Module.finrank K (B (t+1)):=Submodule.finrank_map_le _ _
    rw [hB] at hup
    exact le_antisymm hup hh
  have hguard (t:Fin 3):RSupportGuard (B (t+1)) (R (t+2)):=by
    rintro _ ⟨x,hx,rfl⟩ hx0 L hL
    have hx':x≠0:=by intro he;exact hx0 (by rw [he,map_zero])
    have hl:2≤(M (t+2) x).rank:=by by_contra he;exact hx' (hn (t+2) x (by omega))
    have hupper:=slice_rank_le_prev_restrict (hmodel (t+2)) x L hL
    change (M (t+2) x).rank≤Module.finrank K (codeRestrict (B (t+2+2)) L) at hupper
    have he:(t+2+2:Fin 3)=t+1:=by fin_cases t <;>rfl
    rw [he] at hupper
    exact hl.trans hupper
  have cfg (t:Fin 3):ProductConfig (B t) (B (t+1)) (B (t+2)) (S t) (R (t+2)):=
    ⟨by decide,hB (t+1),testCode_le (U t) testS,testCode_le (U (t+2)) testR,hS t,hR (t+2),hOneS t,hOneB (t+1),hOneR (t+2),hTwoS t,hTwoB (t+1),hRlarge (t+2),hprod t,hSfull t,hguard t⟩
  exact zero_cyclic_codes_impossible (B:=B) (S:=S) (R:=R)
    ⟨cfg,fun t=>zeroSlice_pair_transfer _ _ _ (hX t) (hX (t+1)) (hX (t+2)) _ _ _ (hmodel t),
      fun t=>zeroSlice_Sann_guard _ _ _ (hX t) (hX (t+1)) (hX (t+2)) _ _ _ (hmodel t)⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zero_model_impossible
