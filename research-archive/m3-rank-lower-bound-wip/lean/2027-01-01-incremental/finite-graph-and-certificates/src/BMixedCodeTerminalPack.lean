import BProductCodePack


/- SOURCE R09MixedCodeTerminal.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem zero_product_of_word_support {R:Submodule K (I→K)} {x:I→K} (hx:wordSupp x⊆(bankSupp R)ᶜ):∀r∈R,x*r=0:=by
  intro r hr
  funext i
  change x i*r i=0
  by_cases hi:i∈wordSupp x
  · have hn:i∉bankSupp R:=Finset.mem_compl.mp (hx hi)
    rw [notMem_bankSupp R i hn r hr,mul_zero]
  · have h0:x i=0:=by by_contra hn;exact hi ((mem_wordSupp _ _).mpr hn)
    rw [h0,zero_mul]

/-- The two Schur products in the mixed family suffice; no thin count of
R_B is required. The actual held rank-two transfers are explicit premises. -/
structure MixedCyclicCodes (B S R:Fin 3→Submodule K (I→K)):Prop where
  localA:ProductConfig (B 0) (B 1) (B 2) (S 0) (R 2)
  localB:ProductConfig (B 1) (B 2) (B 0) (S 1) (R 0)
  transferB:∀b∈B 1,b≠0→(wordSupp b).card=2→(∀z∈R 2,b*z=0)→∀z∈R 0,b*z=0
  transferC:∀b∈B 2,b≠0→(wordSupp b).card=2→(∀z∈R 0,b*z=0)→∀z∈R 1,b*z=0
  SannA:∀s∈S 0,s≠0→¬∀z∈R 1,s*z=0

theorem mixed_cyclic_codes_impossible {B S R:Fin 3→Submodule K (I→K)} (h:MixedCyclicCodes B S R):False:=by
  classical
  have hA:=h.localA.product_pair
  have hB:=h.localB.product_pair
  obtain ⟨b,hb,hb0,hbs⟩:=h.localA.pair_word_held
  have hb2:(wordSupp b).card=2:=by rw [hbs,hA.two]
  have hT:=h.transferB b hb hb0 hb2 (zero_product_of_word_support hbs.le)
  have hsub:=support_subset_of_zero_product (R 0) b hT
  rw [hbs] at hsub
  have hEq:(bankSupp (R 2))ᶜ=(bankSupp (R 0))ᶜ:=Finset.eq_of_subset_of_card_le hsub (by rw [hA.two,hB.two])
  obtain ⟨c,hc,hc0,hcs⟩:=h.localB.pair_word_held
  have hc2:(wordSupp c).card=2:=by rw [hcs,hB.two]
  have hT':=h.transferC c hc hc0 hc2 (zero_product_of_word_support hcs.le)
  have hsub':=(support_subset_of_zero_product (R 1) c hT')
  rw [hcs] at hsub'
  obtain ⟨s,hs,hs0,hss⟩:=hA.SsmallExists
  apply h.SannA s hs hs0
  exact zero_product_of_word_support ((hss.trans hEq).le.trans hsub')
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixed_cyclic_codes_impossible
