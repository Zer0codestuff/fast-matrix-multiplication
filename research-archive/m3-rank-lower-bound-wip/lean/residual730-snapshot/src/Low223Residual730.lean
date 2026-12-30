import ChartSevenClosure730
import ChartSixClosure730
import PlaneFiveFinal730
import ChartScaleNormalize730
/-! Full 730 residual exclusion, from the exact numbered physical
station graph to either normalized gauge chart. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Graph
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem chartZero_impossible730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730ZeroGeneral T):False:=by
  classical
  let I₀:=plane730 T.rotate.rotate vec0
  have hsub:pv6set730⊆I₀:=chartZeroGeneral_PV_in C
  have h7:I₀.card≤7:=chartZeroGeneral_V_le_seven h C
  have hnot:I₀.card≠7:=chartZero_PV_not_seven730 h C
  have hlow:6≤I₀.card:=by
    have hh:=Finset.card_le_card hsub
    rw [show pv6set730.card=6 by decide] at hh
    exact hh
  have h6:I₀.card=6:=by omega
  have he: I₀=pv6set730:=(Finset.eq_of_subset_of_card_le hsub (by rw [h6];decide)).symm
  exact chart_PV_exact6_impossible730 h vec0 vec0_ne730 (by simp [vec0]) (by simp [vec0])
    C.stations C.V0 I₀ rfl h6 ((show A1set⊆pv6set730 by decide).trans hsub) (hsub (by decide))
    (by rw [he];exact chartZero_PV_exact6_no_selector730 h C he)

theorem chartOne_impossible730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T):False:=by
  classical
  let IU:=plane730 T.reverse vec1
  let IV:=plane730 T.rotate.rotate (![1,0,1]:Fin 3→K)
  have hUs:pu5set730⊆IU:=chartOne_PU_in C
  have hVs:pv5set730⊆IV:=chartOne_PV_in C
  have hU7:IU.card≤7:=chartOne_U_le_seven h C
  have hV7:IV.card≤7:=chartOne_V_le_seven h C
  have hUnot:IU.card≠7:=chartOne_PU_not_seven730 h C
  have hVnot:IV.card≠7:=chartOne_PV_exact7_730 h C
  have hUl:5≤IU.card:=by
    have hh:=Finset.card_le_card hUs
    rw [show pu5set730.card=5 by decide] at hh
    exact hh
  have hVl:5≤IV.card:=by
    have hh:=Finset.card_le_card hVs
    rw [show pv5set730.card=5 by decide] at hh
    exact hh
  have hU5:IU.card=5:=by
    by_contra hn
    have h6:IU.card=6:=by omega
    obtain ⟨k,hk,hkn,he⟩:=finset_one_extra730 pu5set730 IU hUs (by rw [h6];decide)
    exact chartOne_PU_exact6_impossible730 h C IU rfl h6
      (by rw [he];exact chartOne_PU_exact6_extra_no_selector730 h C k hkn he)
  have hV5:IV.card=5:=by
    by_contra hn
    have h6:IV.card=6:=by omega
    obtain ⟨k,hk,hkn,he⟩:=finset_one_extra730 pv5set730 IV hVs (by rw [h6];decide)
    exact chart_PV_exact6_impossible730 h ![1,0,1] v101_ne730 (by simp) (by simp)
      C.stations C.V0 IV rfl h6 ((show A1set⊆pv5set730 by decide).trans hVs) (hVs (by decide))
      (by rw [he];exact chartOne_PV_exact6_extra_no_selector730 h C k hkn he)
  have heU:IU=pu5set730:=(Finset.eq_of_subset_of_card_le hUs (by rw [hU5];decide)).symm
  have heV:IV=pv5set730:=(Finset.eq_of_subset_of_card_le hVs (by rw [hV5];decide)).symm
  exact chartOne_both_exact5_impossible730 h C heU heV

theorem raw730_impossible (R:Raw730 K):False:=by
  obtain ⟨T,h,hC⟩:=raw730_normalized_charts R
  rcases hC with h0|h1
  · obtain ⟨C⟩:=h0
    exact chartZero_impossible730 h C
  · obtain ⟨C⟩:=h1
    exact chartOne_impossible730 h C

theorem physical730_impossible {I:Type*} [Fintype I] [DecidableEq I]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=⟨7,30,27⟩):False:=by
  obtain ⟨R⟩:=raw730_of_canonical N h hI hg
  exact raw730_impossible R

#print axioms chartZero_impossible730
#print axioms chartOne_impossible730
#print axioms raw730_impossible
#print axioms physical730_impossible
end M3Low223
