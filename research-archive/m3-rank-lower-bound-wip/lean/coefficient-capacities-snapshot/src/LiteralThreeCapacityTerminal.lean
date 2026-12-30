import NormalInvertibleSavingTerminal
import NormalSingularClassification
import NormalAlternatingResponse
import NormalMixedChart
import NormalRowplaneChoice
import LiteralTwoCapacity
/-! Literal coefficient-span three cap five.  Every use of an original
21-label capacity is on the original exact tape (or a proved genuine
held-pair exchange), never on a projected native residual. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem matrixDirectionGeneric_rescale
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (c:I→K) (hc:∀ i,c i≠0) (hgen:MMRank.MatrixDirectionGeneric T.U eta):
    MMRank.MatrixDirectionGeneric (T.rescaleU c).U eta := by
  intro i j hh x
  have he:evalCross (T.rescaleU c).U eta i j:=hh
  have he':evalCross T.U eta i j:=(evalCross_rescale_iff T eta c hc i j).mp he
  exact (evalCross_rescale_iff T x c hc i j).mpr (hgen i j he' x)

set_option backward.isDefEq.respectTransparency false in
theorem normal_cap3_generic_case
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (hL:6≤L.card) (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hN:Module.finrank K N=3) (hDel:∀ i∈L,T.V i∈N)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (p:MvPolynomial (Fin 3) K) (hp:p≠0)
    (hSeven:∀ (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (residualLabels L))
      (eta:Fin 3→K),MvPolynomial.eval eta p≠0→ eta≠0→Disjoint N (normalColumnBank eta)→
      R.RestrictedExact (normalTests N)→Fintype.card (residualLabels L)≤15→Function.Injective R.gammaLin→
      (∀ w:Fin 3→K,w≠0→∀ B∈normalTests N,(∀ i,R.maskLin eta w i*R.beta B i=0)→B=0)→
      Module.finrank K (R.physicalE eta)=7→False)
    (hEnd:∀ (eta u₀:Fin 3→K) (c:residualLabels L→K), MvPolynomial.eval eta p≠0→(∀ i,c i≠0)→
      let T0:=T.onFinset (Finset.univ\L)
      let R:=T0.rescaleU c
      R.RestrictedExact (normalTests N)→Function.Injective R.gammaLin→Fintype.card (residualLabels L)≤15→
      (∀ i,R.maskLin eta u₀ i=1)→MMRank.MatrixDirectionGeneric T0.U eta→R.conductorD eta=R.conductorE eta→
      StationarySavingFamily R N eta ↥(activeMaskClasses (R.maskForm eta) (R.conductorD eta))→False):False := by
  classical
  let T0:=T.onFinset (Finset.univ\L)
  have hT0:T0.RestrictedExact (normalTests N):=h.restrict_delete_V N (Finset.univ\L) (fun i hi=>hDel i (by simpa using hi))
  have hI0:Fintype.card (residualLabels L)≤15:=by
    rw [Fintype.card_coe,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ L),Finset.card_univ]
    omega
  have hU:∀ i,T0.U i≠0:=by
    have hh:=residual_U_nonzero h hI L (fun _=>1) (fun _=>one_ne_zero)
    intro i hz
    exact hh i (by change (1:K)⁻¹ • T0.U i=0;rw [hz,smul_zero])
  obtain ⟨eta,u₀,c,hpη,heta0,heta,hgen,hc,h1,hR,hnz,hi,_,_,hd,hde,he⟩:=normal_triple_generic_normalized hT0 hN hrectCol hrectRow hI0 hU p hp
  let R:=T0.rescaleU c
  change 6≤Module.finrank K (R.conductorD eta) at hd
  change Module.finrank K (R.conductorD eta)≤Module.finrank K (R.conductorE eta) at hde
  change Module.finrank K (R.conductorE eta)≤7 at he
  have hE:=R.normal_finrank_physicalE_of_injective hi eta
  have he6:Module.finrank K (R.conductorE eta)=6:=by
    by_contra hn
    have h7:Module.finrank K (R.physicalE eta)=7:=by omega
    exact hSeven R eta hpη heta0 heta hR hI0 hi hnz h7
  have hd6:Module.finrank K (R.conductorD eta)=6:=by omega
  have hOne:1∈R.maskSpace eta:=⟨u₀,funext h1⟩
  have hEq:R.conductorD eta=R.conductorE eta:=Submodule.eq_of_le_of_finrank_le (R.conductorD_le_E_of_one eta hOne) (by omega)
  obtain ⟨F⟩:=normal_stationary_saving_family h hI L hL N hN hDel hrectRow c hc R rfl hR hi eta u₀ heta0 heta h1
    (matrixDirectionGeneric_rescale T0 eta c hc hgen) hd6 hEq
  exact hEnd eta u₀ c hpη hc hR hi hI0 h1 hgen hEq F

set_option backward.isDefEq.respectTransparency false in
theorem normal_cap3_nonrect_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (hL:6≤L.card) (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hN:Module.finrank K N=3) (hDel:∀ i∈L,T.V i∈N)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r)):False := by
  classical
  by_cases hInv:∃ s:Fin 3→K,Function.Injective (normalRowEvaluation N s)
  · obtain ⟨s,hs⟩:=hInv
    obtain ⟨p,hp,hOpen⟩:=commonrow_response_generic_open N hN s hs
    apply normal_cap3_generic_case h hI L hL N hN hDel hrectCol hrectRow p hp
    · intro R eta hpη heta0 heta hR hI0 hi hnz h7
      obtain ⟨s',hs',hsInv⟩:=hOpen eta hpη
      obtain ⟨D,hD,he6,_⟩:=normal_commonrow_response_from_row_eval hR hN hI0 hi eta s' heta0 heta hsInv hs' (by omega)
      omega
    · intro eta u₀ c hpη hc T0 R hR hi hI0 h1 hgen hEq F
      exact normal_invertible_saving_terminal h hI L hL N hN hDel hrectCol hrectRow s hs eta u₀ c hc T0 rfl R rfl hR hi h1 hgen hEq F
  have hSing(s:Fin 3→K):¬Function.Injective (normalRowEvaluation N s):=fun he=>hInv ⟨s,he⟩
  by_cases hPlane:∃ R:Submodule K (Fin 3→K),Module.finrank K R=2∧N≤rowOnlyBank (P:=Fin 3) R
  · obtain ⟨S,hS,hNS⟩:=hPlane
    obtain ⟨p,hp,hOpen⟩:=normal_rowplane_generic_dual_pair N hN hrectCol hrectRow S hS hNS
    apply normal_cap3_generic_case h hI L hL N hN hDel hrectCol hrectRow p hp
    · intro R eta hpη heta0 heta hR hI0 hi hnz h7
      obtain ⟨s,a,b,hs,hAnn,hAB⟩:=hOpen eta hpη
      obtain ⟨D,r,theta,hr,hη,hDη,hdual,hb⟩:=normal_rowplane_adapted_complement N hN S hS hNS eta heta0 heta s a b hs hAnn hAB
      exact normal_rowplane_response_impossible hR hN hI0 hi D eta heta0 heta r theta hr hη hDη hdual h7 hnz S (by omega) hNS hb
    · intro eta u₀ c hpη hc T0 R hR hi hI0 h1 hgen hEq F
      apply F.rowplane_impossible hI0 S hNS
      intro G hG
      exact original_plane_residual_capacity h hI L hL N hN hrectRow hDel G S (by omega) hNS hG
  rcases normal_singular_classification N hN hrectCol hrectRow hSing with hP|hM|hA
  · exact hPlane hP
  · obtain ⟨r,x,y,hr,hxy,hx,hy⟩:=hM
    obtain ⟨M⟩:=normal_mixed_data N hN hPlane r hr x y hxy hx hy
    obtain ⟨p,hp,hOpen⟩:=M.generic_guard
    apply normal_cap3_generic_case h hI L hL N hN hDel hrectCol hrectRow p hp
    · intro R eta hpη heta0 heta hR hI0 hi hnz h7
      exact M.response_impossible_e7 hR hN hI0 hi eta heta0 heta h7 hnz (hOpen eta hpη)
    · intro eta u₀ c hpη hc T0 R hR hi hI0 h1 hgen hEq F
      exact F.no_saving_impossible hI0 (M.no_saving hPlane)
  · obtain ⟨B,C,hAlt,hSep⟩:=hA
    have hAlt':∀ s:Fin 3→K,∃ a x y:K,normalAltMatrix B C s= !![0,a,y;-a,0,-x;-y,x,0]:=hAlt
    have hk:=normalAltKernel_injective B C hAlt' hSep
    apply normal_cap3_generic_case h hI L hL N hN hDel hrectCol hrectRow 1 one_ne_zero
    · intro R eta hpη heta0 heta hR hI0 hi hnz h7
      exact normal_alt_response_impossible_e7 hR hN hI0 hi eta heta0 heta h7 hnz B C hAlt' hk
    · intro eta u₀ c hpη hc T0 R hR hi hI0 h1 hgen hEq F
      apply F.no_saving_impossible hI0
      intro t r ht hr he
      have hm:Matrix.vecMulVec t r∈N:=(show Matrix.vecMulVec t r∈N⊓stationaryRowBank r by rw [he];exact Submodule.mem_span_singleton_self _).1
      exact normal_alt_has_no_rankone B C hAlt' hk t r ht hr hm

end M3Foundation

namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem literalThreeCapacity_V
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (hL:Module.finrank K (labelSpan (K:=K) T.V L)≤3):L.card≤5 := by
  classical
  by_contra! hbig
  let N:=labelSpan (K:=K) T.V L
  change Module.finrank K N≤3 at hL
  by_cases h2:Module.finrank K N≤2
  · have hh:=literalTwoCapacity_V h hI L h2
    omega
  have hN:Module.finrank K N=3:=by omega
  have hDel:∀ i∈L,T.V i∈N:=fun i hi=>Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a:=by
    intro a ha he
    exact deleted_fullcol_normals_impossible h hI L (by omega) a ha (fun i hi=>he ▸ hDel i hi)
  have hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r):=by
    intro r hr he
    exact deleted_fullrow_normals_impossible h hI L (by omega) r hr (fun i hi=>he ▸ hDel i hi)
  exact normal_cap3_nonrect_impossible h hI L (by omega) N hN hDel hrectCol hrectRow

theorem literalThreeCapacity_W
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (hL:Module.finrank K (labelSpan (K:=K) T.W L)≤3):L.card≤5:=literalThreeCapacity_V h.rotate hI L hL

theorem literalThreeCapacity_U
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (hL:Module.finrank K (labelSpan (K:=K) T.U L)≤3):L.card≤5:=literalThreeCapacity_V h.rotate.rotate hI L hL

#print axioms literalThreeCapacity_V
#print axioms literalThreeCapacity_W
#print axioms literalThreeCapacity_U
end M3Native
