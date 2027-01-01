import T3D1Final
import T3D0Final
import T3StationExtract
import GenericT4Budget
import SecondProductHopf
import TraceEvalPlaneOpen
import GaugeConicBridge
/-! Simultaneous all-quadrics generic normalization with t≤2.
Only the upstream generic absence of quadratic equations remains a
premise. The t3 proof has no GRS dependency. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Conductor M3Native M3NoConic
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem quad_eq_monomial_sum (c:Fin 6→K) (a:Fin 3→K) :
    quad c a=∑ j,quadraticMonomials a j*c j := by
  simp [quad,quadraticMonomials,Fin.sum_univ_succ]
  ring

theorem no_quadric_W_rescaleU (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (s:I→K) (hs:∀ i,s i≠0)
    (p:MvPolynomial (Fin 3) K)
    (hn:∀ a,MvPolynomial.eval a p≠0→∀ c:Fin 6→K,
      (∀ i,quad c ((T.W i).mulVec a)=0)→c=0) :
    ∀ a,MvPolynomial.eval a p≠0→∀ c:Fin 6→K,
      (∀ i,∑ j,quadraticMonomials (((T.rescaleU s).W i).mulVec a) j*c j=0)→c=0 := by
  intro a ha c hc
  apply hn a ha c
  intro i
  have hh:=hc i
  rw [←quad_eq_monomial_sum] at hh
  change quad c ((s i • T.W i).mulVec a)=0 at hh
  rw [Matrix.smul_mulVec,quad_smul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (hs i))

set_option maxHeartbeats 600000 in
theorem MatrixTape.BrentExact.exists_normalized_t_le_two_of_quadric_open
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (p:MvPolynomial (Fin 3) K) (hp:p≠0)
    (hno:∀ eta,MvPolynomial.eval eta p≠0→∀ c:Fin 6→K,
      (∀ i,quad c ((T.U i).mulVec eta)=0)→c=0)
    (q:MvPolynomial (Fin 3) K) (hq:q≠0)
    (hnW:∀ a,MvPolynomial.eval a q≠0→∀ c:Fin 6→K,
      (∀ i,quad c ((T.W i).mulVec a)=0)→c=0) :
    ∃ eta:Fin 3→K,∃ c:I→K,∃ hT:(T.rescaleU c).BrentExact,
      eta≠0∧MvPolynomial.eval eta p≠0∧(∀ i,c i≠0)∧
      1∈(T.rescaleU c).maskSpace eta∧
      (∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
        (∀ i,(T.rescaleU c).maskLin eta u i*(T.rescaleU c).beta B i=0)→B=0)∧
      MMRank.MatrixDirectionGeneric (T.rescaleU c).U eta∧
      MatrixPairProjectionGeneric (T.rescaleU c).V eta∧
      (∀ G:Finset I,Module.finrank K (evalOn (activeU (T.rescaleU c) G) eta).range≤2→
        ∀ x:Fin 3→K,Module.finrank K (evalOn (activeU (T.rescaleU c) G) x).range≤2)∧
      (∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV (T.rescaleU c) G)) eta).range≤1→
        ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV (T.rescaleU c) G)) x).range≤1)∧
      (∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV (T.rescaleU c) G)) eta).range=0→
        traceAnnihilator (activeV (T.rescaleU c) G)=⊥)∧
      (∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV (T.rescaleU c) G)) eta).range≤2→
        ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV (T.rescaleU c) G)) x).range≤2)∧
      Module.finrank K (hT.secondResponseSpace eta)≤5∧
      Module.finrank K ((T.rescaleU c).conductorE eta)≤5∧
      Module.finrank K (productSpan ((T.rescaleU c).maskSpace eta) ((T.rescaleU c).maskSpace eta))=6∧
      Module.finrank K ((T.rescaleU c).secondZ eta)≤2 := by
  obtain ⟨r,hr,hLow⟩:=T.traceAnnihilator_evalLow_open
  obtain ⟨s,hs,hPlane⟩:=T.traceAnnihilator_evalPlane_open
  have hg (eta:Fin 3→K) (he:MvPolynomial.eval eta (p*r*s)≠0)
      (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) : ∃ i,conicEquation (A.symm ((T.U i).mulVec eta))≠0 := by
    simp only [map_mul] at he
    have hh:=no_quadric_no_smooth_gauge T eta (hno eta (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp he).1).1) A
    simpa [conicEquation,pow_two] using hh
  obtain ⟨eta,c,hT,heta,hprs,hc,h1,hnz,hdir,hgen,hgood,hl,he,ht⟩:=
    M3Integration.MatrixTape.BrentExact.exists_normalized_t_le_three_of_open_no_conic h hI (p*r*s) (mul_ne_zero (mul_ne_zero hp hr) hs) hg
  simp only [map_mul] at hprs
  have hp':MvPolynomial.eval eta p≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprs).1).1
  have hr':MvPolynomial.eval eta r≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprs).1).2
  have hs':MvPolynomial.eval eta s≠0:=(mul_ne_zero_iff.mp hprs).2
  obtain ⟨hline,hzero⟩:=hLow eta hr'
  have hplane:=hPlane eta hs'
  have hm2:=no_quadric_rescaleU_productSpan_six T eta c hc (hno eta hp')
  have hW (i:I):(T.rescaleU c).W i≠0:=by
    have hmin:=hT.isMinimal_of_card_eq21 hI
    intro hz
    apply hmin.no_zero_product i
    intro p q q' s s' p'
    simp [hz]
  have hV (i:I):(T.rescaleU c).V i≠0:=by
    have hmin:=hT.isMinimal_of_card_eq21 hI
    intro hz
    apply hmin.no_zero_product i
    intro p q q' s s' p'
    simp [hz]
  have ht2:Module.finrank K ((T.rescaleU c).secondZ eta)≤2:=by
    by_contra! hbad
    have ht3:Module.finrank K ((T.rescaleU c).secondZ eta)=3:=by omega
    let Z:=(T.rescaleU c).secondZ eta
    change Module.finrank K Z=3 at ht3
    have hZ:Z≠⊥:=by intro hz;change Module.finrank K Z=3 at ht3;rw [hz,finrank_bot] at ht3;omega
    have hProd:=hT.secondSubcode_product_hopf eta heta h1 hnz Z le_rfl hZ
    have hq5:5≤Module.finrank K (productSpan ((T.rescaleU c).maskSpace eta) Z):=by omega
    by_cases hD:(T.rescaleU c).conductorD eta=⊥
    · exact hT.second_three_impossible_d0 hI eta heta h1 hnz hgen hV hW ht3 hq5 hm2 hline hzero hD q hq (no_quadric_W_rescaleU T c hc q hnW)
    · obtain ⟨S⟩:=hT.second_three_station_data eta heta h1 hnz (by omega) hD
      exact hT.second_three_impossible_d1 hI eta heta h1 hnz hgen hV hW ht3 hq5 hm2 hline hzero S
  exact ⟨eta,c,hT,heta,hp',hc,h1,hnz,hdir,hgen,hgood,hline,hzero,hplane,hl,he,hm2,ht2⟩

#print axioms quad_eq_monomial_sum
#print axioms no_quadric_W_rescaleU
#print axioms MatrixTape.BrentExact.exists_normalized_t_le_two_of_quadric_open
end M3Integration
