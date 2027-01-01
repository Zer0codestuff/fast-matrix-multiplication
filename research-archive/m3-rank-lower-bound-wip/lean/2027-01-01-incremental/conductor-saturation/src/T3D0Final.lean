import GenericInputPairOpen
import NativeD0PairConic
import ThreeSmallRowTerminal
import T3RankFiveResponse
/-! Native t=3 impossible with first-conductor zero, on the full generic
no-quadric locus. No GRS or ordinary sharp-four capacity. The no-quadric
polynomial for W is an explicit upstream premise, independent of the
second-conductor argument. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.second_three_impossible_d0
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0) (hW:∀ i,T.W i≠0)
    (ht:Module.finrank K (T.secondZ eta)=3)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥)
    (hD:T.conductorD eta=⊥)
    (p:MvPolynomial (Fin 3) K) (hp:p≠0)
    (hno:∀ a,MvPolynomial.eval a p≠0→∀ c:Fin 6→K,
      (∀ i,∑ j,quadraticMonomials ((T.W i).mulVec a) j*c j=0)→c=0) : False := by
  have hlow:=h.second_three_response_le_four hI eta heta h1 hnz hgen hV hW ht hq hm2 hline hzeroEval
  have hU (i:I):(T.U i).mulVec eta≠0:=by
    intro hz
    obtain ⟨u,hu⟩:=h1
    have hh:=congrFun hu i
    rw [T.maskLin_dot,hz,dotProduct_zero] at hh
    exact zero_ne_one hh
  obtain ⟨q,hq',hgood⟩:=mask_ratio_of_pair_poly_open T eta hU
  obtain ⟨r,hr,hcross⟩:=cross_open_from_open p hp
  have hpair : ∀ u v,Module.finrank K ((h.secondRowMap eta u).range⊔(h.secondRowMap eta v).range:
      Submodule K (T.secondZ eta→ₗ[K](Fin 3→K)))≤3 := by
    apply generic_pair_dim_le_three_everywhere (h.secondRowFamily eta) (q*r) (mul_ne_zero hq' hr)
    intro x hx
    rw [map_mul] at hx
    obtain ⟨hm,hn,hg⟩:=hgood x (mul_ne_zero_iff.mp hx).1
    obtain ⟨hpa,ha0⟩:=hcross x (mul_ne_zero_iff.mp hx).2
    let u:=firstInput x
    let v:=secondInput x
    let a:=rowCross3 u v
    obtain ⟨h0,h1'⟩:=rowCross3_nonzero_duals u v ha0
    obtain ⟨hua,hva⟩:=rowCross3_ann u v
    exact h.native_partial_no_four_d0 hI eta u v a heta hm hn h0 h1' hg hD hua hva (hno a hpa)
  obtain ⟨H,hH,hrow⟩:=h.secondRowFamily_small_total eta heta h1 hnz ht hpair
  have hhigh:=h.second_small_row_response_ge_five eta heta h1 hnz ht H hH hrow
  omega

#print axioms MatrixTape.BrentExact.second_three_impossible_d0
end M3Foundation
