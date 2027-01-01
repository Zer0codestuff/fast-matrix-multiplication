import ThreeConductorFibreClosure
import InactiveBetaRestriction
import SplitProportionalGroup
/-! Native t=3 response dimension cannot equal five (q=5 or6) on the
full generic mask-square locus. The high-fibre proof is shared and
all inactive labels compress into one rank-three split summand. -/
namespace M3Foundation
open M3Conductor M3Native Module
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.second_three_response_le_four
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0) (hW:∀ i,T.W i≠0)
    (ht:Module.finrank K (T.secondZ eta)=3)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥) :
    Module.finrank K (h.secondResponseSpace eta)≤4 := by
  classical
  have hbudget:=h.secondResponse_budget eta
  rw [hI,hm2,Fintype.card_fin] at hbudget
  by_contra! hbad
  have hl:Module.finrank K (h.secondResponseSpace eta)=5:=by omega
  have hexact : Fintype.card (Fin 3)*Module.finrank K (h.secondResponseSpace eta)+
      Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=Fintype.card I := by rw [hI,hm2,hl,Fintype.card_fin]
  let Z:=T.secondZ eta
  let b:=secondEvalForm Z
  let R:=h.secondResponseSpace eta
  have hcols (i:I) (p:Fin 3):(fun s=>T.W i s p)∈responseFibre R (b i):= h.W_columns_in_exact_response_fibre eta hexact i p
  have hcap (H:Submodule K (Module.Dual K Z)) (hH:Module.finrank K H≤2) (G:Finset I)
      (hG:∀ i∈G,b i∈H):G.card≤6+Module.finrank K H :=
    h.secondEvalGroup_capacity hI eta heta h1 hnz ht H hH G hG (hline G) (hzeroEval G)
  have hlow:=h.response_fibre_no_high_three hI hW R hl b hcols hcap
  let G:=Finset.univ.filter (fun i:I=>secondInactive T eta i)
  have hActive (i:I) (hi:i∉G):(T.W i).rank≤1 := by
    apply hlow i
    intro hz
    apply hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun z=>?_⟩
    exact LinearMap.congr_fun hz z
  have hprop (i j:I) (hi:i∈G) (hj:j∈G):∃ c:K,T.V i=c•T.V j := by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp
      (h.inactive_literal_proportional eta heta hgen hV hq i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    exact ⟨c,hc.symm⟩
  by_cases hG:G.Nonempty
  · obtain ⟨j,hj⟩:=hG
    have hbnd:=h.rotate.split_proportional_group_bound G (T.V j) (fun i hi=>hprop i j hi hj) hActive
    simp only [Fintype.card_fin,hI] at hbnd
    omega
  · have hbnd:=h.rotate.split_proportional_group_bound G (0:Matrix (Fin 3) (Fin 3) K)
      (fun i hi=>False.elim (hG ⟨i,hi⟩)) hActive
    simp only [Fintype.card_fin,hI] at hbnd
    omega

#print axioms MatrixTape.BrentExact.second_three_response_le_four
end M3Foundation
