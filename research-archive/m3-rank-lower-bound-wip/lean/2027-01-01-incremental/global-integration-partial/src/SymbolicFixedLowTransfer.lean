import SymbolicWordGroundZero
import SymbolicFixedConicLiteral
import ZeroStationFixedAllLow
import SymbolicInactiveBank

/-! Transfer a fixed all-low symbolic active pattern to a single
actual normalized generic ground source. The implication needs no
rank preservation for active zeros: polynomial coefficient zeros
hold identically and rescaling preserves that zero set. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_allLow_ground_contradiction
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hnone:∀ G:Finset I,¬ CAtom T G)
    (hd:P.d=3) (he:P.e=5) (hLow:∀ i,symbolicZeroStationWord P hd i≠0→literalLowU T i) : False := by
  have hEmpty:cAtoms T=∅:=by ext G;simp [mem_cAtoms,hnone G]
  have hAt:(cAtoms T).card≤1:=by rw [hEmpty,Finset.card_empty];omega
  obtain ⟨eta,hη,hG⟩:=(P.dense_source hm hi hAt) 1 one_ne_zero
  obtain ⟨⟨c,u0,hc,⟨src⟩⟩,hp⟩:=hG
  let T':=T.rescaleU c
  obtain ⟨hd0,he0,_⟩:=P.normalized_dimensions eta hp c hc
  have hd':Module.finrank K (T'.conductorD eta)=3:=hd0.trans hd
  have he':Module.finrank K (T'.conductorE eta)=5:=he0.trans he
  have hnone':∀ G:Finset I,¬ CAtom T' G:=by
    intro G hG
    have hh:G∈cAtoms T':=(mem_cAtoms T' G).mpr hG
    rw [show T'=T.rescaleU c from rfl,(rescaleU_cAtoms T c hc).1] at hh
    exact hnone G ((mem_cAtoms T G).mp hh)
  apply actual_no_zeroStation_fixed_allLow src.hm src.hI eta u0 src.heta src.hn
    src.hdir src.hcol src.hray src.hnz hd' he' hnone'
  intro i hactive
  have hword:=symbolic_active_transfer P hd eta hp c hc hd' i hactive
  obtain ⟨p,hp',hU⟩:=hLow i hword
  refine ⟨p,hp',?_⟩
  change (c i)⁻¹ • T.U i∈pointBank p
  exact Submodule.smul_mem _ _ hU

set_option pp.fullNames true
#print axioms symbolic_allLow_ground_contradiction
end M3Integration
