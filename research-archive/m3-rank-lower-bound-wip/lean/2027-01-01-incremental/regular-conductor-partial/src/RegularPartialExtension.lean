import RegularActualBlockRank
import RegularPartialSkewDefect
import RegularPartialFrame
/-! Genuine extension criterion for a selected punctured word:
if its native skew defects vanish, the normalized representative
gives a full second-conductor word. With t=1 it must be proportional
to the original word. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem partial_word_extends_of_zero_skew
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hn:∀ i,T.maskLin eta u0 i=1)
    (hSkew:∀ u v i,partialSkewWord T eta G hB w u v i=0):
    ∃ z:T.secondZ eta,restrictedSecondWord T eta G z=w:=by
  let z:I→K:=T.betaLin (PartialRep T eta G hB u0 w).val
  have hz:z∈T.secondZ eta:=by
    rintro m ⟨u,rfl⟩
    refine ⟨(PartialRep T eta G hB u w).val,(PartialRep T eta G hB u w).property,?_⟩
    funext i
    have hh:=hSkew u u0 i
    change T.maskLin eta u i*T.beta (PartialRep T eta G hB u0 w).val i-
      T.maskLin eta u0 i*T.beta (PartialRep T eta G hB u w).val i=0 at hh
    rw [hn,one_mul] at hh
    exact (sub_eq_zero.mp hh).symm
  refine ⟨⟨z,hz⟩,?_⟩
  apply Subtype.ext
  funext i
  change T.beta (PartialRep T eta G hB u0 w).val i.val=w.val i
  rw [partialRep_beta,hn,one_mul]

theorem partial_word_prop_original_of_zero_skew
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (z:T.secondZ eta) (hz:z.val≠0) (ht:Module.finrank K (T.secondZ eta)=1)
    (hn:∀ i,T.maskLin eta u0 i=1)
    (hSkew:∀ u v i,partialSkewWord T eta G hB w u v i=0):
    w∈K∙restrictedSecondWord T eta G z:=by
  obtain ⟨z',hz'⟩:=partial_word_extends_of_zero_skew T eta u0 G hB w hn hSkew
  have hEq:K∙z.val=T.secondZ eta:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr z.property) (by rw [finrank_span_singleton hz,ht])
  have hm:z'.val∈K∙z.val:=hEq.symm ▸ z'.property
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  rw [←hz']
  apply Subtype.ext
  funext i
  exact congrFun hc i.val

#print axioms partial_word_extends_of_zero_skew
#print axioms partial_word_prop_original_of_zero_skew
end M3Atoms
