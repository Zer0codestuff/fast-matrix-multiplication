import H5ExtraUQuotient

/-! Native rank-one root group must be active low whenever every
ordinary literal V lies in a fixed bank meeting its native rowbank
in at most one dimension. Optional exceptional ordinary U groups
are deleted by a quotient injective on the native columnbank. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem beta_frob_transpose (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (B:MatThree F) (i:I):T.beta B i=frobToDual B.transpose (T.V i) := by
  rw [frobToDual_apply_all]
  change (∑j:Fin 3,∑k:Fin 3,B j k*T.V i k j)=(∑j:Fin 3,∑k:Fin 3,B k j*T.V i j k)
  exact Finset.sum_comm

theorem root_group_projected_release
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (a s:Fin 3→F) (ha:a≠0) (hs:s≠0) (S E:Submodule F (MatThree F))
    (hMeet:Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))≤1)
    (hDisj:E⊓(rootColumnBankLin a).range=⊥)
    (ordinary extra own:Finset I) (v:MatThree F)
    (hsupp:∀i,T.gamma (Matrix.vecMulVec a s) i≠0→i∈ordinary∨i∈extra∨i∈own)
    (hOrd:∀i∈ordinary,T.V i∈S) (hExtra:∀i∈extra,T.U i∈E)
    (hOwn:∀i∈own,T.U i∈F∙v):False := by
  let pi:=E.mkQ
  have hp:Function.Injective (pi.comp (rootColumnBankLin a)):=extraU_quotient_injective a ha E hDisj
  obtain ⟨B,hB,hRank⟩:=root_native_independent_probe_outputs S s a hs pi hp hMeet
  apply root_support_projected_test_release T h (Matrix.vecMulVec a s) B pi (pi v) ordinary extra own hRank hsupp
  · intro i hi j
    rw [beta_frob_transpose]
    exact (mem_frobNormalBank_all _ _).mp (hB j) _ (hOrd i hi)
  · intro i hi
    simpa [pi,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using hExtra i hi
  · intro i hi
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hOwn i hi)
    exact Submodule.mem_span_singleton.mpr ⟨c,by rw [←map_smul,hc]⟩

set_option pp.fullNames true
#print axioms beta_frob_transpose
#print axioms root_group_projected_release
end M3Integration
