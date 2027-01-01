import MixedBankIntersection627
import RankFiveSliceObstruction
/-! Mixed covered selector support-five: row proportionality is excluded
directly by the already verified common-row two-test bound. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem covered_row_distinct (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice S.rotate (Matrix.vecMulVec a r)).card=3)
    (hl:Q.M.l∈activeSlice S.rotate (Matrix.vecMulVec a r)):
    r∉K∙Q.p:=by
  classical
  intro hn
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hn
  have hcn:c≠0:=by intro hz;apply hr;simpa [hz] using hc.symm
  have hq:D.q≠0:=fun hz=>D.hq (congrFun hz D.j0)
  let q':Vec3 K:=c⁻¹•D.q
  have hq':q'≠0:=smul_ne_zero (inv_ne_zero hcn) hq
  have he:Matrix.vecMulVec q' r=Q.test:=by
    change Matrix.vecMulVec (c⁻¹•D.q) r=Matrix.vecMulVec D.q Q.p
    rw [←hc,scaled_outer730,inv_mul_cancel₀ hcn,one_smul]
  have hdis:K∙q'≠K∙a:=by
    intro he'
    rw [show K∙q'=K∙D.q from Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hcn)) D.q] at he'
    have hV:S.V Q.M.l∈pointBank a:=by
      have hh:=rankOne_support3_bank h.rotate a r ha hr (by simp) h3
      rw [←hh];exact activeU_mem S.rotate _ _ hl
    have hV':S.V Q.M.l∈pointBank D.q:=by
      intro j
      rw [he']
      exact hV j
    exact Q.hl ((projectedWord730_zero_iff S D.q Q.p D.j0 D.hq Q.M.l).mpr (Or.inr hV'))
  have hG5:Q.G.card=5:=(Q.covered_support h hcov).2
  have hsub:Q.G\activeSlice S.rotate (Matrix.vecMulVec a r)⊆Q.G.erase Q.M.l:=by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun he=>(Finset.mem_sdiff.mp hi).2 (he.symm▸hl),(Finset.mem_sdiff.mp hi).1⟩
  have h4:=Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem Q.hlG,hG5] at h4
  exact common_row_two_tests_impossible730 h.rotate (by simp) a q' r ha hq' hr hdis h3
    (by rw [he];exact h4)


end SevenBase627
#print axioms SevenBase627.covered_row_distinct
end M3Low627
