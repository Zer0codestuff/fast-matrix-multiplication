import SevenNativeExtra627
/-! Exactly which known extra is pure is controlled by the mixed
old overlap, using only physical incidence and reciprocal products. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

include Q in
theorem e_in_O:E.e∈P.I\P.Lmiss:=Q.hOsub (by rw [E.hO];simp)
include Q in
theorem f_in_O:E.f∈P.I\P.Lmiss:=Q.hOsub (by rw [E.hO];simp)

theorem extra_e_nonpure_iff (h:S.BrentExact):S.W E.e∉pointBank Q.M.t↔Q.M.l=E.l1:=by
  constructor
  · intro hn
    have hl:=Q.nonpure_extra_mixed_row h P.a0 P.r0 P.ha0 P.hr0
      (by rw [P.hC0];exact P.hC03) E.e Q.e_in_O (P.hC0.symm▸E.heC0) hn
    rw [P.hC0] at hl
    exact E.hC0_overlap _ Q.M.hl hl
  · intro hl hpure
    exact Q.pure_extra_kills_overlap h P.a0 P.r0 P.ha0 P.hr0
      (by rw [P.hC0];exact P.hC03) E.e (P.hC0.symm▸E.heC0)
      (by rw [P.hC0,hl];exact E.hl1C0) (by rw [hl];exact E.hne1) hpure

theorem extra_f_nonpure_iff (h:S.BrentExact):S.W E.f∉pointBank Q.M.t↔Q.M.l=E.l2:=by
  constructor
  · intro hn
    have hl:=Q.nonpure_extra_mixed_row h P.a1 P.r1 P.ha1 P.hr1
      (by rw [P.hC1];exact P.hC13) E.f Q.f_in_O (P.hC1.symm▸E.hfC1) hn
    rw [P.hC1] at hl
    exact E.hC1_overlap _ Q.M.hl hl
  · intro hl hpure
    exact Q.pure_extra_kills_overlap h P.a1 P.r1 P.ha1 P.hr1
      (by rw [P.hC1];exact P.hC13) E.f (P.hC1.symm▸E.hfC1)
      (by rw [P.hC1,hl];exact E.hl2C1) (by rw [hl];exact E.hne2) hpure

theorem covered_extra_U_pure (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2):
    S.U E.e∈rowOnlyBank (K∙Q.M.b)∧S.U E.f∈rowOnlyBank (K∙Q.M.b):=by
  obtain ⟨he,hf⟩:=Q.covered_extras_zero hcov
  exact ⟨Q.pure_U_of_selector_zero h E.e Q.e_in_O he,Q.pure_U_of_selector_zero h E.f Q.f_in_O hf⟩

theorem selector_pairing_nonzero (h:S.BrentExact):dotProduct Q.p P.a≠0:=by
  classical
  intro hz
  let C:=Matrix.vecMulVec P.a P.r
  let A:=Q.test
  have hγ:S.gamma C P.X≠0:=by
    have hm:P.X∈activeSlice S C:=P.hL.symm▸P.hX
    simpa [C,activeSlice] using hm
  have hh:=h.mul_cycleAC A C
  have hkill:∀i≠P.X,S.gamma C i*S.alpha A i=0:=by
    intro i hi
    by_cases hI:i∈P.I
    · have hzero:S.gamma C i=0:=by
        rw [show C=Matrix.vecMulVec P.a P.r from rfl,gamma_outer_wRow,P.hplane i hI,zero_dotProduct]
      rw [hzero,zero_mul]
    · have hzero:S.alpha A i=0:=by
        apply Q.hs
        intro hm
        rcases Finset.mem_insert.mp hm with he|hm
        · exact hi he
        · have hs:P.Lmiss∪(P.I\P.Lmiss)=P.I:=Finset.union_sdiff_of_subset (P.hsub.trans P.hsub_I5)
          rw [hs] at hm
          exact hI hm
      rw [hzero,mul_zero]
  have hsum:∑i,(S.gamma C i*S.alpha A i)•S.V i=(S.gamma C P.X*S.alpha A P.X)•S.V P.X:=by
    apply Finset.sum_eq_single P.X
    · intro i hi hne;rw [hkill i hne,zero_smul]
    · simp
  rw [hsum] at hh
  have hAC:A*C=0:=by
    change Matrix.vecMulVec D.q Q.p*Matrix.vecMulVec P.a P.r=0
    rw [Matrix.vecMulVec_mul_vecMulVec,hz,zero_smul,Matrix.vecMulVec_zero]
  rw [hAC,show S.alpha A P.X=1 from Q.hx,mul_one] at hh
  have hV:S.V P.X≠0:=minimal_U_nonzero (exact_minimal21 h.rotate (by simp)) P.X
  exact hV ((smul_eq_zero.mp hh).resolve_left hγ)

end SevenBase627
#print axioms SevenBase627.extra_e_nonpure_iff
#print axioms SevenBase627.extra_f_nonpure_iff
#print axioms SevenBase627.covered_extra_U_pure
#print axioms SevenBase627.selector_pairing_nonzero
end M3Low627
