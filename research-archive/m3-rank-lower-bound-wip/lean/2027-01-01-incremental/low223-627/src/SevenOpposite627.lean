import OppositeIncidence627
/-! In a covered mixed plane the new slots are cut from the
unknown bank, except possibly the opposite station solo.
All incidence is literal. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E) (A:OppositeData627 E)

theorem opposite_nonzero_on_new_bank (h:S.BrentExact) (hn:dotProduct A.r Q.M.t≠0):
    ∃i∈P.I\P.Lmiss,i∈A.L:=by
  classical
  by_contra! hno
  let C:=Matrix.vecMulVec A.a A.r
  let F:=tracePairLin C
  have hker:activeU S.rotate.rotate (P.I\P.Lmiss)≤LinearMap.ker F:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change S.gamma C i.val=0
    by_contra hn'
    have hm:i.val∈activeSlice S C:=by
      simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hn'
    exact hno i.val i.property (A.hL▸hm)
  have ht:pointBank Q.M.t≤activeU S.rotate.rotate (P.I\P.Lmiss):=by
    rw [Q.M.hWspan];exact le_sup_left
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord A.ha
  let s:Vec3 K:=Pi.single j 1
  have hs:dotProduct s A.a≠0:=by simpa [s,dotProduct_comm,single_dotProduct] using hj
  have hz:=hker (ht (pointBank_outer730 Q.M.t s))
  change tracePairLin (Matrix.vecMulVec A.a A.r) (Matrix.vecMulVec Q.M.t s)=0 at hz
  rw [trace_outer_outer627] at hz
  exact (mul_ne_zero hn hs) hz

theorem f_native_cut (h:S.BrentExact) (h1:Q.M.l=E.l1)
    (hn:dotProduct A.r Q.M.t≠0):
    ∃j∈unknown627,Q.cut={A.X,j}:=by
  obtain ⟨i,hi,hiL⟩:=Q.opposite_nonzero_on_new_bank A h hn
  have hiD:i∉D.O:=fun hm=>A.hExtras _ hm hiL
  have hic:i∈Q.cut:=Finset.mem_sdiff.mpr ⟨hi,hiD⟩
  have hiI:i∈P.I:=(Finset.mem_sdiff.mp hi).1
  have he:i=A.X:=by
    by_contra hn'
    rcases A.hOtherCover i hiL hn' with hh|h'
    · exact Finset.disjoint_left.mp (P.other_misses_plane h A.hcross) hh hiI
    · exact Q.covered_missing_excluded h (Or.inl h1) i hiI h'
  exact Q.cut_if_X_present A h (Or.inl h1) (he▸hic)

include A in
theorem e_native_cut (h:S.BrentExact) (h2:Q.M.l=E.l2)
    (ht:K∙Q.M.t=K∙(vec2:Vec3 K)):
    Q.cut⊆unknown627:=by
  classical
  let C:=Matrix.vecMulVec A.a A.r
  let F:=tracePairLin C
  have hcol:pointBank Q.M.t≤LinearMap.ker F:=by
    rw [pointBank_line_eq627 _ _ ht]
    intro W hW
    obtain ⟨s,hs⟩:=pointBank_outer_exists vec2 W hW
    change tracePairLin C W=0
    rw [hs,show C=Matrix.vecMulVec A.a A.r from rfl,trace_outer_outer627,A.hAxis,zero_mul]
  have hl:Q.M.l∈activeSlice S.rotate (Matrix.vecMulVec P.a1 P.r1):=by
    rw [P.hC1,h2];exact E.hl2C1
  obtain ⟨c,hc,hW⟩:=Q.covered_Wmixed_literal h P.a1 P.r1 P.ha1 P.hr1
    (by rw [P.hC1];exact P.hC13) hl
  have hr:S.W Q.M.l∈LinearMap.ker F:=by
    change tracePairLin C (S.W Q.M.l)=0
    rw [hW,show C=Matrix.vecMulVec A.a A.r from rfl,trace_outer_outer627]
    simp [smul_dotProduct,A.hRow]
  have hker:activeU S.rotate.rotate (P.I\P.Lmiss)≤LinearMap.ker F:=by
    rw [Q.M.hWspan]
    exact sup_le hcol ((Submodule.span_singleton_le_iff_mem _ _).mpr hr)
  apply Q.cut_if_X_absent A h (Or.inr h2)
  intro hx
  have he:=hker (activeU_mem S.rotate.rotate _ A.X (Finset.mem_sdiff.mp hx).1)
  have hz:S.gamma C A.X=0:=he
  apply (show S.gamma C A.X≠0 from by
    have hm:A.X∈activeSlice S C:=A.hL.symm▸A.hX
    simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hm) hz

end SevenBase627
#print axioms SevenBase627.f_native_cut
#print axioms SevenBase627.e_native_cut
end M3Low627
