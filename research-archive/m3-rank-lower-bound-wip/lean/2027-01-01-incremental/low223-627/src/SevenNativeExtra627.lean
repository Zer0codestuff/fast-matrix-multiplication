import SevenCoveredIntersection627
/-! Exact seven mixed endpoint: if one known extra is not in the
native new column bank, its old A′ row identifies the mixed slot.
The reciprocal old triple then forces that extra nonpure when
its corresponding mixed old slot is active. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem rowbank_saturation627 {S:Tape730 (K:=K)} (h:S.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice S.rotate (Matrix.vecMulVec a r)).card=3)
    (i:Fin 21) (hi:S.W i∈rowOnlyBank (K∙r)):
    i∈activeSlice S.rotate (Matrix.vecMulVec a r):=by
  classical
  let G:=activeSlice S.rotate (Matrix.vecMulVec a r)
  have hall:∀j∈G,S.W j∈rowOnlyBank (K∙r):=by
    intro j hj
    exact rankOne_support3_transpose_bank h.rotate a r ha hr (by simp) h3 j hj
  by_contra hn
  have hc:=exact_point_capacity3 h.rotate.reverse.rotate (by simp) r hr (insert i G) (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    · exact hall _ hj)
  rw [Finset.card_insert_of_notMem hn,show G.card=3 from h3] at hc
  omega

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem nonpure_extra_mixed_row (h:S.BrentExact) (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice S.rotate (Matrix.vecMulVec a r)).card=3)
    (i:Fin 21) (hiO:i∈P.I\P.Lmiss) (hi:i∈activeSlice S.rotate (Matrix.vecMulVec a r))
    (hn:S.W i∉pointBank Q.M.t):
    Q.M.l∈activeSlice S.rotate (Matrix.vecMulVec a r):=by
  classical
  have hWL:S.W Q.M.l∈pointBank P.t:=by
    have hh:=rankOne_support3_bank h.rotate.rotate P.t P.b P.ht P.hb (by simp)
      (by rw [P.hmiss];exact P.hmiss3)
    rw [←hh];exact activeU_mem S.rotate.rotate _ _ (P.hmiss.symm▸Q.M.hl)
  obtain ⟨s,hs⟩:=pointBank_outer_exists P.t (S.W Q.M.l) hWL
  have hBank:S.W i∈pointBank Q.M.t⊔K∙S.W Q.M.l:=by
    rw [←Q.M.hWspan];exact activeU_mem S.rotate.rotate _ _ hiO
  obtain ⟨W,hW,N,hN,hEq⟩:=Submodule.mem_sup.mp hBank
  obtain ⟨v,hv⟩:=pointBank_outer_exists Q.M.t W hW
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hN
  have hcn:c≠0:=by
    intro hz;apply hn
    rw [hz,zero_smul] at hc
    rw [←hEq,←hc,add_zero]
    exact hW
  have hrow:S.W i∈rowOnlyBank (K∙r):=
    rankOne_support3_transpose_bank h.rotate a r ha hr (by simp) h3 i hi
  obtain ⟨u,hu⟩:=rowBank_outer627 r hr (S.W i) hrow
  have he:Matrix.vecMulVec Q.M.t v+c•Matrix.vecMulVec P.t s=Matrix.vecMulVec u r:=by
    rw [←hv,←hs,hc,hEq,hu]
  by_contra hnot
  have hsnot:s∉K∙r:=by
    intro hm
    apply hnot
    apply rowbank_saturation627 h a r ha hr h3
    rw [hs]
    intro j
    exact Submodule.smul_mem _ _ hm
  obtain ⟨z,hzr,hzs⟩:=row_separated_probe627 r s hr hsnot
  have hh:=congrArg (fun M:M3Low223.Mat3 (K:=K)=>M.mulVec z) he
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,hzr,zero_smul,zero_add,smul_smul] at hh
  have hmem:(c*dotProduct s z)•P.t∈K∙Q.M.t:=by
    have hn:(c*dotProduct s z)•P.t= -(dotProduct v z•Q.M.t):=
      eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hh)
    rw [hn]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hprop:P.t∈K∙Q.M.t:=(Submodule.smul_mem_iff _ (mul_ne_zero hcn hzs)).mp hmem
  exact line_not_mem_other P.t Q.M.t P.ht Q.M.ht (Ne.symm Q.M.htline) hprop

theorem pure_extra_kills_overlap (h:S.BrentExact) (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice S.rotate (Matrix.vecMulVec a r)).card=3)
    (i:Fin 21) (hi:i∈activeSlice S.rotate (Matrix.vecMulVec a r))
    (hl:Q.M.l∈activeSlice S.rotate (Matrix.vecMulVec a r)) (hne:i≠Q.M.l)
    (hpure:S.W i∈pointBank Q.M.t):False:=by
  obtain ⟨s,hs⟩:=pointBank_outer_exists Q.M.t (S.W i) hpure
  have hs0:s≠0:=by
    intro hz;apply minimal_U_nonzero (exact_minimal21 h.rotate.rotate (by simp)) i
    change S.W i=0
    rw [hs,hz,Matrix.vecMulVec_zero]
  have hcross:=atom_held_cross_zero h.rotate a r ha hr h3 i Q.M.l hi hl hne
  change S.V Q.M.l*S.W i=0 at hcross
  rw [hs,Matrix.mul_vecMulVec] at hcross
  have hz:(S.V Q.M.l).mulVec Q.M.t=0:=by
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hs0
    funext k
    have hh:=congrFun (congrFun hcross k) j
    exact (mul_eq_zero.mp (show ((S.V Q.M.l).mulVec Q.M.t) k*s j=0 from hh)).resolve_right hj
  have hβ:S.beta (Matrix.vecMulVec Q.M.t Q.M.b) Q.M.l≠0:=by
    have hm:Q.M.l∈activeSlice S.rotate.rotate (Matrix.vecMulVec Q.M.t Q.M.b):=by
      rw [Q.M.hsupport];simp
    simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.beta] using hm
  apply hβ
  rw [beta_outer_eval,hz,zero_dotProduct]

end SevenBase627
#print axioms rowbank_saturation627
#print axioms SevenBase627.nonpure_extra_mixed_row
#print axioms SevenBase627.pure_extra_kills_overlap
end M3Low627
