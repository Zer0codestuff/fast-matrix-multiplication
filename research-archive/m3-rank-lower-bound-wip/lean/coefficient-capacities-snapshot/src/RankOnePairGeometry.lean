import NativeFour
/-! Elementary rank-two obstruction for sums of independent physical
outer products. Shared column/row lines are the only way a difference of
two independent rank-one tests can still have rank one. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P S:Type*} [Field K] [Fintype P] [Fintype S]

theorem independent_of_distinct_lines {a b:P→K} (ha:a≠0) (hb:b≠0)
    (h:K∙a≠K∙b) : LinearIndependent K (![a,b]:Fin 2→P→K) := by
  apply linearIndependent_fin2.mpr
  refine ⟨hb,?_⟩
  intro c he
  change c • b=a at he
  apply h
  have hc:c≠0:=by intro hz; exact ha (by simpa [hz] using he.symm)
  have he' : b=c⁻¹ • a := by rw [← he,smul_smul,inv_mul_cancel₀ hc,one_smul]
  apply le_antisymm
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact Submodule.mem_span_singleton.mpr ⟨c,he⟩
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,he'.symm⟩

theorem outer_sum_rank_ge_two (a b:P→K) (r s:S→K)
    (ha:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hr:LinearIndependent K (![r,s]:Fin 2→S→K)) :
    2≤(Matrix.vecMulVec a r+Matrix.vecMulVec b s).rank := by
  obtain ⟨x,y,h1,h2,h3,h4⟩:=dual_pair r s hr
  let C:=Matrix.vecMulVec a r+Matrix.vecMulVec b s
  have hx : C.mulVec x=a := by
    change (Matrix.vecMulVec a r+Matrix.vecMulVec b s).mulVec x=a
    rw [Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
      dotProduct_comm r x,dotProduct_comm s x,h1,h2,one_smul,zero_smul,add_zero]
  have hy : C.mulVec y=b := by
    change (Matrix.vecMulVec a r+Matrix.vecMulVec b s).mulVec y=b
    rw [Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
      dotProduct_comm r y,dotProduct_comm s y,h3,h4,zero_smul,one_smul,zero_add]
  have hspan : Submodule.span K (Set.range (![a,b]:Fin 2→P→K))≤C.mulVecLin.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨x,hx⟩
    · exact ⟨y,hy⟩
  have hh:=Submodule.finrank_mono hspan
  rw [finrank_span_eq_card ha,Fintype.card_fin,Matrix.finrank_range_mulVecLin] at hh
  exact hh

theorem common_line_of_outer_sub_rank_le_one (a b:P→K) (r s:S→K)
    (ha:a≠0) (hb:b≠0) (hr:r≠0) (hs:s≠0) (c:K) (hc:c≠0)
    (h:(Matrix.vecMulVec a r-c • Matrix.vecMulVec b s).rank≤1) :
    K∙a=K∙b ∨ K∙r=K∙s := by
  classical
  by_contra! hn
  have hli:=independent_of_distinct_lines ha hb hn.1
  have hli' : LinearIndependent K (![a,(-c) • b]:Fin 2→P→K) := by
    have hc' : -c≠0:=neg_ne_zero.mpr hc
    have hline : K∙((-c) • b)=K∙b:=Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc') b
    apply independent_of_distinct_lines ha (smul_ne_zero hc' hb)
    rw [hline]
    exact hn.1
  have hlir:=independent_of_distinct_lines hr hs hn.2
  have hh:=outer_sum_rank_ge_two a ((-c) • b) r s hli' hlir
  have he : Matrix.vecMulVec a r+Matrix.vecMulVec ((-c) • b) s=
    Matrix.vecMulVec a r-c • Matrix.vecMulVec b s := by
    ext p q
    simp [Matrix.vecMulVec_apply]
    ring
  rw [he] at hh
  omega

theorem outer_mixed_three_rank_ge_two
    (a b:P→K) (r s:S→K) (mu nu:K) (hnu:nu≠0)
    (ha:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hr:LinearIndependent K (![r,s]:Fin 2→S→K)) :
    2≤(Matrix.vecMulVec a r+mu • Matrix.vecMulVec b r+nu • Matrix.vecMulVec b s).rank := by
  obtain ⟨x,y,h1,h2,h3,h4⟩:=dual_pair r s hr
  let C:=Matrix.vecMulVec a r+mu • Matrix.vecMulVec b r+nu • Matrix.vecMulVec b s
  have hx : C.mulVec x=a+mu • b := by
    change (Matrix.vecMulVec a r+mu • Matrix.vecMulVec b r+nu • Matrix.vecMulVec b s).mulVec x=_
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,
      dotProduct_comm r x,dotProduct_comm s x,h1,h2,one_smul,zero_smul,smul_zero,add_zero]
  have hy : C.mulVec y=nu • b := by
    change (Matrix.vecMulVec a r+mu • Matrix.vecMulVec b r+nu • Matrix.vecMulVec b s).mulVec y=_
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,
      dotProduct_comm r y,dotProduct_comm s y,h3,h4,one_smul,zero_smul,smul_zero,zero_add]
  have hb : b∈C.mulVecLin.range := by
    refine ⟨nu⁻¹ • y,?_⟩
    rw [map_smul]
    change nu⁻¹ • C.mulVec y=b
    rw [hy,smul_smul,inv_mul_cancel₀ hnu,one_smul]
  have ha' : a∈C.mulVecLin.range := by
    have hh : a+mu • b∈C.mulVecLin.range:=⟨x,hx⟩
    have hsub := C.mulVecLin.range.sub_mem hh (C.mulVecLin.range.smul_mem mu hb)
    simpa using hsub
  have hspan : Submodule.span K (Set.range (![a,b]:Fin 2→P→K))≤C.mulVecLin.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ha'
    · exact hb
  have hh:=Submodule.finrank_mono hspan
  rw [finrank_span_eq_card ha,Fintype.card_fin,Matrix.finrank_range_mulVecLin] at hh
  exact hh

theorem scalar_of_equal_line {a b:P→K} (hb:b≠0) (h:K∙a=K∙b) :
    ∃ c:K,c≠0∧b=c • a := by
  have hm : b∈K∙a := by rw [h]; exact Submodule.subset_span (by simp)
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  refine ⟨c,?_,hc.symm⟩
  intro hz
  exact hb (by simpa [hz] using hc.symm)

#print axioms outer_sum_rank_ge_two
#print axioms common_line_of_outer_sub_rank_le_one
#print axioms outer_mixed_three_rank_ge_two
end M3Native
