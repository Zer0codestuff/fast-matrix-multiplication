import SupportedPencilSplit
/-! An actual old rank-one member of a split binary pencil is one of its
two physical endpoints. The other endpoint has different row and column. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms
variable {K P S : Type*} [Field K] [Fintype P] [Fintype S]

theorem outer_scaled_lines730 (a0 a:P→K) (r0 r:S→K)
    (ha0:a0≠0) (ha:a≠0) (hr0:r0≠0) (hr:r≠0)
    (c:K) (hc:c≠0)
    (he:Matrix.vecMulVec a0 r0=c • Matrix.vecMulVec a r) :
    K∙a0=K∙a ∧ K∙r0=K∙r:=by
  have hec:Matrix.vecMulVec a0 r0=Matrix.vecMulVec (c • a) r:=by
    rw [he]
    ext i j
    simp [Matrix.vecMulVec_apply,mul_assoc]
  have her:Matrix.vecMulVec r0 a0=Matrix.vecMulVec (c • r) a:=by
    have hh:=congrArg Matrix.transpose he
    rw [Matrix.transpose_vecMulVec,Matrix.transpose_smul,Matrix.transpose_vecMulVec] at hh
    rw [hh]
    ext i j
    simp [Matrix.vecMulVec_apply,mul_assoc]
  constructor
  · have hh:=congrArg (fun M:Matrix P S K=>M.mulVecLin.range) hec
    rw [outer_range_eq_point a0 r0 hr0,outer_range_eq_point (c • a) r hr,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)] at hh
    exact hh
  · have hh:=congrArg (fun M:Matrix S P K=>M.mulVecLin.range) her
    rw [outer_range_eq_point r0 a0 ha0,outer_range_eq_point (c • r) a ha,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)] at hh
    exact hh

theorem split_other_endpoint730 (E:Submodule K (Matrix P S K))
    (a0 a b:P→K) (r0 r s:S→K)
    (ha0:a0≠0) (hr0:r0≠0) (ha:a≠0) (hb:b≠0) (hr:r≠0) (hs:s≠0)
    (hab:K∙a≠K∙b) (hrs:K∙r≠K∙s)
    (hspan:E=K∙Matrix.vecMulVec a r⊔K∙Matrix.vecMulVec b s)
    (h0:Matrix.vecMulVec a0 r0∈E) :
    ∃ a1:P→K,∃ r1:S→K,a1≠0∧r1≠0∧
      K∙a1≠K∙a0∧K∙r1≠K∙r0∧Matrix.vecMulVec a1 r1∈E:=by
  classical
  have h0' := h0
  rw [hspan] at h0'
  obtain ⟨X,hX,Y,hY,hXY⟩:=Submodule.mem_sup.mp h0'
  obtain ⟨x,hx⟩:=Submodule.mem_span_singleton.mp hX
  obtain ⟨y,hy⟩:=Submodule.mem_span_singleton.mp hY
  have he:Matrix.vecMulVec a0 r0=x • Matrix.vecMulVec a r+y • Matrix.vecMulVec b s:=by
    rw [hx,hy]
    exact hXY.symm
  have hnon:Matrix.vecMulVec a0 r0≠0:=by
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha0
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hr0
    intro hz
    have hh:=congrFun (congrFun hz p) q
    exact mul_ne_zero hp hq (by simpa [Matrix.vecMulVec_apply] using hh)
  by_cases hx0:x=0
  · have hy0:y≠0:=by
      intro hz
      apply hnon
      simpa [hx0,hz] using he
    have he':Matrix.vecMulVec a0 r0=y • Matrix.vecMulVec b s:=by simpa [hx0] using he
    obtain ⟨ea,er⟩:=outer_scaled_lines730 a0 b r0 s ha0 hb hr0 hs y hy0 he'
    refine ⟨a,r,ha,hr,?_,?_,?_⟩
    · rwa [ea]
    · rwa [er]
    · rw [hspan]
      exact (show K∙Matrix.vecMulVec a r≤_ from le_sup_left) (Submodule.mem_span_singleton_self _)
  · by_cases hy0:y=0
    · have he':Matrix.vecMulVec a0 r0=x • Matrix.vecMulVec a r:=by simpa [hy0] using he
      obtain ⟨ea,er⟩:=outer_scaled_lines730 a0 a r0 r ha0 ha hr0 hr x hx0 he'
      refine ⟨b,s,hb,hs,?_,?_,?_⟩
      · rw [ea]; exact hab.symm
      · rw [er]; exact hrs.symm
      · rw [hspan]
        exact (show K∙Matrix.vecMulVec b s≤_ from le_sup_right) (Submodule.mem_span_singleton_self _)
    · have hlinea:K∙(x • a)=K∙a:=Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hx0) a
      have hlineb:K∙(y • b)=K∙b:=Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hy0) b
      have hlic:LinearIndependent K (![x • a,y • b]:Fin 2→P→K):=
        independent_of_distinct_lines (smul_ne_zero hx0 ha) (smul_ne_zero hy0 hb) (by rwa [hlinea,hlineb])
      have hlir:=independent_of_distinct_lines hr hs hrs
      have hh:=outer_sum_rank_ge_two (x • a) (y • b) r s hlic hlir
      have he':Matrix.vecMulVec a0 r0=Matrix.vecMulVec (x • a) r+Matrix.vecMulVec (y • b) s:=by
        rw [he]
        ext i j
        simp [Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
      rw [←he'] at hh
      have hl:(Matrix.vecMulVec a0 r0).rank=1:=by
        rw [←Matrix.finrank_range_mulVecLin,outer_range_eq_point a0 r0 hr0,finrank_span_singleton ha0]
      omega

#print axioms outer_scaled_lines730
#print axioms split_other_endpoint730
end M3Low223
