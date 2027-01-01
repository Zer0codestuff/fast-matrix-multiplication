import H5NativeExtension

/-! The optional excluded ordinary group has a native U-bank
disjoint from every exceptional columnbank, including infinity.
This is a fixed physical bank in the actual lifted chart. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Fintype I] [DecidableEq I]

theorem h5_lift_U_eval {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (e:SourceField K→+*L) (i:I) (hi:S.S.w i≠0):
    ((h5LiftTape T e).U i).mulVec (fun q=>e (symbolicSource K q))=
      e (S.sigma i) • h5LiftA S.S e (affineQuad (e (S.S.t (S.S.g i)))):=by
  rw [h5LiftA_affine]
  funext p
  have hh:=congrArg e (congrFun (S.hEval i hi) p)
  simp only [Pi.smul_apply,smul_eq_mul,map_mul] at hh
  change (∑q:Fin 3,e ((symbolicTape T).U i p q)*e (symbolicSource K q))=
    e (S.sigma i)*e (S.S.A (affineQuad (S.S.t (S.S.g i))) p)
  calc
    _=e (∑q:Fin 3,(symbolicTape T).U i p q*symbolicSource K q):=by simp only [map_sum,map_mul]
    _= _:=hh

theorem h5_lift_extra_bank {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (N:H5LeftNullData S.S.r) (hRank:(movingHankel6 S.S.r).rank=5)
    (e:SourceField K→+*L) (j:Fin S.S.n) (hj:(quinticPoly N.b).eval (S.S.t j)≠0):
    ∃E:Submodule L (MatThree L),
      (∀i∈activeGroup S.S.g S.S.w j,(h5LiftTape T e).U i∈E)∧
      (∀z:L,(quinticPoly (h5LeftNullMap e S.S.r N hRank).b).eval z=0→
        E⊓(rootColumnBankLin (h5LiftA S.S e (affineQuad z))).range=⊥)∧
      E⊓(rootColumnBankLin (h5LiftA S.S e (Pi.single 2 1))).range=⊥ := by
  let A:=h5LiftA S.S e
  let a:=A (affineQuad (e (S.S.t j)))
  let eta:Fin 3→L:=fun q=>e (symbolicSource K q)
  have ha:a≠0:=by
    intro hz
    have hh:=A.injective (hz.trans (map_zero A).symm)
    have h0:=congrFun hh 0
    simp [affineQuad] at h0
  have hOrd:(quinticPoly (h5LeftNullMap e S.S.r N hRank).b).eval (e (S.S.t j))≠0:=by
    change (quinticPoly (fun q=>e (N.b q))).eval (e (S.S.t j))≠0
    rw [quintic_map_eval]
    exact (map_ne_zero e).mpr hj
  have hSep(z:L)(hz:(quinticPoly (h5LeftNullMap e S.S.r N hRank).b).eval z=0):
      a∉L∙A (affineQuad z):=by
    intro he
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
    have h:=congrArg A.symm hc
    rw [map_smul,A.symm_apply_apply,A.symm_apply_apply] at h
    exact affine_quad_not_same_line _ _ (fun ht=>hOrd (by rw [ht];exact hz)) (Submodule.mem_span_singleton.mpr ⟨c,h⟩)
  have hInf:a∉L∙A (Pi.single 2 1):=by
    intro he
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
    have h:=congrArg A.symm hc
    rw [map_smul,A.symm_apply_apply,A.symm_apply_apply] at h
    exact affine_quad_not_infinity_line _ (Submodule.mem_span_singleton.mpr ⟨c,h⟩)
  by_cases hLow:j∈S.low
  · obtain ⟨i0,hg,hw,hlow⟩:=(S.lowSpec j).mp hLow
    have hi0:i0∈activeGroup S.S.g S.S.w j:=(activeGroup_mem _ _ _ _).mpr ⟨hg,hw⟩
    obtain ⟨p,hp,hP⟩:=symbolic_group_low_bank S.S S.sigma S.hsigma S.hEval j i0 hi0 hlow
    let p':Fin 3→L:=fun q=>e (sourceEmbedding K (p q))
    have hp':p'≠0:=by
      intro hz
      apply hp
      funext q
      exact (sourceEmbedding K).injective (e.injective (by simpa [p'] using congrFun hz q))
    have hP'(i:I)(hi:i∈activeGroup S.S.g S.S.w j):(h5LiftTape T e).U i∈(rootColumnBankLin p').range:=by
      apply (colbank_all_columns_iff p' _).mpr
      intro q
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hP i hi q)
      refine Submodule.mem_span_singleton.mpr ⟨e (sourceEmbedding K c),?_⟩
      funext k
      have hh:=congrArg (e.comp (sourceEmbedding K)) (congrFun hc k)
      simpa [p',Pi.smul_apply,smul_eq_mul,h5LiftTape,symbolicTape,MatrixTape.map,map_mul] using hh
    obtain ⟨b,hb⟩:=hP' i0 hi0
    have hh:=h5_lift_U_eval S e i0 hw
    rw [hg] at hh
    change (h5LiftTape T e).U i0 *ᵥ eta=e (S.sigma i0) • a at hh
    rw [←hb,show rootColumnBankLin p' b=Matrix.vecMulVec p' b from rfl,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hh
    have hcoef:dotProduct b eta≠0:=by
      intro hz
      rw [hz,zero_smul] at hh
      exact (smul_ne_zero ((map_ne_zero e).mpr (S.hsigma i0 hw)) ha) hh.symm
    have hpa:p'∈L∙a:=by
      refine Submodule.mem_span_singleton.mpr ⟨(dotProduct b eta)⁻¹*e (S.sigma i0),?_⟩
      rw [←smul_smul,←hh,smul_smul,inv_mul_cancel₀ hcoef,one_smul]
    refine ⟨(rootColumnBankLin a).range,?_ ,?_ ,?_⟩
    · intro i hi
      apply (colbank_all_columns_iff _ _).mpr
      intro q
      exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hpa) ((colbank_all_columns_iff _ _).mp (hP' i hi) q)
    · intro z hz
      have hroot:A (affineQuad z)≠0:=by intro he;have hh:=congrFun (A.injective (he.trans (map_zero A).symm)) 0;simp [affineQuad] at hh
      exact extraU_distinct_columns_disjoint _ a hroot (hSep z hz)
    · have hroot:A (Pi.single 2 1)≠0:=by intro he;have hh:=congrFun (A.injective (he.trans (map_zero A).symm)) 2;simp at hh
      exact extraU_distinct_columns_disjoint _ a hroot hInf
  · obtain ⟨i0,hg,hw⟩:=S.S.hact j
    have hhigh:¬literalLowU T i0:=fun he=>hLow ((S.lowSpec j).mpr ⟨i0,hg,hw,he⟩)
    have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
    have hU:T.U i0≠0:=minimal_U_nonzero hmin i0
    obtain ⟨U,hU'⟩:=S.highSpec j hLow
    let U0:MatThree L:=(h5LiftTape T e).U i0
    have hEq:U0=e (S.sigma i0) • U.map e:=by
      change ((symbolicTape T).U i0).map e=_
      rw [hU' i0 hg hw,h5_matrix_map_smul]
    have hSpan(i:I)(hi:i∈activeGroup S.S.g S.S.w j):(h5LiftTape T e).U i∈L∙U0:=by
      obtain ⟨hgi,hwi⟩:=(activeGroup_mem _ _ _ _).mp hi
      refine Submodule.mem_span_singleton.mpr ⟨e (S.sigma i)/e (S.sigma i0),?_⟩
      rw [hEq,smul_smul,div_mul_cancel₀ _ ((map_ne_zero e).mpr (S.hsigma i0 hw))]
      change e (S.sigma i) • U.map e=((symbolicTape T).U i).map e
      rw [hU' i hgi hwi,h5_matrix_map_smul]
    have hNo(a:Fin 3→L)(b:Fin 3→L):U0≠rootColumnBankLin a b:=by
      intro he
      apply hhigh
      apply literal_outer_reflect_extension T i0 hU (e.comp (sourceEmbedding K)) a b
      exact he
    exact ⟨L∙U0,hSpan,fun z hz=>extraU_high_line_disjoint _ U0 (hNo _),
      extraU_high_line_disjoint _ U0 (hNo _)⟩

set_option pp.fullNames true
#print axioms h5_lift_U_eval
#print axioms h5_lift_extra_bank
end M3Integration
