import H5CommonProjectedOutput
import H5ScalarJointRestriction

/-! Exact rational response space of dimension at most two and
its two short shift evaluations. The physical response columns
are the original literal tape columns, not formal samples. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

structure H5RationalResponseFrame
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (S:RationalZeroStationData T)
    (D:H5RawFrame S.r) where
  B:Basis (Fin 4) (SourceField K) ((longNormalBank S.r).map (longPhysicalLin (rationalRowGauge S.A)))
  probe:Fin 2→Fin 3→SourceField K
  hProbe:LinearIndependent (SourceField K) probe
  hAnn:∀j,dotProduct (probe j) (symbolicSource K)=0
  hCap:Module.finrank (SourceField K) (Submodule.span (SourceField K) (Set.range
    (responseColumn (symbolicTape T) (symbolicSource K) _ B probe)))≤2

def h5NormalSpace {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (S:RationalZeroStationData T):
    Submodule (SourceField K) (MatThree (SourceField K)):=
  (longNormalBank S.r).map (longPhysicalLin (rationalRowGauge S.A))

theorem h5_rational_response_frame {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (S:RationalZeroStationData T) (D:H5RawFrame S.r)
    (hLong:Module.finrank (SourceField K) (longNormalBank S.r)=4):
    Nonempty (H5RationalResponseFrame T S D):=by
  let F:=SourceField K
  let G:=rationalRowGauge S.A
  let H:=longNormalBank S.r
  let N:=h5NormalSpace S
  have hn:Module.finrank F N=4:=by
    change Module.finrank F (H.map (longPhysicalLin G))=4
    rw [←(Submodule.equivMapOfInjective _ (longPhysicalLin_injective G (rationalRowGauge_det_ne_zero S.A)) H).finrank_eq]
    exact hLong
  let B:=Module.finBasisOfFinrankEq F N hn
  let E:=Submodule.span F (Set.range S.C)
  have he:Module.finrank F E=5:=by rw [show E=Submodule.span F (Set.range S.C) from rfl,finrank_span_eq_card S.hCI,Fintype.card_fin]
  have hE:E≤(symbolicTape T).physicalE (symbolicSource K):=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact S.hCm j)
  have hN:∀ X∈N,∀ C'∈E,tracePairLin C' X=0:=by
    rintro X ⟨x,hx,rfl⟩ C' hC'
    exact longPhysical_normal_mem G S.r S.C (rationalRowGauge_test T S) x hx C' hC'
  obtain ⟨p,hp,hAnn⟩:=independent_annihilating_probes (symbolicSource K) (symbolicSource_ne_zero K)
  have hc:=moving_response_column_cap (symbolicTape T) (symbolicTape_exact hm.1) hi
    (symbolicSource K) (symbolicSource_ne_zero K) E hE he N hN B p hAnn
  exact ⟨⟨B,p,hp,hAnn,hc⟩⟩

def h5Response {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {S:RationalZeroStationData T} {D:H5RawFrame S.r}
    (R:H5RationalResponseFrame T S D):Submodule (SourceField K) (Fin 4×Fin 2→SourceField K):=
  Submodule.span _ (Set.range (responseColumn (symbolicTape T) (symbolicSource K) _ R.B R.probe))

def h5LabelResponse {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {S:RationalZeroStationData T} {D:H5RawFrame S.r}
    (R:H5RationalResponseFrame T S D) (i:I):h5Response R:=
  ⟨responseColumn (symbolicTape T) (symbolicSource K) _ R.B R.probe i,Submodule.subset_span ⟨i,rfl⟩⟩

def h5ShiftElement {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {S:RationalZeroStationData T}
    (D:H5RawFrame S.r) (j:Fin 2):h5NormalSpace S:=
  ⟨h5ShiftedNormal D j,⟨shortToLong j D.x.val,shortToLong_hankel S.r j _ D.x.property,rfl⟩⟩

def h5ResponseEval {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {S:RationalZeroStationData T}
    {D:H5RawFrame S.r} (R:H5RationalResponseFrame T S D) (X:h5NormalSpace S):
    h5Response R→ₗ[SourceField K](Fin 2→SourceField K):=
  (responseAtNormal _ R.B X).domRestrict (h5Response R)

def h5ShortResponseEval {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {S:RationalZeroStationData T}
    {D:H5RawFrame S.r} (R:H5RationalResponseFrame T S D) (j:Fin 2):
    h5Response R→ₗ[SourceField K](Fin 2→SourceField K):=h5ResponseEval R (h5ShiftElement D j)

theorem h5_label_eval_formula {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} {D:H5RawFrame S.r} (R:H5RationalResponseFrame T S D)
    (i:I) (X:h5NormalSpace S):
    h5ResponseEval R X (h5LabelResponse R i)=
      probeLin R.probe (((symbolicTape T).V i*X.val*(symbolicTape T).U i).mulVec (symbolicSource K)) := by
  exact responseAtNormal_apply _ _ _ _ _ X i

theorem h5_short_response_relation {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D)
    (i:I) (hi:S.S.w i≠0):
    h5ShortResponseEval R 1 (h5LabelResponse R i)=
      S.S.t (S.S.g i) • h5ShortResponseEval R 0 (h5LabelResponse R i) := by
  let a:=S.S.A (affineQuad (S.S.t (S.S.g i)))
  let t:=S.S.t (S.S.g i)
  have he:(h5ShiftedNormal D 1).mulVec a=t • (h5ShiftedNormal D 0).mulVec a:=by
    rw [h5ShiftedNormal,h5ShiftedNormal,shifted_short_eval_general,shifted_short_eval_general,
      rationalRowGauge_mulVec_symm,S.S.A.symm_apply_apply]
    funext q
    simp [a,t,affineQuad,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change h5ResponseEval R (h5ShiftElement D 1) _=t • h5ResponseEval R (h5ShiftElement D 0) _
  rw [h5_label_eval_formula,h5_label_eval_formula]
  change probeLin R.probe (((symbolicTape T).V i*h5ShiftedNormal D 1*(symbolicTape T).U i).mulVec (symbolicSource K))=_
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,S.hEval i hi,Matrix.mulVec_smul,he,Matrix.mulVec_smul,map_smul]
  change _=t • probeLin R.probe (((symbolicTape T).V i*h5ShiftedNormal D 0*(symbolicTape T).U i).mulVec (symbolicSource K))
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,S.hEval i hi]
  simp [Matrix.mulVec_smul,map_smul,smul_smul,mul_comm,a]

theorem h5_ordinary_label_response_nonzero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D) (N:H5LeftNullData S.S.r)
    (hRank:(movingHankel6 S.S.r).rank=5)
    (hLong:Module.finrank (SourceField K) (longNormalBank S.S.r)=4)
    (i:I) (hw:S.S.w i≠0) (hOrd:(quinticPoly N.b).eval (S.S.t (S.S.g i))≠0):
    h5LabelResponse R i≠0 := by
  intro hz
  have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  obtain ⟨q,hq⟩:=literal_col_ne_zero_of_matrix (T.V i) ((fun he=>hmin.no_zero_product i (by intro p q q' s s' p';simp [he])))
  obtain h:=h5_ordinary_response_line_to_columns S D N hRank hLong R.probe i hw hOrd 0 (by
    intro X hX
    let x:h5NormalSpace S.S:=⟨X,hX⟩
    rw [←h5_label_eval_formula R i x,hz,map_zero]
    exact Submodule.zero_mem _)
  have hh:=h q
  rw [Submodule.span_zero_singleton,Submodule.mem_bot] at hh
  exact (symbolic_projected_column_nonzero R.probe R.hProbe R.hAnn (T.V i |>.col q) hq) hh

set_option pp.fullNames true
#print axioms h5_rational_response_frame
#print axioms h5_label_eval_formula
#print axioms h5_short_response_relation
#print axioms h5_ordinary_label_response_nonzero
end M3Integration
