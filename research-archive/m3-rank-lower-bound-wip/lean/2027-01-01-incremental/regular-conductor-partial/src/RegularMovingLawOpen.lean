import RegularLawGauge
import RegularI4GeneralProjection
/-! Fixed complement row for each pair of literal three-label atoms.
All choices precede eta, including the selected opposite atom's
nonzero row evaluation at every possible extra label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem ann_row_complement (a r:Fin 3→K) (ha:a≠0) (hr:r≠0):
    ∃ p:Fin 3→K,dotProduct p a=0∧p∉K∙r:=by
  by_contra! h
  have he:(dotLin a).ker≤K∙r:=by
    intro p hp
    apply h p
    rw [dotProduct_comm]
    exact hp
  have hd:=Submodule.finrank_mono he
  rw [dotLin_kernel_finrank_two a ha,finrank_span_singleton hr] at hd
  omega

noncomputable def stationComplementChoice (a r:Fin 3→K):Fin 3→K:=by
  classical
  exact if h:∃ p:Fin 3→K,dotProduct p a=0∧p∉K∙r then Classical.choose h else 0

theorem stationComplementChoice_data (a r:Fin 3→K) (ha:a≠0) (hr:r≠0):
    dotProduct (stationComplementChoice a r) a=0∧stationComplementChoice a r∉K∙r:=by
  classical
  rw [stationComplementChoice,dif_pos (ann_row_complement a r ha hr)]
  exact Classical.choose_spec (ann_row_complement a r ha hr)

def MovingLawAxesGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K):Prop:=
  ∀ (O A:Finset I) (a s v r:Fin 3→K),a ≠ 0 → s ≠ 0 → v ≠ 0 → r ≠ 0 → O.card = 3 → A.card = 3 →
    activeSlice T (Matrix.vecMulVec a s)=O→activeSlice T.rotate (Matrix.vecMulVec v r)=A→
    (∀ i,Matrix.vecMul r (T.U i)≠0→dotProduct r ((T.U i).mulVec eta)≠0)∧
    ∃ p:Fin 3→K,dotProduct p a=0∧p∉K∙r∧∀ H:Finset I,
      PairQuotientGeneric eta (retainedRowProbe T H p) (retainedRowProbe T H r) (retainedRowProbe T H p v)

theorem movingLawAxes_open_actual (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→MovingLawAxesGeneric T eta:=by
  classical
  let J:=Finset I×Finset I×Finset I
  let a:J→Fin 3→K:=fun j=>stationAxisChoice T j.1
  let v:J→Fin 3→K:=fun j=>stationAxisChoice T.rotate j.2.1
  let r:J→Fin 3→K:=fun j=>stationAxisChoice T.rotate.reverse.rotate j.2.1
  let p:J→Fin 3→K:=fun j=>stationComplementChoice (a j) (r j)
  let P:J→(Fin 3→K)→ₗ[K](I→K):=fun j=>retainedRowProbe T j.2.2 (p j)
  let Q:J→(Fin 3→K)→ₗ[K](I→K):=fun j=>retainedRowProbe T j.2.2 (r j)
  obtain ⟨f,hf,hgen⟩:=pairQuotient_open_family P Q (fun j=>P j (v j))
  obtain ⟨g,hg,hrow⟩:=finite_nColumn_rank_open (fun j:J=>fun _:Fin 1=>Q j)
  refine ⟨f*g,mul_ne_zero hf hg,fun eta he O A a' s v' r' ha hs hv hr hO hA hOset hAset=>?_⟩
  rw [map_mul] at he
  obtain ⟨ca,hca,hqa⟩:=stationAxisChoice_projective h a' s ha hs O hO hOset
  obtain ⟨cv,hcv,hqv⟩:=stationAxisChoice_projective h.rotate v' r' hv hr A hA hAset
  obtain ⟨cr,hcr,hqr⟩:=stationAxisChoice_projective h.rotate.reverse.rotate r' v' hr hv A hA ((activeSlice_reverse_rotate_outer T.rotate v' r').trans hAset)
  have hcA:stationAxisChoice T O≠0:=by intro hz;apply ha;rw [hqa,hz,smul_zero]
  have hcR:stationAxisChoice T.rotate.reverse.rotate A≠0:=by intro hz;apply hr;rw [hqr,hz,smul_zero]
  let p0:=stationComplementChoice (stationAxisChoice T O) (stationAxisChoice T.rotate.reverse.rotate A)
  have ⟨hpa,hpr⟩:=stationComplementChoice_data _ _ hcA hcR
  change dotProduct p0 (stationAxisChoice T O)=0 at hpa
  change p0∉K∙stationAxisChoice T.rotate.reverse.rotate A at hpr
  refine ⟨?_,p0,?_,?_,?_⟩
  · intro i hi hz
    let j:J:=(O,A,{i})
    have hQeta:Q j eta=0:=by
      funext k
      by_cases hk:k=i
      · subst k
        have hh:=hz
        rw [hqr,smul_dotProduct,smul_eq_mul] at hh
        simpa [Q,j,r,retainedRowProbe] using (mul_eq_zero.mp hh).resolve_left hcr
      · simp [Q,j,r,retainedRowProbe,hk]
    have hQall:∀ x,Q j x=0:=by
      intro x
      by_contra hn
      exact ((nColumnMap_one_inj_iff _ _).mp
        (hrow eta (mul_ne_zero_iff.mp he).2 j x ((nColumnMap_one_inj_iff _ _).mpr hn))) hQeta
    apply hi
    funext k
    have hh:=congrFun (hQall (unitVec k)) i
    simp [Q,j,r,retainedRowProbe] at hh
    rw [hqr,Matrix.smul_vecMul,Pi.smul_apply,smul_eq_mul]
    rw [Matrix.dotProduct_mulVec] at hh
    have hh':Matrix.vecMul (stationAxisChoice T.rotate.reverse.rotate A) (T.U i) k=0:=by simpa [unitVec,dotProduct_single_one] using hh
    rw [hh',mul_zero];rfl
  · rw [hqa,dotProduct_smul,hpa,smul_zero]
  · intro hm
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hm
    apply hpr
    exact Submodule.mem_span_singleton.mpr ⟨t*cr,by rw [←smul_smul,←hqr,ht]⟩
  · intro H
    let j:J:=(O,A,H)
    have hh:=hgen eta (mul_ne_zero_iff.mp he).1 j
    change PairQuotientGeneric eta (retainedRowProbe T H p0)
      (retainedRowProbe T H (stationAxisChoice T.rotate.reverse.rotate A))
      (retainedRowProbe T H p0 (stationAxisChoice T.rotate A)) at hh
    apply pairQuotientGeneric_transport eta _ _ _ _ _ _ LinearMap.id Function.injective_id 1 cr cv one_ne_zero hcr hcv _ _ _ hh
    · intro x;simp
    · intro x;rw [hqr,retainedRowProbe_scale];rfl
    · rw [hqv,map_smul];rfl

theorem exists_lowAtom_profile_movingLaw_source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hI:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (r:MvPolynomial (Fin 3) K) (hr:r≠0):
    ∃ eta : Fin 3→K,∃ s:I→K,∃ u0:Fin 3→K,(∀ i,s i≠0)∧MvPolynomial.eval eta r≠0∧
      Nonempty (LowAtomNormalizedSource (T.rescaleU s) eta u0)∧FixedAxesGeneric (T.rescaleU s) eta∧
      FixedCrossAxesGeneric (T.rescaleU s) eta∧FixedLawAxesGeneric T eta∧MovingLawAxesGeneric T eta∧
      firstSmallStationProfile (Module.finrank K ((T.rescaleU s).conductorD eta))
        (Module.finrank K ((T.rescaleU s).conductorE eta)) (Module.finrank K ((T.rescaleU s).secondZ eta)):=by
  obtain ⟨p,hp,hgen⟩:=movingLawAxes_open_actual T hm.1
  obtain ⟨eta,s,u0,hs,he,hsrc,hAxes,hCross,hLaw,hprof⟩:=exists_lowAtom_profile_lawAxes_source hm hI hAtoms (p*r) (mul_ne_zero hp hr)
  rw [map_mul] at he
  exact ⟨eta,s,u0,hs,(mul_ne_zero_iff.mp he).2,hsrc,hAxes,hCross,hLaw,hgen eta (mul_ne_zero_iff.mp he).1,hprof⟩

#print axioms movingLawAxes_open_actual
#print axioms exists_lowAtom_profile_movingLaw_source
end M3Atoms
