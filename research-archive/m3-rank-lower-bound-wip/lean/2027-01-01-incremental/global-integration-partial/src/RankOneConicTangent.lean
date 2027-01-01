import CommonRowTangentSource

/-! A rank-one response to a smooth conic is impossible already by
one transverse derivation. Inactive projected V evaluations vanish
identically at the rational source, so their derivatives vanish as
well. This avoids any dominant/nondominant rational map classification
in the common-output H4/H5 moving-conic branches. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3NoConic
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem derivative_zero_second_eval
    {D:K→K} (h:ScalarProductRule D) (V:MatThree K) (f:Fin 3→K)
    (hV:derivativeMat D V=0) (hz:V.transpose.mulVec f=0) :
    V.transpose.mulVec (derivativeVec D f)=0 := by
  have hh:=congrArg (derivativeVec D) hz
  have hv:derivativeMat D V.transpose=0:=by
    change (derivativeMat D V).transpose=0
    rw [hV,Matrix.transpose_zero]
  have hzero:derivativeVec D (0:Fin 3→K)=0:=by funext j;exact h.zero
  rw [derivative_mulVec h,hv,Matrix.zero_mulVec,zero_add,hzero] at hh
  exact hh

theorem rankOne_conic_response_tangent_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta f:Fin 3→K) (D:SourceDerivations T eta)
    (hf:f≠0) (hfe:dotProduct f eta=0)
    (P Pinv:MatThree K) (hP:Pinv*P=1) (hP':P*Pinv=1)
    (lambda:I→K)
    (hRel:∀ i,(T.V i).transpose.mulVec f≠0→
      Pinv.mulVec ((T.U i).mulVec eta)=lambda i • ((T.V i).transpose.mulVec f))
    (N:MatThree K) (hN:N∉alternatingThreeBank)
    (hQuad:∀ i,frobToDual N (Matrix.vecMulVec ((T.V i).transpose.mulVec f) ((T.V i).transpose.mulVec f))=0) : False := by
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hf
  let theta:Fin 3→K:=Pi.single j 1
  have hk:dotProduct f theta≠0:=by simpa [theta,dotProduct_single_one] using hj
  let d:=D.D theta
  let df:=derivativeVec d f
  let k:=dotProduct f theta
  have hdf:dotProduct df eta=-k:=derivative_of_annihilator (D.rule theta) f eta theta (D.coordinate theta) hfe
  let b:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec f
  let s:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec df
  let a:I→Fin 3→K:=fun i=>Pinv.mulVec ((T.U i).mulVec eta)
  let r:I→Fin 3→K:=fun i=>Pinv.mulVec ((T.U i).mulVec theta)
  let Kmat:=Pinv*derivativeMat d P
  let gamma:MatThree K→I→K:=fun C=>T.gamma (P*C)
  have hs0(i:I)(hi:b i=0):s i=0:=
    derivative_zero_second_eval (D.rule theta) (T.V i) f (D.constantV theta i) hi
  have ha(i:I)(hi:b i≠0):a i=lambda i • b i:=hRel i hi
  have ha'(i:I)(hi:b i≠0): (T.U i).mulVec eta=P.mulVec (lambda i • b i):=by
    rw [←ha i hi]
    change _=P.mulVec (Pinv.mulVec ((T.U i).mulVec eta))
    rw [Matrix.mulVec_mulVec,hP',Matrix.one_mulVec]
  have hr(i:I)(hi:b i≠0):r i=d (lambda i) • b i+lambda i • s i+Kmat.mulVec (lambda i • b i):=
    tangent_relation_single (D.rule theta) (T.U i) (T.V i) P Pinv hP
      (D.constantU theta i) (D.constantV theta i) eta theta f (D.coordinate theta) (lambda i) (ha' i hi)
  have hbb(C:MatThree K):weightedDyad (gamma C) lambda b b=0:=by
    rw [←weightedDyad_scale_first]
    have he:weightedDyad (gamma C) 1 a b=weightedDyad (gamma C) 1 (fun i=>lambda i • b i) b:=
      weightedDyad_rightzero_congr _ _ _ _ ha
    rw [←he]
    exact (native_gauged_weighted_dyad T h P Pinv hP C eta f).trans (by rw [hfe,zero_smul])
  have hbs(C:MatThree K):weightedDyad (gamma C) lambda b s=(-k) • C:=by
    rw [←weightedDyad_scale_first]
    have he:weightedDyad (gamma C) 1 a s=weightedDyad (gamma C) 1 (fun i=>lambda i • b i) s:=
      weightedDyad_rightzero_congr _ _ _ _ (fun i hi=>ha i fun hz=>hi (hs0 i hz))
    rw [←he]
    exact (native_gauged_weighted_dyad T h P Pinv hP C eta df).trans (by rw [hdf])
  have hrb(C:MatThree K):weightedDyad (gamma C) 1 r b=k • C:=
    native_gauged_weighted_dyad T h P Pinv hP C theta f
  have hMoment:=transverse_weighted_square gamma lambda (fun i=>d (lambda i)) b s r Kmat k hr hbb hbs hrb
  exact hN (transverse_quadric_kernel gamma (fun i=>d (lambda i)) b
    (evaluated_second_bank_spans T h f hf) k hk hMoment N hQuad)

set_option pp.fullNames true
#print axioms derivative_zero_second_eval
#print axioms rankOne_conic_response_tangent_impossible
end M3Integration
