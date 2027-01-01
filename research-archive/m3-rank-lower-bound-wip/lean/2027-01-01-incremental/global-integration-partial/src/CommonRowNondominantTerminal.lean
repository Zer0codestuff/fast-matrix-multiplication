import CommonRowTangentSource
import TangentNativeProbeBudget
import TangentNondominantPhysical
import LowResponseQuotient

/-! Complete nondominant common-row tangent terminal from the
constant inactive columnbank and source derivations. The old
singular-space classification is replaced by derivative rank. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
theorem commonrow_inactive_tangent
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0)
    (D:SourceDerivations T eta)
    (f:Fin 3→K) (hf:f≠0) (hfe:dotProduct f eta=0)
    (L Pinv:MatThree K) (hP:Pinv*L.transpose=1) (hP':L.transpose*Pinv=1)
    (z:I→K) (hB:∀ u i,T.beta (Matrix.vecMulVec (L.mulVec u) f) i=T.maskLin eta u i*z i)
    (Z:Finset I) (hz:∀ i,i∈Z↔z i=0)
    (kappa:Fin 3→K) (hk:kappa∉K∙eta) (hfk:dotProduct f kappa=0)
    (d:↥Z→Fin 3→K) (hV:∀ i:↥Z,T.V i.val=Matrix.vecMulVec kappa (d i))
    (hK:∀ theta,derivativeVec (D.D theta) kappa=0)
    (hd:∀ theta i,derivativeVec (D.D theta) (d i)=0)
    (E:Submodule K (MatThree K)) (hE:E≤T.physicalE eta)
    (he:Module.finrank K E=5) (hSym:∀ C∈E,(C*L).transpose=C*L) : False := by
  let P:=L.transpose
  let lambda:I→K:=fun i=>if z i=0 then 1 else (z i)⁻¹
  have hlam(i:I):lambda i≠0:=by
    by_cases hz0:z i=0 <;> simp [lambda,hz0]
  have hrel:∀ i∉Z,Pinv.mulVec ((T.U i).mulVec eta)=lambda i • ((T.V i).transpose.mulVec f):=by
    intro i hiZ
    have hz0:z i≠0:=fun hh=>hiZ ((hz i).mpr hh)
    have hh:=congrArg (fun x:Fin 3→K=>Pinv.mulVec x) (commonRow_native_table T eta f L z hB i)
    rw [Matrix.mulVec_mulVec,hP,Matrix.one_mulVec,Matrix.mulVec_smul] at hh
    rw [show lambda i=(z i)⁻¹ from by simp [lambda,hz0],hh,smul_smul,inv_mul_cancel₀ hz0,one_smul]
  have hrel'(i:I)(hiZ:i∉Z):(T.U i).mulVec eta=P.mulVec (lambda i • ((T.V i).transpose.mulVec f)):=by
    rw [←hrel i hiZ,Matrix.mulVec_mulVec]
    change _=(L.transpose*Pinv).mulVec ((T.U i).mulVec eta)
    rw [hP',Matrix.one_mulVec]
  let a:I→Fin 3→K:=fun i=>Pinv.mulVec ((T.U i).mulVec eta)
  let b:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec f
  let gamma:MatThree K→I→K:=fun C=>T.gamma (P*C)
  have hzero (rho:Fin 3→K) (hr:dotProduct rho kappa=0) (i:I) (hiZ:i∈Z) :
      (T.V i).transpose.mulVec rho=0:=by
    rw [hV ⟨i,hiZ⟩]
    have heq:(Matrix.vecMulVec kappa (d ⟨i,hiZ⟩)).transpose=Matrix.vecMulVec (d ⟨i,hiZ⟩) kappa:=by
      ext p q;simp [Matrix.vecMulVec_apply,mul_comm]
    rw [heq,Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_comm kappa rho,hr,zero_smul]
  have hb0:∀ i∈Z,b i=0:=fun i hi=>hzero f hfk i hi
  have hbb:∀ C,weightedDyad (gamma C) lambda b b=0:=by
    intro C
    rw [←weightedDyad_scale_first]
    have hh:=weightedDyad_rightzero_congr (gamma C) a (fun i=>lambda i • b i) b
      (fun i hi=>hrel i (fun hz=>hi (hb0 i hz)))
    rw [←hh]
    simpa [gamma,a,b,hfe] using native_gauged_weighted_dyad T h P Pinv hP C eta f
  -- Transverse derivative gives the full active quadratic kernel.
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hf
  let v:Fin 3→K:=Pi.single j 1
  let k:=dotProduct f v
  have hk0:k≠0:=by simpa [k,v,dotProduct_single_one] using hj
  let df:=derivativeVec (D.D v) f
  let s:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec df
  let r:I→Fin 3→K:=fun i=>Pinv.mulVec ((T.U i).mulVec v)
  let M:=Pinv*derivativeMat (D.D v) P
  have hdfe:dotProduct df eta=-k:=derivative_of_annihilator (D.rule v) f eta v (D.coordinate v) hfe
  have hdfk:dotProduct df kappa=0:=by
    have hh:=congrArg (D.D v) hfk
    rw [derivative_dotProduct (D.rule v),hK,dotProduct_zero,add_zero,(D.rule v).zero] at hh
    exact hh
  have hs0:∀ i∈Z,s i=0:=fun i hi=>hzero df hdfk i hi
  have hbs(C:MatThree K):weightedDyad (gamma C) lambda b s=(-k) • C:=by
    rw [←weightedDyad_scale_first]
    rw [←weightedDyad_rightzero_congr (gamma C) a (fun i=>lambda i • b i) s
      (fun i hi=>hrel i (fun hz=>hi (hs0 i hz)))]
    have hh:=native_gauged_weighted_dyad T h P Pinv hP C eta df
    rw [hdfe] at hh
    exact hh
  have hrb(C:MatThree K):weightedDyad (gamma C) 1 r b=k • C:=
    native_gauged_weighted_dyad T h P Pinv hP C v f
  have hder(i:I)(hi:b i≠0):r i=(D.D v (lambda i)) • b i+lambda i • s i+M.mulVec (lambda i • b i):=
    tangent_relation_single (D.rule v) (T.U i) (T.V i) P Pinv hP
      (D.constantU v i) (D.constantV v i) eta v f (D.coordinate v) (lambda i)
      (hrel' i (fun hz=>hi (hb0 i hz)))
  have hMoment:=transverse_weighted_square gamma lambda (fun i=>D.D v (lambda i)) b s r M k hder hbb hbs hrb
  have hQuad:=transverse_quadric_kernel gamma (fun i=>D.D v (lambda i)) b
    (evaluated_second_bank_spans T h f hf) k hk0 hMoment
  -- Quotient the projected response by its one-dimensional f word line.
  obtain ⟨g,hge,hgk,hSpan⟩:=tangent_annihilator_pair eta f kappa heta hf hfe hfk hk
  let c:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec g
  let N:=frobNormalBank (E.map (leftMatrixLin Pinv))
  obtain ⟨R,hR,hN,hFR,hGR⟩:=tangent_native_probe_budget T h hi eta heta E hE P Pinv hP' f g hfe hge
  let X:=alternatingThreeBank (K:=K)
  have hAlt:X≤N:=tangent_alt_le_normal _ (by rintro C ⟨C',hC',rfl⟩;exact commonRow_gauged_symmetry L Pinv C' hP (hSym C' hC'))
  let F:= (tangentCoeffLin 1 a b).domRestrict N
  let G:= (tangentCoeffLin 1 a c).domRestrict X
  have hFG:F=(tangentCoeffLin lambda b b).domRestrict N:=by
    ext A i
    change 1*frobToDual A.val (Matrix.vecMulVec (a i) (b i))=
      lambda i*frobToDual A.val (Matrix.vecMulVec (b i) (b i))
    rw [one_mul]
    by_cases hi:i∈Z
    · simp [hb0 i hi,Matrix.vecMulVec_zero]
    · rw [show a i=lambda i • b i from hrel i hi,Matrix.smul_vecMulVec,map_smul]
      rfl
  have hfRank:Module.finrank K F.range=1:=by
    rw [hFG]
    have hh:=square_tangent_coeff_rank N hAlt lambda hlam b hQuad
    change Module.finrank K N+Module.finrank K E=9 at hN
    omega
  have hGsub:G.range≤R:=by
    rintro w ⟨A,rfl⟩
    exact hGR ⟨⟨A.val,hAlt A.property⟩,rfl⟩
  have hR2:Module.finrank K R≤2:=by omega
  obtain ⟨J,hJ,hL⟩:=low_response_quotient_kernel F G R hFR hGsub hfRank hR2 alternatingThreeBank_finrank
  -- Differentiate in the fixed inactive column direction kappa.
  let df':=derivativeVec (D.D kappa) f
  have hdf'e:dotProduct df' eta=0:=by
    rw [derivative_of_annihilator (D.rule kappa) f eta kappa (D.coordinate kappa) hfe,hfk,neg_zero]
  have hdf'k:dotProduct df' kappa=0:=by
    have hh:=congrArg (D.D kappa) hfk
    rw [derivative_dotProduct (D.rule kappa),hK,dotProduct_zero,add_zero,(D.rule kappa).zero] at hh
    exact hh
  obtain ⟨alpha,halpha⟩:=tangent_varying_row_scalar eta kappa f df' heta hk hf hfe hfk hdf'e hdf'k
  let DP:=derivativeMat (D.D kappa) P
  have hder'(i:I)(hi:i∉Z):Pinv.mulVec ((T.U i).mulVec kappa)=
      (D.D kappa (lambda i)) • b i+(Pinv*DP).mulVec (a i)+alpha • a i := by
    have hh:=tangent_relation_single (D.rule kappa) (T.U i) (T.V i) P Pinv hP
      (D.constantU kappa i) (D.constantV kappa i) eta kappa f (D.coordinate kappa) (lambda i) (hrel' i hi)
    change derivativeVec (D.D kappa) f=alpha • f at halpha
    rw [halpha,Matrix.mulVec_smul,smul_smul] at hh
    rw [show a i=lambda i • b i from hrel i hi]
    rw [hh]
    simp only [smul_smul]
    rw [mul_comm (lambda i) alpha]
    abel
  have hSynth(A:J):inactiveEvalLin eta (fun i:↥Z=>T.U i.val) d (A.val.val.transpose*Pinv)=0∧
      A.val.val.transpose*Pinv=∑ i:↥Z,
        (inactiveEvalLin kappa (fun i:↥Z=>T.U i.val) d (A.val.val.transpose*Pinv) i-
         inactiveEvalLin eta (fun i:↥Z=>T.U i.val) d (A.val.val.transpose*Pinv*DP*Pinv) i) • T.W i.val := by
    obtain ⟨Q,hQ⟩:=hL A.val A.property
    have hEq(i:I):frobToDual A.val.val (Matrix.vecMulVec (a i) (c i))=
        frobToDual Q.val (Matrix.vecMulVec (a i) (b i)) := by
      have hh:=congrFun hQ i
      simpa [F,G,tangentCoeffLin] using hh.symm
    exact nondom_physical_weight_synthesis T eta kappa f g P Pinv DP hP hP' Z d hV hfk hgk
      alpha lambda (fun i=>D.D kappa (lambda i)) hlam hrel hder' A.val.val Q.val hEq h hfe hge
  exact inactive_moving_alt_rank_contradiction (D.rule kappa) eta kappa (D.coordinate kappa)
    (fun i:↥Z=>T.U i.val) d (fun i:↥Z=>T.W i.val)
    (fun i=>D.constantU kappa i.val) (hd kappa) P Pinv hP hP' J hJ
    (fun A hA=>LinearMap.mem_ker.mpr ((hSynth ⟨A,hA⟩).1)) (fun A=>(hSynth A).2)

set_option pp.fullNames true
#print axioms commonrow_inactive_tangent
end M3Integration
