import TangentProbeFrame
import TangentGaugeNoQuad
import TangentDominantCore
import TangentProductRule
import TangentTransverseSquare

/-! A purely algebraic differential source: literal factors are
constant and each source direction has the prescribed derivative.
The fraction-field construction supplies these hypotheses without
requiring separability. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3NoConic M3Native Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

structure SourceDerivations
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) where
  D : (Fin 3→K)→K→K
  rule : ∀ theta,ScalarProductRule (D theta)
  coordinate : ∀ theta,derivativeVec (D theta) eta=theta
  constantU : ∀ theta i,derivativeMat (D theta) (T.U i)=0
  constantV : ∀ theta i,derivativeMat (D theta) (T.V i)=0

theorem derivative_of_annihilator
    {D:K→K} (h:ScalarProductRule D) (f eta theta:Fin 3→K)
    (he:derivativeVec D eta=theta) (hfe:dotProduct f eta=0) :
    dotProduct (derivativeVec D f) eta=-(dotProduct f theta) := by
  have hh:=congrArg D hfe
  rw [derivative_dotProduct h,he,h.zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem tangent_relation_single {D:K→K} (h:ScalarProductRule D)
    (U V P Pinv:MatThree K) (hP:Pinv*P=1)
    (hU:derivativeMat D U=0) (hV:derivativeMat D V=0)
    (eta theta f:Fin 3→K) (he:derivativeVec D eta=theta)
    (lambda:K) (hrel:U.mulVec eta=P.mulVec (lambda • (V.transpose.mulVec f))) :
    Pinv.mulVec (U.mulVec theta)=
      D lambda • (V.transpose.mulVec f)+lambda • (V.transpose.mulVec (derivativeVec D f))+
        (Pinv*derivativeMat D P).mulVec (lambda • (V.transpose.mulVec f)) := by
  exact tangent_relation_from_productRule h (fun _ : Unit=>U) (fun _ : Unit=>V)
    (fun _=>hU) (fun _=>hV) P Pinv hP eta theta f he (fun _ : Unit=>lambda) (fun _=>hrel) ()

theorem evaluated_second_bank_spans
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (f:Fin 3→K) (hf:f≠0) :
    Submodule.span K (Set.range fun i=>(T.V i).transpose.mulVec f)=⊤ := by
  let S:=Submodule.span K (Set.range fun i=>(T.V i).transpose.mulVec f)
  by_contra hn
  have hd:Module.finrank K S<3:=by
    have hh:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (show S≤⊤ from le_top) hn)
    rwa [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  let H:=laneAnnihilator S
  have hdH:=laneAnnihilator_finrank S
  change Module.finrank K H+Module.finrank K S=Fintype.card (Fin 3) at hdH
  rw [Fintype.card_fin] at hdH
  obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (show H≠⊥ by intro he;rw [he,finrank_bot] at hdH;omega)
  have hz:T.betaLin (Matrix.vecMulVec v f)=0:=by
    funext i
    rw [MatrixTape.betaLin_apply,beta_probe_outer]
    exact (Submodule.mem_dualAnnihilator (dotLin v)).mp hv _ (Submodule.subset_span ⟨i,rfl⟩)
  have hB:=h.betaLin_injective (hz.trans (map_zero T.betaLin).symm)
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hv0
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hf
  have hh:=congrFun (congrFun hB j) k
  exact mul_ne_zero hj hk hh

theorem commonrow_all_active_tangent
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0)
    (D:SourceDerivations T eta)
    (f:Fin 3→K) (hf:f≠0) (hfe:dotProduct f eta=0)
    (L Pinv:MatThree K) (hP:Pinv*L.transpose=1) (hP':L.transpose*Pinv=1)
    (z:I→K) (hz:∀ i,z i≠0)
    (hB:∀ u i,T.beta (Matrix.vecMulVec (L.mulVec u) f) i=T.maskLin eta u i*z i)
    (E:Submodule K (MatThree K)) (hE:E≤T.physicalE eta)
    (he:4≤Module.finrank K E) (hSym:∀ C∈E,(C*L).transpose=C*L)
    (hNoQuad:∀ c:Fin 6→K,(∀ i,quad c ((T.U i).mulVec eta)=0)→c=0) : False := by
  obtain ⟨theta,hft,hθ⟩:=tangent_choose_direction eta f heta hf hfe
  obtain ⟨g,hg,hgt,hSpan⟩:=tangent_annihilator_pair eta f theta heta hf hfe hft hθ
  let df:=derivativeVec (D.D theta) f
  have hdf:dotProduct df eta=0:=by
    rw [derivative_of_annihilator (D.rule theta) f eta theta (D.coordinate theta) hfe,hft,neg_zero]
  obtain ⟨a0,a1,ha⟩:=hSpan df hdf
  let lambda:I→K:=fun i=>(z i)⁻¹
  have hlam:∀ i,lambda i≠0:=fun i=>inv_ne_zero (hz i)
  have hrel:∀ i,Pinv.mulVec ((T.U i).mulVec eta)=lambda i • ((T.V i).transpose.mulVec f):=
    commonRow_scaled_relation T eta f L Pinv hP z hz hB
  have hrel'(i:I):(T.U i).mulVec eta=L.transpose.mulVec (lambda i • ((T.V i).transpose.mulVec f)):=by
    rw [←hrel,Matrix.mulVec_mulVec,hP',Matrix.one_mulVec]
  have hder(i:I):=tangent_relation_single (D.rule theta) (T.U i) (T.V i) L.transpose Pinv hP
    (D.constantU theta i) (D.constantV theta i) eta theta f (D.coordinate theta) (lambda i) (hrel' i)
  have hsym':∀ C∈E,(Pinv*C).transpose=Pinv*C:=fun C hC=>
    commonRow_gauged_symmetry L Pinv C hP (hSym C hC)
  have hquad:=tangent_gauge_quadric_kernel (fun i=>(T.U i).mulVec eta) (fun i=>(T.V i).transpose.mulVec f)
    L.transpose Pinv hP lambda hrel hNoQuad
  exact tangent_dominant_response_impossible T h hi eta theta f g df heta hfe hg hft hgt a0 a1 ha
    E hE he L.transpose Pinv hP hP' hsym' lambda (fun i=>D.D theta (lambda i)) hlam
    (Pinv*derivativeMat (D.D theta) L.transpose) hrel hder hquad

set_option pp.fullNames true
#print axioms derivative_of_annihilator
#print axioms tangent_relation_single
#print axioms evaluated_second_bank_spans
#print axioms commonrow_all_active_tangent
end M3Integration
