import T2RankFiveResponse
import SecondProductRelation
import SecondEtaKernel
import ThreeConductorFibreClosure
/-! Response rank five is impossible in t=2 for both minimal
and nonminimal product dimensions. The full-slot mask-square rank six
saturates the response fibres. Inactive trace cancellation puts both
row-pair annihilators in a common one-dimensional eta-row kernel.
No critical-pair GRS classification or active moment count is used. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor Module M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.second_critical_response_not_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤5)
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥) :
    Module.finrank K (h.secondResponseSpace eta)≤4 := by
  classical
  have hbudget:=h.secondResponse_budget eta
  rw [hI,hm2,Fintype.card_fin] at hbudget
  by_contra! hbad
  have hl:Module.finrank K (h.secondResponseSpace eta)=5:=by omega
  have hexact : Fintype.card (Fin 3)*Module.finrank K (h.secondResponseSpace eta)+
      Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=Fintype.card I := by rw [hI,hm2,hl,Fintype.card_fin]
  obtain ⟨z0,z1,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
  obtain ⟨u,v,hu,hv,hrel⟩:=h.second_product_relation eta h1 hnz z0 z1 hZ hZi hq
  obtain ⟨c0,c1,hc,hann⟩:=five_response_row_pair_annihilator (h.secondResponseSpace eta) hl z0 z1 hZ
  have h_ann (i:I) (p:Fin 3) :
      z0.val i*responseRowAt c0 p (T.W i)+z1.val i*responseRowAt c1 p (T.W i)=0 := by
    have hh := hann _ (h.W_columns_in_exact_response_fibre eta hexact i p)
    change dotProduct c0 (z0.val i•(fun s=>T.W i s p))+
      dotProduct c1 (z1.val i•(fun s=>T.W i s p))=0 at hh
    rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
    exact hh
  let w (p:Fin 3) (i:I):K:=T.maskLin eta v i*responseRowAt c0 p (T.W i)-T.maskLin eta u i*responseRowAt c1 p (T.W i)
  have hw (p:Fin 3) (i:I) (hi:¬secondInactive T eta i):w p i=0 := by
    have hact:z0.val i≠0∨z1.val i≠0 := by
      by_contra! hz
      apply hi
      intro z
      obtain ⟨a,b,rfl⟩:=hZ z
      change a*z0.val i+b*z1.val i=0
      simp [hz.1,hz.2]
    have he:=congrFun hrel i
    change T.maskLin eta u i*z0.val i+T.maskLin eta v i*z1.val i=0 at he
    have hh:=h_ann i p
    rcases hact with ha|hb
    · apply (mul_left_cancel₀ ha)
      change z0.val i*(T.maskLin eta v i*responseRowAt c0 p (T.W i)-T.maskLin eta u i*responseRowAt c1 p (T.W i))=z0.val i*0
      linear_combination T.maskLin eta v i*hh-responseRowAt c1 p (T.W i)*he
    · apply (mul_left_cancel₀ hb)
      change z1.val i*(T.maskLin eta v i*responseRowAt c0 p (T.W i)-T.maskLin eta u i*responseRowAt c1 p (T.W i))=z1.val i*0
      linear_combination responseRowAt c0 p (T.W i)*he-T.maskLin eta u i*hh
  have hsum (p:Fin 3) (B:Matrix (Fin 3) (Fin 3) K) :
      ∑ i,w p i*T.beta B i=dotProduct c0 (B.mulVec eta)*v p-dotProduct c1 (B.mulVec eta)*u p := by
    simp only [w,sub_mul,Finset.sum_sub_distrib,h.responseRowAt_native]
  let G:Finset I:=Finset.univ.filter (secondInactive T eta)
  let L:=activeV T G
  let H:=etaLiteralRowKernel L eta
  have hZ0:T.secondZ eta≠⊥:=by intro he;rw [he,finrank_bot] at ht;omega
  have hGL:∀ d∈T.secondZ eta,∀ i∈G,d i=0:=fun d hd i hi=>(Finset.mem_filter.mp hi).2 ⟨d,hd⟩
  obtain ⟨hL,_⟩:=h.secondZeroSubcode_capacity hI eta heta h1 hnz (T.secondZ eta) le_rfl hZ0 G hGL (hline G) (hzeroEval G)
  have hH:Module.finrank K H≤1:=T.eta_literal_row_kernel_le_one eta heta hgen hV G (by omega)
  have hsumL (p:Fin 3):(∑ i,w p i • T.V i)∈L:=by
    apply Submodule.sum_mem
    intro i hi
    by_cases hI:secondInactive T eta i
    · exact L.smul_mem _ (Submodule.subset_span ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩⟩,rfl⟩)
    · rw [hw p i hI,zero_smul];exact L.zero_mem
  have heq (p:Fin 3):Matrix.vecMulVec eta (v p•c0-u p•c1) = ∑ i,w p i • T.V i := by
    apply traceDualMap_injective (K:=K)
    apply LinearMap.ext
    intro B
    change traceDualMap (Matrix.vecMulVec eta (v p•c0-u p•c1)) B=traceDualMap (∑ i,w p i • T.V i) B
    rw [map_sum]
    simp_rw [map_smul]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    change tracePairLin (Matrix.vecMulVec eta (v p•c0-u p•c1)) B=∑ i,w p i*tracePairLin (T.V i) B
    rw [tracePairLin_symm (Matrix.vecMulVec eta (v p•c0-u p•c1)) B,trace_outer_eta_row,sub_dotProduct,smul_dotProduct,smul_dotProduct]
    have he (i:I):tracePairLin (T.V i) B=T.beta B i:=tracePairLin_symm _ _
    simp_rw [he]
    change (v p*dotProduct c0 (B.mulVec eta)-u p*dotProduct c1 (B.mulVec eta))=∑ i,w p i*T.beta B i
    rw [hsum,mul_comm (v p),mul_comm (u p)]
  have hp (p:Fin 3):v p•c0-u p•c1∈H:=by
    change Matrix.vecMulVec eta (v p•c0-u p•c1)∈L
    rw [heq]
    exact hsumL p
  have hLI:LinearIndependent K (![u,v]:Fin 2→Fin 3→K):=
    (LinearIndependent.pair_iff' hu).mpr (fun c he=>hv (Submodule.mem_span_singleton.mpr ⟨c,he⟩))
  obtain ⟨a,b,ha0,ha1,hb0,hb1⟩:=dual_pair u v hLI
  have hprobe (x:Fin 3→K):(dotProduct x v)•c0-(dotProduct x u)•c1∈H:=by
    have hh:(∑ p,x p • (v p•c0-u p•c1))∈H:=
      H.sum_mem (fun p _=>H.smul_mem _ (hp p))
    have he:(dotProduct x v)•c0-(dotProduct x u)•c1=∑ p,x p • (v p•c0-u p•c1):=by
      funext j
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,dotProduct]
      rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    rwa [he]
  have hc0:c0∈H:=by simpa [hb0,hb1] using hprobe b
  have hc1:c1∈H:=by
    have hh:=hprobe a
    rw [ha0,ha1,zero_smul,one_smul,zero_sub] at hh
    simpa using H.neg_mem hh
  have hH0:H≠⊥:=by
    intro hz;rw [hz,Submodule.mem_bot] at hc0 hc1
    exact hc.elim (fun h=>h hc0) (fun h=>h hc1)
  obtain ⟨c,hcH,hcN⟩:=(Submodule.ne_bot_iff _).mp hH0
  have hHeq:K∙c=H:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hcH) (by rwa [finrank_span_singleton hcN])
  rw [←hHeq] at hc0 hc1
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hc0
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hc1
  have hab:a≠0∨b≠0:=by
    by_contra! hz
    rw [hz.1,zero_smul] at ha
    rw [hz.2,zero_smul] at hb
    exact hc.elim (fun h=>h ha.symm) (fun h=>h hb.symm)
  let z:=a•z0+b•z1
  have hz:z≠0:=hZi a b hab
  let D:Submodule K (I→K):=K∙z.val
  have hD0:D≠⊥:=by
    intro he
    have hh: z.val∈D:=Submodule.subset_span (by simp)
    rw [he,Submodule.mem_bot] at hh
    exact hz (Subtype.ext hh)
  have hD:D≤T.secondZ eta:=(Submodule.span_singleton_le_iff_mem _ _).mpr z.property
  let J:Finset I:=Finset.univ.filter (fun i=>z.val i=0)
  have hJ:∀ d∈D,∀ i∈J,d i=0:=by
    intro d hd i hi
    obtain ⟨k,hk⟩:=Submodule.mem_span_singleton.mp hd
    rw [←hk]
    simp [show z.val i=0 from (Finset.mem_filter.mp hi).2]
  obtain ⟨_,hJcap⟩:=h.secondZeroSubcode_capacity hI eta heta h1 hnz D hD hD0 J hJ (hline J) (hzeroEval J)
  have hd:Module.finrank K D=1:=finrank_span_singleton (fun he=>hz (Subtype.ext he))
  let J':Finset I:=Finset.univ.filter (fun i=>z.val i≠0)
  have hJJ:J.card+J'.card=21:=by
    rw [←hI];simpa [J,J'] using (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i=>z.val i=0))
  let P:Submodule K (Fin 3→K):=(dotLin c).ker
  have hP:Module.finrank K P≤2:=by
    have hdim:=LinearMap.finrank_range_add_finrank_ker (dotLin c)
    have hR:(dotLin c).range≠⊥:=by
      intro he
      obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hcN
      have hh:dotLin c (Pi.single p (1:K))∈(dotLin c).range:=⟨_,rfl⟩
      rw [he,Submodule.mem_bot] at hh
      exact hp (by simpa [dotLin,dotProduct_single_one] using hh)
    have hp0:0<Module.finrank K (dotLin c).range:=by
      by_contra! hbad
      exact hR (Submodule.finrank_eq_zero.mp (by omega))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
    change Module.finrank K (dotLin c).range+Module.finrank K P=3 at hdim
    omega
  have hJ' (i:I) (hi:i∈J') (p:Fin 3):(fun s=>T.W i s p)∈P:=by
    have hzi:z.val i≠0:=(Finset.mem_filter.mp hi).2
    have hh:=h_ann i p
    rw [←ha,←hb] at hh
    change z0.val i*dotProduct (a•c) (fun s=>T.W i s p)+z1.val i*dotProduct (b•c) (fun s=>T.W i s p)=0 at hh
    rw [smul_dotProduct,smul_dotProduct] at hh
    have he:z.val i*dotProduct c (fun s=>T.W i s p)=0:=by
      change (a*z0.val i+b*z1.val i)*dotProduct c (fun s=>T.W i s p)=0
      linear_combination hh
    exact (mul_eq_zero.mp he).resolve_left hzi
  have hcap: J'.card≤8:=(h.W_colgroup_small_caps hI P J' hJ').2 hP
  omega

#print axioms MatrixTape.BrentExact.second_critical_response_not_five
end M3Foundation
