import NativeCommonLineCoefficients
/-! In the common-row-plane line branch the block transpose is
injective: the two independent coefficient forms first kill both
inputs modulo their one-dimensional common kernel; a second
invertible conductor evaluation on that kernel finishes. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem pair_surj_scalar_ann_zero
    {Z : Type*} [AddCommGroup Z] [Module K Z]
    (f:Z→ₗ[K](K×K)) (hf:Function.Surjective f) (a b:K)
    (h:∀ z,a*(f z).1+b*(f z).2=0):a=0∧b=0:=by
  obtain ⟨z0,h0⟩:=hf (1,0)
  obtain ⟨z1,h1⟩:=hf (0,1)
  exact ⟨by simpa [h0] using h z0,by simpa [h1] using h z1⟩

namespace CommonLineData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}
    {h:T.BrentExact} {E:Submodule K (Fin 3→K)}

theorem transpose_response_full_rank (S:CommonLineData T h eta E) (hE:Module.finrank K E=2)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=2) :
    6≤Module.finrank K (h.secondResponseSpace eta):=by
  classical
  obtain ⟨z0,z1,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
  obtain ⟨theta0,theta1,hTheta⟩:=exists_basisTriple_extending (K:=K) (V:=Fin 3→K) (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) eta heta
  let Z:=T.secondZ eta
  let F:=((dotLin theta0).comp S.F).prod ((dotLin theta1).comp S.F)
  have hFi:Function.Injective F:=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    by_contra hn
    have hF0:dotProduct (S.F z) theta0=0:=by
      rw [dotProduct_comm]
      exact congrArg Prod.fst (show F z=0 from hz)
    have hF1:dotProduct (S.F z) theta1=0:=by
      rw [dotProduct_comm]
      exact congrArg Prod.snd (show F z=0 from hz)
    apply S.F_nonzero z hn
    apply dotLin_injective (K:=K)
    apply LinearMap.ext
    intro x
    obtain ⟨a,b,c,rfl⟩:=hTheta x
    rw [map_zero,LinearMap.zero_apply]
    change dotProduct (S.F z) (a•eta+b•theta0+c•theta1)=0
    simp [dotProduct_add,dotProduct_smul,S.F_ann,hF0,hF1]
  have hFs:Function.Surjective F:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F)
      (by rw [ht,Module.finrank_prod,Module.finrank_self])).mp hFi
  let G:=mixedPairBlock (h.secondThetaBlock eta theta0 z0)
    (h.secondThetaBlock eta theta1 z0) (h.secondThetaBlock eta theta0 z1)
    (h.secondThetaBlock eta theta1 z1)
  have hG:Function.Injective G:=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨u,v⟩ huv
    have hG0: h.secondResponse eta u theta0 z0+h.secondResponse eta v theta1 z0=0:=
      congrArg Prod.fst (show G (u,v)=0 from huv)
    have hG1: h.secondResponse eta u theta0 z1+h.secondResponse eta v theta1 z1=0:=
      congrArg Prod.snd (show G (u,v)=0 from huv)
    have hGz (z:Z):h.secondResponse eta u theta0 z+h.secondResponse eta v theta1 z=0:=by
      obtain ⟨a,b,rfl⟩:=hZ z
      simp only [map_add,map_smul]
      calc
        _=a•(h.secondResponse eta u theta0 z0+h.secondResponse eta v theta1 z0)+
          b•(h.secondResponse eta u theta0 z1+h.secondResponse eta v theta1 z1):=by simp only [smul_add];abel
        _=0:=by simp [hG0,hG1]
    have hcoeff (j:Fin 2):S.g u j=0∧S.g v j=0:=by
      apply pair_surj_scalar_ann_zero F hFs
      intro z
      have hh:=congrArg (dotLin (S.c j)) (hGz z)
      rw [map_zero] at hh
      change dotProduct (S.c j) (h.secondResponse eta u theta0 z+h.secondResponse eta v theta1 z)=0 at hh
      rw [dotProduct_add,h.secondRowMap_dot_response,h.secondRowMap_dot_response,
        S.row_coeff,S.row_coeff,LinearMap.smul_apply,LinearMap.smul_apply,smul_dotProduct,smul_dotProduct] at hh
      change S.g u j*dotProduct (S.F z) theta0+S.g v j*dotProduct (S.F z) theta1=0 at hh
      change S.g u j*dotProduct theta0 (S.F z)+S.g v j*dotProduct theta1 (S.F z)=0
      rw [dotProduct_comm theta0,dotProduct_comm theta1]
      exact hh
    have hu:S.g u=0:=funext (fun j=>(hcoeff j).1)
    have hv:S.g v=0:=funext (fun j=>(hcoeff j).2)
    have hd:=LinearMap.finrank_range_add_finrank_ker S.g
    rw [S.g_rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    have hwD:Module.finrank K S.g.ker=1:=by omega
    have hk:S.g.ker≠⊥:=by intro he;rw [he,finrank_bot] at hwD;omega
    obtain ⟨w,hw,hw0⟩:=(Submodule.ne_bot_iff _).mp hk
    have hws:K∙w=S.g.ker:=Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw) (by rw [finrank_span_singleton hw0,hwD])
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (show u∈K∙w from by rw [hws];exact hu)
    obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp (show v∈K∙w from by rw [hws];exact hv)
    let H:=laneAnnihilator E
    have hHd:Module.finrank K H=1:=by
      have hh:=laneAnnihilator_finrank E
      rw [hE,Fintype.card_fin] at hh
      change Module.finrank K H+2=3 at hh
      omega
    have hrow (c:Fin 3→K) (hc:c∈E):h.secondRowMap eta w c=0:=by
      let g:=h.secondRowMap eta w
      have hle:E≤g.ker:=by
        rw [←S.c_span]
        apply Submodule.span_le.mpr
        rintro x ⟨j,rfl⟩
        change h.secondRowMap eta w (S.c j)=0
        rw [S.row_coeff,show S.g w=0 from hw,Pi.zero_apply,zero_smul]
      exact hle hc
    have hH (theta:Fin 3→K) (z:Z):h.secondResponse eta w theta z∈H:=by
      change dotLin (h.secondResponse eta w theta z)∈E.dualAnnihilator
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro r hr
      change dotProduct (h.secondResponse eta w theta z) r=0
      rw [dotProduct_comm,h.secondRowMap_dot_response eta w r theta z,hrow r hr,LinearMap.zero_apply,zero_dotProduct]
    have hH0:H≠⊥:=by intro he;rw [he,finrank_bot] at hHd;omega
    obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hH0
    have hHx:K∙x=H:=Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) (by rw [finrank_span_singleton hx0,hHd])
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hx0
    have hkill (y:Fin 3→K) (hy:y∈H) (hp0:y p=0):y=0:=by
      rw [←hHx] at hy
      obtain ⟨k,hk⟩:=Submodule.mem_span_singleton.mp hy
      have hkp:k*x p=0:=(congrFun hk p).trans hp0
      rw [←hk,(mul_eq_zero.mp hkp).resolve_right hp,zero_smul]
    let J:=((LinearMap.proj p).comp (h.secondResponse eta w theta0)).prod
      ((LinearMap.proj p).comp (h.secondResponse eta w theta1))
    have hJi:Function.Injective J:=by
      apply LinearMap.ker_eq_bot.mp
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      by_contra hn
      have he0:h.secondResponse eta w theta0 z=0:=hkill _ (hH theta0 z)
        (congrArg Prod.fst (show J z=0 from hz))
      have he1:h.secondResponse eta w theta1 z=0:=hkill _ (hH theta1 z)
        (congrArg Prod.snd (show J z=0 from hz))
      apply h.secondRep_nonzero eta h1 hnz w hw0 z (fun he=>hn (Subtype.ext he))
      apply pairEval_eq_zero_of_basis eta theta0 theta1 hTheta _ (h.secondRep_zero eta w z)
      exact Prod.ext he0 he1
    have hJs:Function.Surjective J:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J)
      (by rw [ht,Module.finrank_prod,Module.finrank_self])).mp hJi
    have hab:a=0∧b=0:=by
      apply pair_surj_scalar_ann_zero J hJs
      intro z
      have hh:=hGz z
      rw [←ha,←hb] at hh
      change h.secondThetaBlock eta theta0 z (a•w)+h.secondThetaBlock eta theta1 z (b•w)=0 at hh
      rw [map_smul,map_smul] at hh
      exact congrFun hh p
    exact Prod.ext (by change u=0;rw [←ha,hab.1,zero_smul]) (by change v=0;rw [←hb,hab.2,zero_smul])
  have hd:=LinearMap.finrank_range_of_inj hG
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hh:=h.secondBlock_transpose_rank_le eta theta0 theta1 z0 z1
  change Module.finrank K G.range≤_ at hh
  omega

end CommonLineData

theorem MatrixTape.BrentExact.second_nonminimal_common_line_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (E:Submodule K (Fin 3→K)) (hE:Module.finrank K E=2)
    (L:Submodule K (T.secondZ eta→ₗ[K](Fin 3→K))) (hL:Module.finrank K L≤1)
    (hEL:∀ u r,r∈E→h.secondRowMap eta u r∈L):False:=by
  obtain ⟨S⟩:=h.common_line_coefficients eta heta h1 hnz ht hq E hE L hL hEL
  have hr:=S.transpose_response_full_rank hE heta h1 hnz ht
  have hd:=h.secondResponse_budget eta
  rw [hI,Fintype.card_fin,hm2] at hd
  omega

#print axioms CommonLineData.transpose_response_full_rank
#print axioms MatrixTape.BrentExact.second_nonminimal_common_line_impossible
end M3Foundation
