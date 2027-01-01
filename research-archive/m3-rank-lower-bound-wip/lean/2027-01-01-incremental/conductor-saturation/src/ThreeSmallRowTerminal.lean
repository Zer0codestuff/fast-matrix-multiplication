import ThreeRankOneWordTerminal
import ThreeDimPairRankOne
/-! Small total row-image rank for t=3 supplies a rank-one evaluated
second word by the elementary 3×2 eigenvalue lemma, so the response
space has rank at least five. This closes the abstract terminal with
no GRS/bundle classification. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem exists_independent_triple_extending (eta:Fin 3→K) (heta:eta≠0) :
    ∃ theta0 theta1:Fin 3→K,theta0∉K∙eta ∧ theta1∉(K∙eta⊔K∙theta0:Submodule K (Fin 3→K)) ∧
      ∀ x:Fin 3→K,∃ a b c:K,x=a•eta+b•theta0+c•theta1 := by
  let L:=K∙eta
  have hL:Module.finrank K L=1:=finrank_span_singleton heta
  have hV:Module.finrank K (Fin 3→K)=3:=by simp [Module.finrank_fintype_fun_eq_card]
  have hp:L≠⊤:=by intro he;rw [he,finrank_top,hV] at hL;omega
  obtain ⟨theta0,h0⟩:∃ x:Fin 3→K,x∉L:=by by_contra! hbad;exact hp (eq_top_iff.mpr (fun x _=>hbad x))
  let M:=L⊔K∙theta0
  have hM:Module.finrank K M=2:=by
    change Module.finrank K (L⊔K∙theta0:Submodule K (Fin 3→K))=2
    rw [Submodule.finrank_sup_span_singleton h0,hL]
  have hMp:M≠⊤:=by intro he;rw [he,finrank_top,hV] at hM;omega
  obtain ⟨theta1,h1⟩:∃ x:Fin 3→K,x∉M:=by by_contra! hbad;exact hMp (eq_top_iff.mpr (fun x _=>hbad x))
  have htop : M⊔K∙theta1=⊤:=by apply Submodule.eq_top_of_finrank_eq;rw [Submodule.finrank_sup_span_singleton h1,hM,hV]
  refine ⟨theta0,theta1,h0,h1,fun x=>?_⟩
  have hx:x∈M⊔K∙theta1:=by rw [htop];exact Submodule.mem_top
  obtain ⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp hx
  change y∈L⊔K∙theta0 at hy
  obtain ⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩:=Submodule.mem_span_singleton.mp hv
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,c,rfl⟩

noncomputable def dualRowEval {Z:Type*} [AddCommGroup Z] [Module K Z]
    (H:Submodule K (Z→ₗ[K](Fin 3→K))) (theta:Fin 3→K) : Z→ₗ[K]Module.Dual K H where
  toFun z:={
    toFun r:=dotProduct (r.val z) theta
    map_add' r s:=by change dotProduct (r.val z+s.val z) theta=_;rw [add_dotProduct]
    map_smul' c r:=by change dotProduct (c•r.val z) theta=_;rw [smul_dotProduct];rfl }
  map_add' z z':=by apply LinearMap.ext;intro r;change dotProduct (r.val (z+z')) theta=_;rw [map_add,add_dotProduct];rfl
  map_smul' c z:=by apply LinearMap.ext;intro r;change dotProduct (r.val (c•z)) theta=_;rw [map_smul,smul_dotProduct];rfl

theorem dual_small_rank3 {V:Type*} [AddCommGroup V] [Module K V]
    (h:Module.finrank K V≤3) : Module.finrank K (Module.Dual K V)≤3 :=
  le_trans (le_of_eq (Subspace.dual_finrank_eq (K:=K) (V:=V))) h

set_option maxHeartbeats 600000 in
theorem MatrixTape.BrentExact.second_small_row_response_ge_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=3)
    (H:Submodule K (T.secondZ eta→ₗ[K](Fin 3→K))) (hH:Module.finrank K H≤3)
    (hrow:∀ u,(h.secondRowMap eta u).range≤H) :
    5≤Module.finrank K (h.secondResponseSpace eta) := by
  classical
  obtain ⟨theta0,theta1,h0,hth,hspan⟩:=exists_independent_triple_extending eta heta
  let Z:=T.secondZ eta
  let g:Z→ₗ[K](Module.Dual K H×Module.Dual K H):=(dualRowEval H theta0).prod (dualRowEval H theta1)
  have hcoord (z:Z) (theta:Fin 3→K) (u:Fin 3→K) (s:Fin 3) :
      dualRowEval H theta z ⟨h.secondRowMap eta u (Pi.single s (1:K)),hrow u ⟨_,rfl⟩⟩=(h.secondRep eta u z).val.mulVec theta s := by
    change dotProduct (Matrix.vecMul (Pi.single s (1:K)) (h.secondRep eta u z).val) theta=_
    simp [Matrix.vecMul,dotProduct,Matrix.mulVec,Pi.single_apply,ite_mul]
  have hginj:Function.Injective g:=LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff g.ker).mpr (fun z hz=>by
    by_contra hn
    let u:Fin 3→K:=Pi.single 0 1
    have hu:u≠0:=by simp [u]
    have he0:(h.secondRep eta u z).val.mulVec theta0=0:=by
      funext s
      have hh:=congrArg Prod.fst (show g z=0 from hz)
      change dualRowEval H theta0 z=0 at hh
      rw [←hcoord z theta0 u s,hh,LinearMap.zero_apply]
      rfl
    have he1:(h.secondRep eta u z).val.mulVec theta1=0:=by
      funext s
      have hh:=congrArg Prod.snd (show g z=0 from hz)
      change dualRowEval H theta1 z=0 at hh
      rw [←hcoord z theta1 u s,hh,LinearMap.zero_apply]
      rfl
    apply h.secondRep_nonzero eta h1 hnz u hu z (fun he=>hn (Subtype.ext he))
    ext s p
    have hh:(h.secondRep eta u z).val.mulVec (Pi.single p (1:K))=0:=by
      obtain ⟨a,b,c,heq⟩:=hspan (Pi.single p 1)
      rw [heq,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,h.secondRep_zero,he0,he1,smul_zero,smul_zero,smul_zero,zero_add,zero_add]
    rw [Matrix.mulVec_single_one] at hh
    exact congrFun hh s))
  have hdim : Module.finrank K g.range=3 := (LinearMap.finrank_range_of_inj hginj).trans ht
  have hHd:Module.finrank K (Module.Dual K H)≤3 := dual_small_rank3 (K:=K) (V:=H) hH
  obtain ⟨w,hw,hw0,hprop⟩:=threeDim_pair_space_has_rankone g.range hHd (by omega)
  obtain ⟨z0,rfl⟩:=hw
  have hz0:z0≠0:=by intro he;rw [he,map_zero] at hw0;exact hw0 rfl
  rcases hprop with hp|⟨c,hc⟩
  · have hs' : ∀ w:Fin 3→K,∃ a b c:K,w=a•eta+b•theta1+c•theta0:=by
      intro w
      obtain ⟨a,b,c,he⟩:=hspan w
      exact ⟨a,c,b,by rw [he];abel⟩
    apply h.three_rankone_word_response_ge_five eta theta1 theta0 heta h0 hs' h1 hnz ht z0 hz0
    intro u;funext s
    rw [←hcoord z0 theta0 u s]
    change dualRowEval H theta0 z0=0 at hp
    rw [hp,LinearMap.zero_apply]
    rfl
  · let theta':=theta1-c•theta0
    have hth':theta'∉K∙eta := by
      intro he
      apply hth
      have hh:(K∙eta:Submodule K (Fin 3→K))≤K∙eta⊔K∙theta0:=le_sup_left
      have hh':(K∙theta0:Submodule K (Fin 3→K))≤K∙eta⊔K∙theta0:=le_sup_right
      have hsum:theta'+c•theta0∈(K∙eta⊔K∙theta0:Submodule K (Fin 3→K)):=Submodule.add_mem _ (hh he) (Submodule.smul_mem _ c (hh' (Submodule.mem_span_singleton_self _)))
      simpa [theta'] using hsum
    have hs' : ∀ w:Fin 3→K,∃ a b d:K,w=a•eta+b•theta0+d•theta':=by
      intro w
      obtain ⟨a,b,d,he⟩:=hspan w
      refine ⟨a,b+d*c,d,?_⟩
      rw [he]
      change a•eta+b•theta0+d•theta1=a•eta+(b+d*c)•theta0+d•(theta1-c•theta0)
      rw [add_smul,smul_sub,smul_smul]
      abel
    apply h.three_rankone_word_response_ge_five eta theta0 theta' heta hth' hs' h1 hnz ht z0 hz0
    intro u;funext s
    change dualRowEval H theta1 z0=c•dualRowEval H theta0 z0 at hc
    have hh:=LinearMap.congr_fun hc ⟨h.secondRowMap eta u (Pi.single s (1:K)),hrow u ⟨_,rfl⟩⟩
    change dualRowEval H theta1 z0 _=c*dualRowEval H theta0 z0 _ at hh
    rw [hcoord,hcoord] at hh
    change Matrix.mulVec (h.secondRep eta u z0).val (theta1-c•theta0) s=0
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
    exact sub_eq_zero.mpr hh

#print axioms MatrixTape.BrentExact.second_small_row_response_ge_five
end M3Foundation
