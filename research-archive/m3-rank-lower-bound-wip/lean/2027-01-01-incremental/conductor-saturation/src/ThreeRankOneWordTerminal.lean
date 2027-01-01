import NativeRowRankThree
import SecondResponseBudget
/-! A rank-one conductor word with a fixed physical output row forces
second-response span dimension at least five when t=3. Exact proof by
kernel projection, Hopf and a fixed one-line rowbank. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

noncomputable def MatrixTape.BrentExact.secondResponseInput
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta theta:Fin 3→K) :
    (Fin 3→K)→ₗ[K](T.secondZ eta→ₗ[K](Fin 3→K)) where
  toFun u:=h.secondResponse eta u theta
  map_add' u v:=by
    apply LinearMap.ext
    intro z
    funext s
    have he: (h.secondRep eta (u+v) z).val=(h.secondRep eta u z).val+(h.secondRep eta v z).val:=
      congrArg Subtype.val ((h.secondRepInput eta z).map_add u v)
    change (h.secondRep eta (u+v) z).val.mulVec theta s=(h.secondRep eta u z).val.mulVec theta s+(h.secondRep eta v z).val.mulVec theta s
    rw [he,Matrix.add_mulVec]
    rfl
  map_smul' c u:=by
    apply LinearMap.ext
    intro z
    funext s
    have he:(h.secondRep eta (c•u) z).val=c•(h.secondRep eta u z).val:=congrArg Subtype.val ((h.secondRepInput eta z).map_smul c u)
    change (h.secondRep eta (c•u) z).val.mulVec theta s=c*(h.secondRep eta u z).val.mulVec theta s
    rw [he,Matrix.smul_mulVec]
    rfl

theorem MatrixTape.BrentExact.three_rankone_word_response_ge_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta theta0 theta1:Fin 3→K)
    (heta:eta≠0) (hth:theta1∉K∙eta)
    (hspan:∀ w:Fin 3→K,∃ a b c:K,w=a•eta+b•theta0+c•theta1)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=3)
    (z0:T.secondZ eta) (hz0:z0≠0) (hz:∀ u,(h.secondRep eta u z0).val.mulVec theta1=0) :
    5≤Module.finrank K (h.secondResponseSpace eta) := by
  let Z:=T.secondZ eta
  let A:=h.secondResponseInput eta theta0
  let B:=h.secondResponseInput eta theta1
  let f:((Fin 3→K)×(Fin 3→K))→ₗ[K](Z→ₗ[K](Fin 3→K)):=A.comp (LinearMap.fst K _ _)+B.comp (LinearMap.snd K _ _)
  have hfR:f.range≤h.secondResponseSpace eta := by
    rintro w ⟨⟨u,v⟩,rfl⟩
    exact Submodule.add_mem _ (Submodule.subset_span ⟨(u,theta0),rfl⟩) (Submodule.subset_span ⟨(v,theta1),rfl⟩)
  have hK0 (u v:Fin 3→K) (hK:(u,v)∈f.ker) : u=0 := by
    have he:=LinearMap.congr_fun (show f (u,v)=0 from hK) z0
    change (h.secondRep eta u z0).val.mulVec theta0+(h.secondRep eta v z0).val.mulVec theta1=0 at he
    rw [hz,add_zero] at he
    by_contra hu
    apply h.secondRep_nonzero eta h1 hnz u hu z0 (fun h0=>hz0 (Subtype.ext h0))
    ext s p
    have hh: (h.secondRep eta u z0).val.mulVec (Pi.single p (1:K))=0:=by
      obtain ⟨a,b,c,heq⟩:=hspan (Pi.single p 1)
      rw [heq,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
        h.secondRep_zero,he,hz,smul_zero,smul_zero,smul_zero,zero_add,zero_add]
    exact congrFun (by simpa only [Matrix.mulVec_single_one] using hh : (h.secondRep eta u z0).val.col p=0) s
  by_contra! hbad
  have hR : Module.finrank K f.range≤Module.finrank K (h.secondResponseSpace eta):=Submodule.finrank_mono hfR
  have hd:=LinearMap.finrank_range_add_finrank_ker f
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hkd:2≤Module.finrank K f.ker:=by omega
  let E:=f.ker.map (LinearMap.snd K _ _)
  have hE:Module.finrank K E=Module.finrank K f.ker:=by
    let g: f.ker→ₗ[K](Fin 3→K):=(LinearMap.snd K _ _).comp f.ker.subtype
    have hi:Function.Injective g:=by
      intro x y he
      apply Subtype.ext;apply Prod.ext
      · rw [hK0 x.val.1 x.val.2 x.property,hK0 y.val.1 y.val.2 y.property]
      · exact he
    have hr:g.range=E:=by rw [LinearMap.range_comp,Submodule.range_subtype]
    have hh:=LinearMap.finrank_range_of_inj hi
    rwa [hr] at hh
  have hzero (u:Fin 3→K) (hu:u∈E) (z:Z):(h.secondRep eta u z).val.mulVec theta1=0 := by
    obtain ⟨⟨v,w⟩,hw,rfl⟩:=hu
    have hv:=hK0 v w hw
    have he:=LinearMap.congr_fun (show f (v,w)=0 from hw) z
    rw [hv] at he
    change A 0 z+B w z=0 at he
    rw [map_zero,LinearMap.zero_apply,zero_add] at he
    exact he
  let N:=E.map (T.maskLin eta)
  have hmask:Function.Injective (T.maskLin eta) := by
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord heta
    intro u v he
    have he' := h.alphaLin_injective he
    funext p
    exact mul_left_cancel₀ hq (congrFun (congrFun he' q) p)
  have hN:Module.finrank K N=Module.finrank K E:=
    (Submodule.equivMapOfInjective _ hmask E).finrank_eq.symm
  have hN0:N≠⊥:=by intro he;rw [he,finrank_bot,hE] at hN;omega
  have hZ0:Z≠⊥:=by intro he;change Module.finrank K Z=3 at ht;rw [he,finrank_bot] at ht;omega
  have hzfree:∀ m∈N,∀ n∈Z,m≠0→n≠0→m*n≠0:=by
    rintro m ⟨u,hu,rfl⟩ n hn hm hn0
    exact h.secondCode_mul_ne_zero eta h1 hnz u (fun h0=>hm (by rw [h0,map_zero])) ⟨n,hn⟩ (fun he=>hn0 (congrArg Subtype.val he))
  have hprod:=productSpan_finrank_hopf N Z hN0 hZ0 hzfree
  change Module.finrank K Z=3 at ht
  rw [hN,hE,ht] at hprod
  let H:=laneAnnihilator (K∙eta⊔K∙theta1)
  have hH:Module.finrank K H=1:=by
    have hh:=laneAnnihilator_finrank (K∙eta⊔K∙theta1 : Submodule K (Fin 3→K))
    rw [Submodule.finrank_sup_span_singleton hth,finrank_span_singleton heta,Fintype.card_fin] at hh
    change Module.finrank K H+2=3 at hh
    omega
  let P:=(columnBank (Q:=Fin 3) H).comap (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have hP:Module.finrank K P≤3:=by
    let tr:Matrix (Fin 3) (Fin 3) K≃ₗ[K]Matrix (Fin 3) (Fin 3) K:=Matrix.transposeLinearEquiv _ _ _ _
    have hh:=LinearMap.finrank_le_finrank_of_injective (f:=((tr.toLinearMap.comp P.subtype).codRestrict (columnBank H) (fun x=>x.property)))
      (fun x y he=>Subtype.ext (tr.injective (congrArg Subtype.val he)))
    rw [columnBank_finrank,hH,Fintype.card_fin] at hh
    exact hh
  have hBmem (u:Fin 3→K) (hu:u∈E) (z:Z):(h.secondRep eta u z).val∈P := by
    intro s
    change dotLin (fun p=>(h.secondRep eta u z).val s p)∈(K∙eta⊔K∙theta1 : Submodule K (Fin 3→K)).dualAnnihilator
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    have hle:(K∙eta⊔K∙theta1:Submodule K (Fin 3→K))≤(dotLin (fun p=>(h.secondRep eta u z).val s p)).ker:=by
      apply sup_le
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        exact congrFun (h.secondRep_zero eta u z) s
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        exact congrFun (hzero u hu z) s
    exact hle hx
  have hProd:productSpan N Z≤P.map T.betaLin := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,⟨u,hu,rfl⟩,n,hn,rfl⟩
    exact ⟨(h.secondRep eta u ⟨n,hn⟩).val,hBmem u hu ⟨n,hn⟩,h.beta_secondRep eta u ⟨n,hn⟩⟩
  have hdim:=Submodule.finrank_mono hProd
  rw [←(Submodule.equivMapOfInjective T.betaLin h.betaLin_injective P).finrank_eq] at hdim
  omega

#print axioms MatrixTape.BrentExact.three_rankone_word_response_ge_five
end M3Foundation
