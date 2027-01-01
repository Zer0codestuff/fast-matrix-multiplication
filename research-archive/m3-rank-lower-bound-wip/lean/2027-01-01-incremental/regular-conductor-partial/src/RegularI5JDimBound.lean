import RegularLiteralD7Assembly
import RegularJActualRelation
import LiteralWeakCaps
/-! All literal D-relations on J lift to genuine A testers, with
station annihilation by the exact pure intersection. Since the only
possible additional support consists of two extras, their space has
dimension at most one by the native two-support minimum. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_J_supported_relation_dim_le_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hG:Gᶜ.card=5) (hJG:J⊆G) (hJ:J.card≤3)
    (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hPure:(labelSpan (K:=K) T.W J)⊓(dropResponseRows axes).ker=pureStationPlane a k)
    (hker:(literalDMap T G axes k).ker=(retainedAlphaLin T G).range)
    (hAlpha:Function.Injective (retainedAlphaLin T G)):
    Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G J)).ker≤1:=by
  let D:=literalDMap T G axes k
  let F:=D.comp (extendJToG (K:=K) G J)
  let A:=retainedAlphaLin T G
  let Q:=LinearEquiv.ofInjective A hAlpha
  let R:=((extendJToG (K:=K) G J).domRestrict F.ker).codRestrict A.range (fun x=>by
    change extendJToG G J x.val∈(retainedAlphaLin T G).range
    rw [←hker]
    exact x.property)
  let L:=Q.symm.toLinearMap.comp R
  have hL:Function.Injective L:=by
    intro x y he
    have hh:=Q.symm.injective he
    apply Subtype.ext
    apply extendJToG_injective G J hJG
    exact congrArg Subtype.val hh
  have hEq(x:F.ker):A (L x)=extendJToG G J x.val:=by
    have hh:=congrArg Subtype.val (Q.apply_symm_apply (R x))
    exact hh
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  let H:=J∪(Gᶜ\J0)
  have hH:H.card≤5:=by
    have hh:=Finset.card_union_le J (Gᶜ\J0)
    rw [Finset.card_sdiff_of_subset hsub,hG,h3] at hh
    exact hh.trans (by omega)
  have hSup:supported T.rotate H L.range:=by
    rintro C ⟨x,rfl⟩ i hi
    have hAlphaJ(j:I)(hj:j∈G)(hn:j∉J):T.alpha (L x) j=0:=by
      have hh:=congrFun (hEq x) (⟨j,hj⟩:G)
      change T.alpha (L x) j=extendJToG G J x.val ⟨j,hj⟩ at hh
      simpa [extendJToG,hn] using hh
    have hn:i∉J:=fun h=>hi (Finset.mem_union_left _ h)
    by_cases hI:i∈G
    · exact hAlphaJ i hI hn
    · have hJ0:i∈J0:=by
        by_contra he
        exact hi (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hI,he⟩))
      have hAa:=literal_supported_relation_ann_station h G J hJG a k hk axes haxes hV hPure (L x) hAlphaJ
      have hU:=rankOne_support3_bank h a s ha hs (by simp) h3
      obtain ⟨r,hr⟩:=pointBank_outer_exists a (T.U i) (hU ▸ activeU_mem T J0 i hJ0)
      change Matrix.trace (L x*T.U i)=0
      rw [hr,Matrix.mul_vecMulVec,hAa,Matrix.zero_vecMulVec,Matrix.trace_zero]
  have hdim:Module.finrank K L.range=Module.finrank K F.ker:=LinearMap.finrank_range_of_inj hL
  by_contra! hbad
  change 1<Module.finrank K F.ker at hbad
  have hn:=native_two_support h.rotate H L.range hSup (by omega)
  rw [Fintype.card_fin] at hn
  omega

theorem I5_J_full_support_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (hJ:J.card=3) (k v r:Fin 3→K)
    (hk:k≠0) (hv:v≠0) (hr:r≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hW:Module.finrank K (labelSpan (K:=K) T.W J)=3)
    (axes:Fin 2→Fin 3) (hLine:Module.finrank K ((labelSpan (K:=K) T.W J).map (dropResponseRows axes))=1)
    (hA:∀ i∈G,i∉J→T.alpha (Matrix.vecMulVec v r) i=0)
    (hActive:∀ i∈J,T.alpha (Matrix.vecMulVec v r) i≠0)
    (hDim:Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G J)).ker≤1):False:=by
  classical
  let X:=bankMap (K:=K) (fun i:J=>T.W i.val)
  have hi:Function.Injective X:=by
    have hh:=X.finrank_range_add_finrank_ker
    rw [bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hJ] at hh
    change Module.finrank K (labelSpan (K:=K) T.W J)+Module.finrank K X.ker=3 at hh
    rw [hW] at hh
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hs(h0:Fin 3→K)(hh:dotProduct h0 v=0):
      X (fun i:J=>T.alpha (Matrix.vecMulVec v r) i.val*dotProduct h0 ((T.V i.val).mulVec k))=0:=by
    have hn:=literal_alpha_native_outer h G k h0 hV (Matrix.vecMulVec v r)
    rw [Matrix.vecMul_vecMulVec,hh,zero_smul,Matrix.vecMulVec_zero] at hn
    have he:∑ i:G,(T.alpha (Matrix.vecMulVec v r) i.val*dotProduct h0 ((T.V i.val).mulVec k))•T.W i.val=
      ∑ i:J,(T.alpha (Matrix.vecMulVec v r) i.val*dotProduct h0 ((T.V i.val).mulVec k))•T.W i.val:=by
      let f:I→Matrix (Fin 3) (Fin 3) K:=fun i=>(T.alpha (Matrix.vecMulVec v r) i*dotProduct h0 ((T.V i).mulVec k))•T.W i
      calc
        _ = ∑ i∈G,f i:=(Finset.sum_subtype G (fun _=>Iff.rfl) f).symm
        _ = ∑ i∈J,f i:=(Finset.sum_subset hJG (fun i hi hnot=>by dsimp [f];rw [hA i hi hnot,zero_mul,zero_smul])).symm
        _ = _:=Finset.sum_subtype J (fun _=>Iff.rfl) f
    rw [he] at hn
    exact hn
  have hProp(i:J):(T.V i.val).mulVec k∈K∙v:=by
    rw [←laneAnnihilator_twice (K∙v)]
    apply (Submodule.mem_dualAnnihilator (dotLin ((T.V i.val).mulVec k))).mpr
    intro h0 hh
    have hv0:dotProduct h0 v=0:=(Submodule.mem_dualAnnihilator (dotLin h0)).mp hh v (Submodule.mem_span_singleton_self v)
    have hzero:=hi ((hs h0 hv0).trans X.map_zero.symm)
    have he:=congrFun hzero i
    change T.alpha (Matrix.vecMulVec v r) i.val*dotProduct h0 ((T.V i.val).mulVec k)=0 at he
    change dotProduct ((T.V i.val).mulVec k) h0=0
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp he).resolve_left (hActive i.val i.property)
  let D:=literalDMap T G axes k
  let F:=D.comp (extendJToG (K:=K) G J)
  let H:=(labelSpan (K:=K) T.W J).map (dropResponseRows axes)
  obtain ⟨l,hl,hl0⟩:∃ l:H,l≠0∧(l:H).val≠0:=by
    have hH:Module.finrank K H=1:=hLine
    have hn:H≠⊥:=by intro he;rw [he,finrank_bot] at hH;omega
    obtain ⟨l,hl,hl0⟩:=(Submodule.ne_bot_iff _).mp hn
    exact ⟨⟨l,hl⟩,fun he=>hl0 (congrArg Subtype.val he),hl0⟩
  have hHL:K∙l.val=H:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr l.property) (by rw [finrank_span_singleton hl0];exact hLine.le)
  have hF:F.range≤K∙Matrix.vecMulVec l.val v:=by
    rintro _ ⟨x,rfl⟩
    change (∑ i:G,((extendJToG G J) x i)•Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) ((T.V i.val).mulVec k))∈_
    apply Submodule.sum_mem
    intro i hi
    by_cases hI:i.val∈J
    · apply Submodule.smul_mem
      have hh:dropResponseRows axes (T.W i.val)∈H:=⟨T.W i.val,Submodule.subset_span ⟨⟨i.val,hI⟩,rfl⟩,rfl⟩
      rw [←hHL] at hh
      obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hh
      obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp (hProp ⟨i.val,hI⟩)
      exact Submodule.mem_span_singleton.mpr ⟨a*b,by rw [←ha,←hb,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul]⟩
    · rw [show (extendJToG G J) x i=0 by simp [extendJToG,hI],zero_smul]
      exact Submodule.zero_mem _
  have hfRank:Module.finrank K F.range≤1:=(Submodule.finrank_mono hF).trans ((finrank_span_le_card _).trans (by simp))
  have hh:=F.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hJ] at hh
  change Module.finrank K F.ker≤1 at hDim
  omega

#print axioms I5_J_supported_relation_dim_le_one
#print axioms I5_J_full_support_impossible
end M3Atoms
