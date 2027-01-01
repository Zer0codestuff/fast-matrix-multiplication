import RegularI5JordanRankOne
import RegularI5FixedR2Q6
import RegularFixedMaskOnPlane
/-! An actual station inside five labels in a fixed literal U plane
leaves two nonstationary quotient factors. Their physical quotient
is one-dimensional on the left, so the two literal source rows are
either proportional or independent. Derive all R1/R2 native guards. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

structure FixedI5Extras
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (G J:Finset I) (a:Fin 3→K) where
  e:I
  f:I
  hef:e≠f
  heJ:e∉J
  hfJ:f∉J
  heG:e∉G
  hfG:f∉G
  hcover:∀ i∉G,i≠e→i≠f→i∈J
  heEval:(T.U e).mulVec eta∉K∙a
  hfEval:(T.U f).mulVec eta∉K∙a

theorem fixed_I5_extras
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (G:Finset I) (hG:Gᶜ.card=5)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta):
    Nonempty (FixedI5Extras T eta G (activeSlice T (Matrix.vecMulVec a s)) a):=by
  classical
  let J:=activeSlice T (Matrix.vecMulVec a s)
  have hc:(Gᶜ\J).card=2:=by rw [Finset.card_sdiff_of_subset hsub,hG,h3]
  obtain ⟨e,f,hef,heq⟩:=Finset.card_eq_two.mp hc
  have he:e∈Gᶜ\J:=by rw [heq];simp
  have hf:f∈Gᶜ\J:=by rw [heq];simp
  have hEval(i:I)(hi:i∉J):(T.U i).mulVec eta∉K∙a:=by
    intro hz
    have hh:=hcap a ha (insert i J) (fun j hj=>by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hz
      · exact station_eval_point_membership h eta a s ha hs h3 j hj)
    rw [Finset.card_insert_of_notMem hi,h3] at hh
    omega
  exact ⟨⟨e,f,hef,(Finset.mem_sdiff.mp he).2,(Finset.mem_sdiff.mp hf).2,
    Finset.mem_compl.mp (Finset.mem_sdiff.mp he).1,Finset.mem_compl.mp (Finset.mem_sdiff.mp hf).1,
    (fun i hi hne hnf=>by by_contra hn
                          have hh:i∈Gᶜ\J:=Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hi,hn⟩
                          rw [heq] at hh
                          exact (Finset.mem_insert.mp hh).elim hne (fun he=>hnf (Finset.mem_singleton.mp he))),
    hEval e (Finset.mem_sdiff.mp he).2,hEval f (Finset.mem_sdiff.mp hf).2⟩⟩

theorem fixed_plane_row_coordinate
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I)
    (a k x p:Fin 3→K) (ha:a≠0) (hk:k≠0) (hx:x∉K∙a)
    (hka:dotProduct k a=0) (hkx:dotProduct k x=0)
    (hpa:dotProduct p a=0) (hpx:dotProduct p x=1)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0):
    ∀ q:Fin 3→K,dotProduct q a=0→∀ i∉G,Matrix.vecMul q (T.U i)=dotProduct q x•Matrix.vecMul p (T.U i):=by
  have hp:p∉K∙k:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    rw [←ht,smul_dotProduct,hkx,smul_zero] at hpx
    exact zero_ne_one hpx
  have hEq:K∙k⊔K∙p=(dotLin a).ker:=pair_span_eq_ann k p a hk hp ha hka hpa
  intro q hq i hi
  have hQ:q∈K∙k⊔K∙p:=by rw [hEq];change dotProduct a q=0;rwa [dotProduct_comm]
  obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hQ
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hu
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hv
  have hq':q=c•k+d•p:=by rw [hc,hd,he]
  rw [hq',Matrix.add_vecMul,Matrix.smul_vecMul,Matrix.smul_vecMul,hU i hi,smul_zero,zero_add]
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,hkx,hpx,smul_eq_mul,smul_eq_mul,mul_zero,mul_one,zero_add]

theorem fixed_plane_quotient_independent
    (U V:Matrix (Fin 3) (Fin 3) K) (a p:Fin 3→K) (hpa:dotProduct p a=0)
    (hu:Matrix.vecMul p U≠0) (hv:Matrix.vecMul p V∉K∙Matrix.vecMul p U):
    LinearIndependent K ![(pointBank a).mkQ U,(pointBank a).mkQ V]:=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro x hx
  rw [Fin.sum_univ_two] at hx
  have hM:(pointBank a).mkQ (x 0•U+x 1•V)=0:=by
    rw [map_add,map_smul,map_smul]
    exact hx
  have hp:x 0•U+x 1•V∈pointBank a:=by
    have hh:=LinearMap.mem_ker.mpr hM
    rwa [Submodule.ker_mkQ] at hh
  have h0:Matrix.vecMul p (x 0•U+x 1•V)=0:=by
    funext j
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hp j)
    change dotProduct p (fun q=>(x 0•U+x 1•V) q j)=0
    rw [←ht,dotProduct_smul,hpa,smul_zero]
  rw [Matrix.vecMul_add,Matrix.vecMul_smul,Matrix.vecMul_smul] at h0
  have hx1:x 1=0:=by
    by_contra hn
    apply hv
    refine Submodule.mem_span_singleton.mpr ⟨-(x 0)/(x 1),?_⟩
    have hh:=eq_neg_of_add_eq_zero_right h0
    have hz:=congrArg (fun w:Fin 3→K=>(x 1)⁻¹•w) hh
    rw [smul_smul,inv_mul_cancel₀ hn,one_smul,←neg_smul,smul_smul] at hz
    simpa [div_eq_mul_inv,mul_comm,neg_mul] using hz.symm
  rw [hx1,zero_smul,add_zero] at h0
  have hx0:x 0=0:=(smul_eq_zero.mp h0).resolve_right hu
  intro j
  fin_cases j <;> assumption

theorem fixed_I5_quotient_cases
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (G:Finset I) (hG:Gᶜ.card=5)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta)
    (hka:dotProduct k a=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0):
    (∃ r:Fin 3→K,dotProduct r eta≠0∧TwoTransverseQuotientRows T eta a G∧
      (∀ p,dotProduct p a=0→∀ i∉G,Matrix.vecMul p (T.U i)∈K∙r)∧
      (∀ (v r':Fin 3→K),dotProduct r' a=0→∀ (i j:I),i∈Gᶜ\activeSlice T (Matrix.vecMulVec a s)→j∈Gᶜ\activeSlice T (Matrix.vecMulVec a s)→
        (T.alpha (Matrix.vecMulVec v r') i=0↔T.alpha (Matrix.vecMulVec v r') j=0)))∨
    ∃ (E:FixedI5Extras T eta G (activeSlice T (Matrix.vecMulVec a s)) a) (p theta:Fin 3→K),
      LinearIndependent K ![(pointBank a).mkQ (T.U E.e),(pointBank a).mkQ (T.U E.f)]∧
      p∉K∙k∧dotProduct p a=0∧theta∉K∙eta∧
      Matrix.vecMul p (T.U E.e)≠0∧Matrix.vecMul p (T.U E.f)∉K∙Matrix.vecMul p (T.U E.e)∧
      (∀ i∉G,T.alpha (Matrix.vecMulVec theta p) i=0):=by
  classical
  obtain ⟨E⟩:=fixed_I5_extras h eta a s ha hs G hG h3 hsub hcap
  let x:=(T.U E.e).mulVec eta
  have hx:x∉K∙a:=E.heEval
  have hkx:dotProduct k x=0:=by change dotProduct k ((T.U E.e).mulVec eta)=0;rw [Matrix.dotProduct_mulVec,hU E.e E.heG,zero_dotProduct]
  obtain ⟨p0,p,hp00,hp01,hpa,hpx⟩:=dual_probes_of_nonprop a x ha hx
  have hp:p∉K∙k:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    rw [←ht,smul_dotProduct,hkx,smul_zero] at hpx
    exact zero_ne_one hpx
  have hRow:=fixed_plane_row_coordinate T G a k x p ha hk hx hka hkx hpa hpx hU
  let r:=Matrix.vecMul p (T.U E.e)
  let t:=Matrix.vecMul p (T.U E.f)
  have hr:dotProduct r eta≠0:=by change dotProduct (Matrix.vecMul p (T.U E.e)) eta≠0;rw [←Matrix.dotProduct_mulVec];exact fun he=>zero_ne_one (he.symm.trans hpx)
  have ht:dotProduct t eta≠0:=by
    intro he
    apply E.hfEval
    have hk':dotProduct k ((T.U E.f).mulVec eta)=0:=by rw [Matrix.dotProduct_mulVec,hU E.f E.hfG,zero_dotProduct]
    exact two_annihilator_ray_given k p a hk hp ha hka hpa _ hk' (by rwa [Matrix.dotProduct_mulVec])
  have hr0:r≠0:=fun he=>hr (by rw [he,zero_dotProduct])
  have hOld(i:I)(hi:i∈activeSlice T (Matrix.vecMulVec a s)):Matrix.vecMul p (T.U i)=0:=by
    have hU':=rankOne_support3_bank h a s ha hs (by simp) h3
    funext q
    exact vector_in_ray_annihilated p a _ hpa ((hU' ▸ activeU_mem T _ i hi) q)
  by_cases hProp:t∈K∙r
  · obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hProp
    have hb0:b≠0:=fun he=>ht (by rw [←hb,he,zero_smul,zero_dotProduct])
    have hprop:∀ i∉G,∃ t':K,∀ q:Fin 3→K,dotProduct q a=0→
        Matrix.vecMul q (T.U i)=t'•Matrix.vecMul q (T.U E.e):=by
      intro i hi
      by_cases he:i=E.e
      · subst i;exact ⟨1,fun q hq=>by rw [one_smul]⟩
      by_cases hf:i=E.f
      · subst i
        refine ⟨b,fun q hq=>?_⟩
        rw [hRow q hq E.e E.heG,hRow q hq E.f E.hfG]
        change dotProduct q x•t=b•(dotProduct q x•r)
        rw [←hb,smul_comm]
      · refine ⟨0,fun q hq=>?_⟩
        rw [hRow q hq i hi,hOld i (E.hcover i hi he hf),smul_zero,zero_smul]
    have hquot:=two_quotient_rows_of_proportional_omitted_quotient T eta a G E.e ha E.heEval hprop
    have hrow:∀ q,dotProduct q a=0→∀ i∉G,Matrix.vecMul q (T.U i)∈K∙r:=by
      intro q hq i hi
      obtain ⟨y,hy⟩:=hprop i hi
      rw [hy q hq,hRow q hq E.e E.heG]
      exact (K∙r).smul_mem _ ((K∙r).smul_mem _ (Submodule.mem_span_singleton_self r))
    left
    refine ⟨r,hr,hquot,hrow,?_⟩
    intro v r' hra i j hi hj
    have heq(l:I)(hl:l∈Gᶜ\activeSlice T (Matrix.vecMulVec a s)):l=E.e∨l=E.f:=by
      by_contra! hz
      exact (Finset.mem_sdiff.mp hl).2 (E.hcover l (Finset.mem_compl.mp (Finset.mem_sdiff.mp hl).1) hz.1 hz.2)
    have hA(l:I)(hl:l∈Gᶜ\activeSlice T (Matrix.vecMulVec a s)):
      T.alpha (Matrix.vecMulVec v r') l=0↔dotProduct r' x*dotProduct r v=0:=by
      rw [alpha_outer_eval,hRow r' hra l (Finset.mem_compl.mp (Finset.mem_sdiff.mp hl).1),smul_dotProduct,smul_eq_mul]
      rcases heq l hl with he|hf
      · subst l;rfl
      · subst l
        change dotProduct r' x*dotProduct t v=0↔_
        rw [←hb,smul_dotProduct,smul_eq_mul]
        constructor
        · intro hh
          have he:b*(dotProduct r' x*dotProduct r v)=0:=by linear_combination hh
          exact (mul_eq_zero.mp he).resolve_left hb0
        · intro hh
          linear_combination b*hh
    exact (hA i hi).trans (hA j hj).symm
  · right
    have hInd:=fixed_plane_quotient_independent (T.U E.e) (T.U E.f) a p hpa hr0 hProp
    let L:=laneAnnihilator ((K∙r)⊔(K∙t))
    have hD:=laneAnnihilator_finrank ((K∙r)⊔(K∙t))
    rw [pair_span_finrank_two r t hr0 hProp,Fintype.card_fin] at hD
    have hL:L≠⊥:=by intro he;change Module.finrank K L+2=3 at hD;rw [he,finrank_bot] at hD;omega
    obtain ⟨theta,hth,hth0⟩:=(Submodule.ne_bot_iff _).mp hL
    have hrth:dotProduct r theta=0:=by
      rw [dotProduct_comm]
      exact (Submodule.mem_dualAnnihilator (dotLin theta)).mp hth r ((show K∙r≤(K∙r)⊔(K∙t) from le_sup_left) (Submodule.mem_span_singleton_self r))
    have htth:dotProduct t theta=0:=by
      rw [dotProduct_comm]
      exact (Submodule.mem_dualAnnihilator (dotLin theta)).mp hth t ((show K∙t≤(K∙r)⊔(K∙t) from le_sup_right) (Submodule.mem_span_singleton_self t))
    have hthEta:theta∉K∙eta:=by
      intro hh
      obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hh
      rw [←hb,dotProduct_smul,smul_eq_mul] at hrth
      have hb0:b=0:=(mul_eq_zero.mp hrth).resolve_right hr
      exact hth0 (by rw [←hb,hb0,zero_smul])
    refine ⟨E,p,theta,hInd,hp,hpa,hthEta,hr0,hProp,fun i hi=>?_⟩
    rw [alpha_outer_eval]
    by_cases he:i=E.e
    · subst i;exact hrth
    by_cases hf:i=E.f
    · subst i;exact htth
    · rw [hOld i (E.hcover i hi he hf),zero_dotProduct]

#print axioms fixed_I5_quotient_cases
end M3Atoms
