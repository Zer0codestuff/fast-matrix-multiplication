import RegularI5ThinEight
/-! Close the nonzero-line-image old moment. Literal row specialization
places all five omitted and all m(u)-active labels in one thin bank;
the remaining eight form an exact common-row native plane. Its W
span has dimension at most five, so its native annihilator has
dimension at least four. The all-old relations force that annihilator
into the three-dimensional old point bank, contradiction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem old_moment_nonzero_line_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I=21)
    (eta a k theta u:Fin 3→K) (ha:a≠0) (hk:k≠0) (hu:u≠0) (htheta:theta≠0)
    (G:Finset I) (hG:G.card=16) (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hA:∀ w:(dotLin a).ker,∀ i∉G,T.alpha (Matrix.vecMulVec theta w.val) i=0)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ w:(dotLin a).ker,∀ i:G,T.maskLin eta u i.val*T.alpha (Matrix.vecMulVec theta w.val) i.val=
      T.maskLin eta k i.val*T.maskLin eta (L w) i.val)
    (hLine:L.range≤K∙u) (hL0:L≠0)
    (hK:stationInnerKernel T Gᶜ a=K∙theta) (hGen:FixedI5MomentGeneric T eta a k Gᶜ)
    (hPlane:EvalPlaneCapacity T eta):False:=by
  classical
  let H:=G.filter (fun i=>T.maskLin eta u i≠0)
  let Z:=G.filter (fun i=>T.maskLin eta u i=0)
  have hZG:Z⊆G:=Finset.filter_subset _ _
  have hH_G:H⊆G:=Finset.filter_subset _ _
  have hZ8:Z.card≤8:=by
    apply hPlane ((dotLin u).ker) (dotLin_kernel_finrank_two u hu) Z
    intro i hi
    change dotProduct u ((T.U i).mulVec eta)=0
    rw [←T.maskLin_dot]
    exact (Finset.mem_filter.mp hi).2
  have hPart:H.card+Z.card=G.card:=by
    simpa [H,Z] using (Finset.card_filter_add_card_filter_not (s:=G) (fun i=>T.maskLin eta u i≠0))
  have hH:H.Nonempty:=Finset.card_pos.mp (by omega)
  have hRank:=old_moment_nonzero_literal_row_rank_one T eta a k theta u hu htheta G hm L hL hLine hL0 hK hGen
  obtain ⟨p,hp,hrow⟩:=literal_retained_row_rank_one_factors T eta k H hH
    (fun i hi=>hm i (hH_G hi)) hRank
  have hBig(i:I)(hi:i∉Z):Matrix.vecMul k (T.U i)∈K∙p:=by
    by_cases hI:i∈G
    · exact hrow i (Finset.mem_filter.mpr ⟨hI,fun he=>hi (Finset.mem_filter.mpr ⟨hI,he⟩)⟩)
    · rw [hU i hI];exact Submodule.zero_mem _
  have hThin:=exact_thin_row_capacity h.rotate hi.le k p hk hp Zᶜ
    (fun i hi=>by change Matrix.vecMul k (T.U i)∈K∙p;exact hBig i (Finset.mem_compl.mp hi))
  rw [Finset.card_compl,hi] at hThin
  have hZ:Z.card=8:=by omega
  let P:=(dotLin p).ker
  have hP:Module.finrank K P=2:=dotLin_kernel_finrank_two p hp
  have hSup(x:Fin 3→K)(hx:x∈P)(i:I)(hi:i∉Z):T.alpha (Matrix.vecMulVec x k) i=0:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hBig i hi)
    rw [alpha_outer_eval,←hc,smul_dotProduct,show dotProduct p x=0 from hx,smul_zero]
  have hW:=native_common_row_eight_other_rank_five h.rotate hi.le P hP k hk Z hZ hSup
  change Module.finrank K (labelSpan (K:=K) T.W Z)≤5 at hW
  let F:=(supportRestrict Z).comp T.gammaLin
  have hF:F.range=T.testCode.map (supportRestrict Z):=by
    change ((supportRestrict Z).comp T.gammaLin).range=_
    rw [LinearMap.range_comp]
    rfl
  have hd:=F.finrank_range_add_finrank_ker
  rw [hF,literal_test_restriction_rank T Z,Module.finrank_matrix,Module.finrank_self] at hd
  simp only [Fintype.card_fin] at hd
  have hE:4≤Module.finrank K F.ker:=by omega
  have hCcol:F.ker≤pointBank a:=by
    intro C hC q
    have hGamma(i:I)(hi:i∈Z):T.gamma C i=0:=congrFun (LinearMap.mem_ker.mp hC) ⟨i,hi⟩
    have hP0:P≠⊥:=by intro he;rw [he,finrank_bot] at hP;omega
    obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hP0
    have hProd:=alpha_gamma_disjoint_zero_product h Z (Matrix.vecMulVec x k) C (hSup x hx) hGamma
    rw [Matrix.vecMulVec_mul] at hProd
    have hkC:Matrix.vecMul k C=0:=outer_left_injective x hx0 (by simpa using hProd)
    have hRow(w:(dotLin a).ker):Matrix.vecMul w.val C=0:=by
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hLine ⟨w,rfl⟩)
      let A:=Matrix.vecMulVec theta w.val-c•Matrix.vecMulVec eta k
      have hA0(i:I)(hi:i∉Z):T.alpha A i=0:=by
        have hEq:T.alpha A i=T.alpha (Matrix.vecMulVec theta w.val) i-c*T.maskLin eta k i:=by
          change T.alphaLin (_-_) i=_
          rw [map_sub,Pi.sub_apply,map_smul,Pi.smul_apply,MatrixTape.alphaLin_apply,MatrixTape.alphaLin_apply]
          simp only [alpha_outer_eval,T.maskLin_dot,Matrix.dotProduct_mulVec,smul_eq_mul]
        rw [hEq]
        by_cases hI:i∈G
        · have hu0:T.maskLin eta u i≠0:=fun hz=>hi (Finset.mem_filter.mpr ⟨hI,hz⟩)
          have hh:=hL w ⟨i,hI⟩
          rw [←hc,map_smul,Pi.smul_apply,smul_eq_mul] at hh
          apply sub_eq_zero.mpr
          apply mul_left_cancel₀ hu0
          linear_combination hh
        · rw [hA w i hI,T.maskLin_dot,Matrix.dotProduct_mulVec,hU i hI,zero_dotProduct,mul_zero,sub_zero]
      have hP:=alpha_gamma_disjoint_zero_product h Z A C hA0 hGamma
      change (Matrix.vecMulVec theta w.val-c•Matrix.vecMulVec eta k)*C=0 at hP
      rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,hkC,Matrix.vecMulVec_zero,smul_zero,sub_zero] at hP
      exact outer_left_injective theta htheta (by simpa using hP)
    rw [←laneAnnihilator_twice (K∙a)]
    apply (Submodule.mem_dualAnnihilator (dotLin (fun p=>C p q))).mpr
    intro v hv
    have hv0:dotProduct a v=0:=by
      have hh:dotProduct v a=0:=(Submodule.mem_dualAnnihilator (dotLin v)).mp hv a (Submodule.mem_span_singleton_self a)
      rwa [dotProduct_comm]
    have hh:=congrFun (hRow ⟨v,hv0⟩) q
    change dotProduct (fun p=>C p q) v=0
    rw [dotProduct_comm]
    exact hh
  have hdim:=Submodule.finrank_mono hCcol
  rw [pointBank_finrank a ha,Fintype.card_fin] at hdim
  omega

#print axioms old_moment_nonzero_line_impossible
end M3Atoms
