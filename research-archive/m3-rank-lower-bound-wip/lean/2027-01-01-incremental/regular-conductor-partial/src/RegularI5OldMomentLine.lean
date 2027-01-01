import RegularQ5CommonZero
import RegularJSelectAtom
import RegularQ5L4Terminal
/-! An all-old extra moment lift in the R2 chart has image in the
single common-row input line. If the image is not in that line, all
non-common-zero labels have m(u) nonzero; choose a nonzero row in
the kernel of the second coefficient of the lift. The resulting
linear pencil tester is then supported only on J, contradicting
the two-dimensional pure station bank in W_J. No generic transport
or rank specialization is needed for this part. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem small_opposite_support_conflicts_pure_plane
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (J:Finset I) (hJ:J.card≤3) (a k:Fin 3→K) (ha:a≠0) (hk:k≠0)
    (hplane:∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J)
    (A:Matrix (Fin 3) (Fin 3) K) (hA:A≠0)
    (hSup:∀ i∉J,T.alpha A i=0):False:=by
  classical
  let S:=activeSlice T.rotate A
  have hSJ:S⊆J:=by
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hSup i hn)
  have hS:S.card≤3:=(Finset.card_le_card hSJ).trans hJ
  have hd:=native_slice_support_rank h.rotate A
  change 3*Module.finrank K A.mulVecLin.range≤S.card at hd
  obtain ⟨v,r,hv,hr,hEq⟩:=matrix_outer_of_range_le_one A hA (by omega)
  have hMass:=rankOne_support_mass h.rotate v r hv hr
  rw [←hEq,Fintype.card_fin] at hMass
  change 3≤S.card at hMass
  have hS3:S.card=3:=by omega
  have hSJ':S=J:=Finset.eq_of_subset_of_card_le hSJ (by omega)
  have hW:=rankOne_support3_transpose_bank h.rotate v r hv hr (by simp) (hEq ▸ hS3)
  exact row_pointbank_conflict_pure_plane T J a k r ha hk hr hplane (fun i hi=>hW i (by rw [←hEq];change i∈S;rwa [hSJ']))

theorem old_moment_lift_image_common_line
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k theta u v:Fin 3→K) (heta:eta≠0) (ha:a≠0) (hk:k≠0) (hTheta:theta∉K∙eta)
    (hu:u≠0) (hv:v∉K∙u)
    (G:Finset I) (hm:∀ i∈G,T.maskLin eta k i≠0) (hm0:∀ i∉G,T.maskLin eta k i=0)
    (hcap:EvalPointCapacity T eta)
    (hA:∀ w:(dotLin a).ker,∀ i∉G,T.alpha (Matrix.vecMulVec theta w.val) i=0)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ w:(dotLin a).ker,∀ i:G,T.maskLin eta u i.val*T.alpha (Matrix.vecMulVec theta w.val) i.val=
      T.maskLin eta k i.val*T.maskLin eta (L w) i.val)
    (hJ:(commonZeroLabels T eta G u v).Nonempty)
    (hPlane:∀ w:(dotLin a).ker,Matrix.vecMulVec k w.val∈labelSpan (K:=K) T.W (commonZeroLabels T eta G u v)):
    L.range≤K∙u:=by
  classical
  let J:=commonZeroLabels T eta G u v
  have hJle:J.card≤3:=commonZeroLabels_eval_ray T eta u v k hu hv G hm hcap
  have hIm:∀ w:(dotLin a).ker,L w∈(K∙u)⊔(K∙v):=by
    intro w
    obtain ⟨i,hi⟩:=hJ
    have hiG:i∈G:=(Finset.mem_filter.mp hi).1
    have hu0:T.maskLin eta u i=0:=(Finset.mem_filter.mp hi).2.1
    have hv0:T.maskLin eta v i=0:=(Finset.mem_filter.mp hi).2.2
    let b:Fin 3→K:=(T.U i).mulVec eta
    have hb:b≠0:=by intro hz;apply hm i hiG;rw [T.maskLin_dot];change dotProduct k b=0;rw [hz,dotProduct_zero]
    have hEq: (K∙u)⊔(K∙v)=(dotLin b).ker:=pair_span_eq_ann u v b hu hv hb
      (by rw [←T.maskLin_dot];exact hu0) (by rw [←T.maskLin_dot];exact hv0)
    rw [hEq]
    have hh:=hL w ⟨i,hiG⟩
    rw [hu0,zero_mul] at hh
    have hl:T.maskLin eta (L w) i=0:=(mul_eq_zero.mp hh.symm).resolve_left (hm i hiG)
    change dotProduct b (L w)=0
    rw [dotProduct_comm,←T.maskLin_dot]
    exact hl
  have hcoeff(w:(dotLin a).ker):∃ b c:K,L w=b•u+c•v:=by
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp (hIm w)
    obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hx
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hy
    exact ⟨b,c,by rw [hb,hc,he]⟩
  by_contra hn
  obtain ⟨w,hw⟩:∃ w:(dotLin a).ker,L w∉K∙u:=by
    by_contra! hsome
    exact hn (by rintro _ ⟨x,rfl⟩;exact hsome x)
  obtain ⟨b,c,hbc⟩:=hcoeff w
  have hc:c≠0:=fun he=>hw (by rw [hbc,he,zero_smul,add_zero];exact (K∙u).smul_mem _ (Submodule.mem_span_singleton_self u))
  have hU(i:I)(hi:i∈G)(hnJ:i∉J):T.maskLin eta u i≠0:=by
    intro hz
    have hh:=hL w ⟨i,hi⟩
    rw [hz,zero_mul] at hh
    have hm':T.maskLin eta (L w) i=0:=(mul_eq_zero.mp hh.symm).resolve_left (hm i hi)
    rw [hbc,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hz,smul_eq_mul,smul_eq_mul,mul_zero,zero_add] at hm'
    exact hnJ (Finset.mem_filter.mpr ⟨hi,hz,(mul_eq_zero.mp hm').resolve_left hc⟩)
  obtain ⟨x,y,hx0,hx1,hy0,hy1⟩:=dual_probes_of_nonprop u v hu hv
  let F:=(dotLin y).comp L
  have hDom:Module.finrank K ((dotLin a).ker)=2:=dotLin_kernel_finrank_two a ha
  have hF:Module.finrank K F.range≤1:=by simpa using Submodule.finrank_le F.range
  have hdim:=F.finrank_range_add_finrank_ker
  have hne:F.ker≠⊥:=by intro he;rw [he,finrank_bot,hDom] at hdim;omega
  obtain ⟨t,ht,ht0⟩:=(Submodule.ne_bot_iff _).mp hne
  obtain ⟨d,e,hde⟩:=hcoeff t
  have h0:dotProduct y (L t)=0:=LinearMap.mem_ker.mp ht
  rw [hde,dotProduct_add,dotProduct_smul,dotProduct_smul,hy0,hy1,smul_zero,zero_add,smul_eq_mul,mul_one] at h0
  have hlt:L t=d•u:=by rw [hde,h0,zero_smul,add_zero]
  let A:=Matrix.vecMulVec theta t.val-d•Matrix.vecMulVec eta k
  have hA0:A≠0:=by
    obtain ⟨x',y',hx0',hx1',hy0',hy1'⟩:=dual_probes_of_nonprop eta theta heta hTheta
    intro he
    have hh:=congrArg (Matrix.vecMul y') he
    change Matrix.vecMul y' (Matrix.vecMulVec theta t.val-d•Matrix.vecMulVec eta k)=Matrix.vecMul y' 0 at hh
    rw [Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,hy0',hy1',one_smul,zero_smul,smul_zero,sub_zero,Matrix.vecMul_zero] at hh
    exact ht0 (Subtype.ext hh)
  have hSup(i:I)(hi:i∉J):T.alpha A i=0:=by
    have he:T.alpha A i=T.alpha (Matrix.vecMulVec theta t.val) i-d*T.maskLin eta k i:=by
      change T.alphaLin (_-_) i=_
      rw [map_sub,Pi.sub_apply,map_smul,Pi.smul_apply,MatrixTape.alphaLin_apply,MatrixTape.alphaLin_apply]
      simp only [alpha_outer_eval,T.maskLin_dot,Matrix.dotProduct_mulVec,smul_eq_mul]
    rw [he]
    by_cases hI:i∈G
    · have hh:=hL t ⟨i,hI⟩
      rw [hlt,map_smul,Pi.smul_apply,smul_eq_mul] at hh
      apply sub_eq_zero.mpr
      apply mul_left_cancel₀ (hU i hI hi)
      linear_combination hh
    · rw [hA t i hI,hm0 i hI,mul_zero,sub_zero]
  exact small_opposite_support_conflicts_pure_plane h J hJle a k ha hk hPlane A hA0 hSup

#print axioms small_opposite_support_conflicts_pure_plane
#print axioms old_moment_lift_image_common_line
end M3Atoms
