import RegularLawRankZeroTerminal
import RegularCommonZeroLinear
/-! Native special-J near-conic algebra. Reducible twenty-label conic
is excluded by the sharp two-plane capacities; the remaining two
fixed row probes have rank at most three or rank one. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem eval_plane_union_twenty_impossible (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (hc:EvalPlaneCapacity T eta) (L:Finset I) (hL:17≤L.card) (u v:Fin 3→K) (hu:u≠0) (hv:v≠0)
    (h:∀ i∈L,dotProduct u ((T.U i).mulVec eta)*dotProduct v ((T.U i).mulVec eta)=0):False:=by
  classical
  let F:=L.filter fun i=>dotProduct u ((T.U i).mulVec eta)=0
  let G:=L.filter fun i=>dotProduct v ((T.U i).mulVec eta)=0
  have hF:F.card≤8:=hc (dotLin u).ker (dotLin_kernel_finrank_two u hu) F (fun i hi=>(Finset.mem_filter.mp hi).2)
  have hG:G.card≤8:=hc (dotLin v).ker (dotLin_kernel_finrank_two v hv) G (fun i hi=>(Finset.mem_filter.mp hi).2)
  have hh:L⊆F∪G:=by
    intro i hi
    rcases mul_eq_zero.mp (h i hi) with he|he
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,he⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,he⟩))
  have hcard:=Finset.card_le_card hh
  have hU:=Finset.card_union_le F G
  omega

theorem special_J_row_mn_algebra
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (eta a aK k r v u m n:Fin 3→K) (ha:a≠0) (haK:aK≠0) (hk:k≠0) (hr:r∉K∙k) (hv:v≠0) (hu:u≠0)
    (hka:dotProduct k a=0) (hra:dotProduct r a=0) (hkK:dotProduct k aK≠0)
    (huK:dotProduct u aK=0) (hmK:dotProduct m aK=0) (hnK:dotProduct n aK=0)
    (G J0 J:Finset I) (hG:G.card=17) (hJ0:J0.card=3) (hJ:J.card=3) (hJG:J⊆G) (hdis:Disjoint G J0)
    (e:I) (hcover:∀ i:I,i≠e→i∈G\J∨i∈J0∨i∈J)
    (hOld:∀ i∈J0,T.U i∈pointBank a) (hJlit:∀ i∈J,T.U i∈pointBank aK)
    (hFull:∀ i∈G,(T.U i).mulVec eta∈K∙aK→i∈J)
    (hcap:EvalPlaneCapacity T eta) (hMask:∀ i∈G,dotProduct k ((T.U i).mulVec eta)≠0)
    (hQv:retainedRowProbe T (G\J) r v=0)
    (hgen:PairQuotientGeneric eta (retainedRowProbe T (G\J) k) (retainedRowProbe T (G\J) r) (retainedRowProbe T (G\J) k v))
    (h1:∀ i∈G,dotProduct u ((T.U i).mulVec eta)*dotProduct r ((T.U i).mulVec eta)=dotProduct k ((T.U i).mulVec eta)*dotProduct m ((T.U i).mulVec eta))
    (h2:∀ i∈G\J,dotProduct u ((T.U i).mulVec eta)*dotProduct k ((T.U i).mulVec v)=dotProduct k ((T.U i).mulVec eta)*dotProduct n ((T.U i).mulVec eta)):False:=by
  classical
  let H:=G\J
  have hH:H.card=14:=by rw [show H=G\J from rfl,Finset.card_sdiff_of_subset hJG,hG,hJ]
  have hOldRow:∀ i∈J0,Matrix.vecMul r (T.U i)=0:=by
    intro i hi
    funext j
    change dotProduct r (fun p=>T.U i p j)=0
    exact vector_in_ray_annihilated r a _ hra (hOld i hi j)
  have hm:m∉K∙u:=by
    intro hp
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hp
    let b:=r-c•k
    have hb:b≠0:=fun he=>hr (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp he).symm⟩)
    have hbad:∀ i∈G,dotProduct u ((T.U i).mulVec eta)*dotProduct b ((T.U i).mulVec eta)=0:=by
      intro i hi
      have hh:=h1 i hi
      rw [←hc,smul_dotProduct,smul_eq_mul] at hh
      rw [show b=r-c•k from rfl,sub_dotProduct,smul_dotProduct,smul_eq_mul]
      linear_combination hh
    exact eval_plane_union_twenty_impossible T eta hcap G hG.ge u b hu hb hbad
  have hm0:m≠0:=fun he=>hm (by rw [he];exact Submodule.zero_mem _)
  have hU (i:I)(hi:i∈H):dotProduct u ((T.U i).mulVec eta)≠0:=by
    intro hz
    have hiG: i∈G:=(Finset.mem_sdiff.mp hi).1
    have hh:=h1 i hiG
    rw [hz,zero_mul] at hh
    have hmz:dotProduct m ((T.U i).mulVec eta)=0:=(mul_eq_zero.mp hh.symm).resolve_left (hMask i hiG)
    exact (Finset.mem_sdiff.mp hi).2 (hFull i hiG (two_annihilator_ray_given u m aK hu hm haK huK hmK _ hz hmz))
  by_cases hn:n∈K∙m
  · obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hn
    have he:retainedRowProbe T H k v=c•retainedRowProbe T H r eta:=by
      funext i
      by_cases hi:i∈H
      · have hh:=h2 i hi
        have hh' := h1 i (Finset.mem_sdiff.mp hi).1
        rw [←hc,smul_dotProduct,smul_eq_mul] at hh
        simp [retainedRowProbe,hi,Pi.smul_apply,smul_eq_mul]
        apply (mul_left_cancel₀ (hU i hi))
        linear_combination hh-c*hh'
      · simp [retainedRowProbe,hi]
    by_cases ht:retainedRowProbe T H k v=0
    · have hnot:aK∉K∙a:=fun hm=>hkK (vector_in_ray_annihilated k a _ hka hm)
      exact zero_t_literal_impossible h H J0 J e hcover k r a aK v hk hr ha hv hka hra hnot ht hQv hOld hJlit
    · have hcard:(H∪J0)ᶜ.card≤4:=by
        have hD:Disjoint H J0:=Disjoint.mono_left Finset.sdiff_subset hdis
        rw [Finset.card_compl,Finset.card_union_of_disjoint hD,hH,hJ0]
        omega
      exact proportional_mn_nonzero_t_impossible h H J0 hcard eta k r v (fun he=>hr (by rw [he];exact Submodule.zero_mem _)) hOldRow hgen ht ⟨c,he⟩
  · have hEq:K∙m⊔K∙n=(dotLin aK).ker:=pair_span_eq_ann m n aK hm0 hn haK hmK hnK
    have hU':u∈K∙m⊔K∙n:=by rw [hEq];change dotProduct aK u=0;rwa [dotProduct_comm]
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp hU'
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hx
    obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hy
    have hu':u=c•m+d•n:=by rw [hc,hd,he]
    have hP:retainedRowProbe T H k eta=c•retainedRowProbe T H r eta+d•retainedRowProbe T H k v:=by
      funext i
      by_cases hi:i∈H
      · have h1i:=h1 i (Finset.mem_sdiff.mp hi).1
        have h2i:=h2 i hi
        have hEq':dotProduct u ((T.U i).mulVec eta)=c*dotProduct m ((T.U i).mulVec eta)+d*dotProduct n ((T.U i).mulVec eta):=by rw [hu',add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
        simp [retainedRowProbe,hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        apply mul_left_cancel₀ (hU i hi)
        linear_combination dotProduct k ((T.U i).mulVec eta)*hEq'-c*h1i-d*h2i
      · simp [retainedRowProbe,hi]
    exact independent_mn_literal_impossible h hi H (by omega) eta k r v hk hr hv hgen hQv ⟨c,d,hP⟩

#print axioms special_J_row_mn_algebra
end M3Atoms
