import CriticalWindowRank
/-! Distinct endpoint planes force a contradiction for the independent
four-column sequence via rank-nullity on the middle windows. -/
namespace M3Foundation
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem window_distinct_two_planes_impossible (R:Submodule K (V×V))
    (hV:Module.finrank K V=3) (hR:Module.finrank K R≤3)
    (a b:Fin 4→V)
    (ha:∀ j:Fin 3,(a j.castSucc,a j.succ)∈R)
    (hb:∀ j:Fin 3,(b j.castSucc,b j.succ)∈R)
    (hI:LinearIndependent K (fun j=>(a j,b j)))
    (hA:Module.finrank K ((LinearMap.fst K V V).comp R.subtype).range=2)
    (hB:Module.finrank K ((LinearMap.snd K V V).comp R.subtype).range=2)
    (hS:Module.finrank K (((LinearMap.fst K V V).comp R.subtype).range⊔
      ((LinearMap.snd K V V).comp R.subtype).range:Submodule K V)=3) : False := by
  let A: R→ₗ[K]V:=(LinearMap.fst K V V).comp R.subtype
  let B: R→ₗ[K]V:=(LinearMap.snd K V V).comp R.subtype
  let H:=A.range⊓B.range
  let M:=H.prod H
  change Module.finrank K A.range=2 at hA
  change Module.finrank K B.range=2 at hB
  change Module.finrank K (A.range⊔B.range:Submodule K V)=3 at hS
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  change Module.finrank K (A.range⊔B.range:Submodule K V)+Module.finrank K H=Module.finrank K A.range+Module.finrank K B.range at hd
  have hH:Module.finrank K H=1:=by omega
  have hM:Module.finrank K M=2:=by
    change Module.finrank K (H.prod H)=2
    rw [(Submodule.prodEquiv H H).finrank_eq,Module.finrank_prod,hH]
  have hHa1:a 1∈H:=⟨⟨⟨_,ha 1⟩,rfl⟩,⟨⟨_,ha 0⟩,rfl⟩⟩
  have hHa2:a 2∈H:=⟨⟨⟨_,ha 2⟩,rfl⟩,⟨⟨_,ha 1⟩,rfl⟩⟩
  have hHb1:b 1∈H:=⟨⟨⟨_,hb 1⟩,rfl⟩,⟨⟨_,hb 0⟩,rfl⟩⟩
  have hHb2:b 2∈H:=⟨⟨⟨_,hb 2⟩,rfl⟩,⟨⟨_,hb 1⟩,rfl⟩⟩
  let theta:Fin 4→V×V:=fun j=>(a j,b j)
  let e:Fin 2→Fin 4:=![1,2]
  have he:Function.Injective e:=by intro i j hh;fin_cases i <;> fin_cases j <;> simp_all [e]
  have hi:LinearIndependent K (theta ∘ e):=hI.comp e he
  let N:=Submodule.span K (Set.range (theta ∘ e))
  have hNM:N=M:=by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro x ⟨j,rfl⟩
      fin_cases j
      · exact ⟨hHa1,hHb1⟩
      · exact ⟨hHa2,hHb2⟩
    · rw [hM,finrank_span_eq_card hi,Fintype.card_fin]
  have hout (j:Fin 4) (hj:j≠1∧j≠2) : theta j∉M:=by
    intro hm
    have hn:j∉Set.range e:=by rintro ⟨i,rfl⟩;fin_cases i <;> simp_all [e]
    have hn' := hI.notMem_span_image hn
    apply hn'
    have heq:(fun j=>(a j,b j)) '' (Set.range e)=Set.range (theta ∘ e):=by
      ext w
      constructor
      · rintro ⟨x,⟨k,rfl⟩,rfl⟩
        exact ⟨k,rfl⟩
      · rintro ⟨k,rfl⟩
        exact ⟨e k,⟨k,rfl⟩,rfl⟩
    rw [heq]
    change theta j∈N
    rw [hNM]
    exact hm
  have h0:a 0∉H∨b 0∉H:=by
    by_contra! h
    exact hout 0 (by decide) ⟨h.1,h.2⟩
  have h3:a 3∉H∨b 3∉H:=by
    by_contra! h
    exact hout 3 (by decide) ⟨h.1,h.2⟩
  let f:R→ₗ[K]((V⧸H)×(V⧸H)):=(H.mkQ.comp A).prod (H.mkQ.comp B)
  have hx:∃ x:R,(f x).1≠0∧(f x).2=0:=by
    rcases h0 with h|h
    · refine ⟨⟨_,ha 0⟩,?_,?_⟩
      · exact fun hz=>h ((Submodule.Quotient.mk_eq_zero H).mp hz)
      · exact (Submodule.Quotient.mk_eq_zero H).mpr hHa1
    · refine ⟨⟨_,hb 0⟩,?_,?_⟩
      · exact fun hz=>h ((Submodule.Quotient.mk_eq_zero H).mp hz)
      · exact (Submodule.Quotient.mk_eq_zero H).mpr hHb1
  have hy:∃ y:R,(f y).1=0∧(f y).2≠0:=by
    rcases h3 with h|h
    · refine ⟨⟨_,ha 2⟩,?_,?_⟩
      · exact (Submodule.Quotient.mk_eq_zero H).mpr hHa2
      · exact fun hz=>h ((Submodule.Quotient.mk_eq_zero H).mp hz)
    · refine ⟨⟨_,hb 2⟩,?_,?_⟩
      · exact (Submodule.Quotient.mk_eq_zero H).mpr hHb2
      · exact fun hz=>h ((Submodule.Quotient.mk_eq_zero H).mp hz)
  obtain ⟨x,hx0,hx1⟩:=hx
  obtain ⟨y,hy0,hy1⟩:=hy
  have hf:2≤Module.finrank K f.range:=by
    let g:Fin 2→((V⧸H)×(V⧸H)):=![f x,f y]
    have hgi:LinearIndependent K g:=by
      apply linearIndependent_fin2.mpr
      refine ⟨fun hz=>hy1 (congrArg Prod.snd hz),fun c hc=>?_⟩
      exact hx0 (by simpa [g,hy0] using (congrArg Prod.fst hc).symm)
    have hle:Submodule.span K (Set.range g)≤f.range:=by
      apply Submodule.span_le.mpr
      rintro z ⟨j,rfl⟩
      fin_cases j
      · exact ⟨x,rfl⟩
      · exact ⟨y,rfl⟩
    have hr:=Submodule.finrank_mono hle
    rw [finrank_span_eq_card hgi,Fintype.card_fin] at hr
    exact hr
  have hker:Module.finrank K f.ker≤1:=by
    have hr:=LinearMap.finrank_range_add_finrank_ker f
    omega
  let x0:R:=⟨_,ha 1⟩
  let y0:R:=⟨_,hb 1⟩
  have hxker:x0∈f.ker:=by
    apply LinearMap.mem_ker.mpr
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero H).mpr hHa1)
      ((Submodule.Quotient.mk_eq_zero H).mpr hHa2)
  have hyker:y0∈f.ker:=by
    apply LinearMap.mem_ker.mpr
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero H).mpr hHb1)
      ((Submodule.Quotient.mk_eq_zero H).mpr hHb2)
  have hHn:H≠⊥:=by intro hz;rw [hz,finrank_bot] at hH;omega
  obtain ⟨v,hv,hv0⟩:=(Submodule.ne_bot_iff _).mp hHn
  have hmid (r s:K) (h:r•x0+s•y0=0):r=0∧s=0:=by
    let g:(V×V)→ₗ[K]V:=r•LinearMap.fst K V V+s•LinearMap.snd K V V
    have h0:g (theta 1)=0:=congrArg (fun z:R=>z.val.1) h
    have h1:g (theta 2)=0:=congrArg (fun z:R=>z.val.2) h
    have hle:M≤g.ker:=by
      rw [←hNM]
      apply Submodule.span_le.mpr
      rintro z ⟨j,rfl⟩
      fin_cases j
      · exact h0
      · exact h1
    have hr:g (v,0)=0:=hle (show (v,0)∈M from ⟨hv,H.zero_mem⟩)
    have hs:g (0,v)=0:=hle (show (0,v)∈M from ⟨H.zero_mem,hv⟩)
    change r•v+s•(0:V)=0 at hr
    change r•(0:V)+s•v=0 at hs
    rw [smul_zero,add_zero] at hr
    rw [smul_zero,zero_add] at hs
    exact ⟨(smul_eq_zero.mp hr).resolve_right hv0,(smul_eq_zero.mp hs).resolve_right hv0⟩
  let m:Fin 2→R:=![x0,y0]
  have hmi:LinearIndependent K m:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    rw [Fin.sum_univ_two] at hc
    have hz:=hmid (c 0) (c 1) hc
    fin_cases j
    · exact hz.1
    · exact hz.2
  have hle:Submodule.span K (Set.range m)≤f.ker:=by
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    fin_cases j
    · exact hxker
    · exact hyker
  have hrank:=Submodule.finrank_mono hle
  rw [finrank_span_eq_card hmi,Fintype.card_fin] at hrank
  omega

theorem critical_window_endpoints_ge_two (R:Submodule K (V×V))
    (a b:Fin 4→V)
    (ha:∀ j:Fin 3,(a j.castSucc,a j.succ)∈R)
    (hb:∀ j:Fin 3,(b j.castSucc,b j.succ)∈R)
    (hI:LinearIndependent K (fun j=>(a j,b j))) :
    2≤Module.finrank K ((LinearMap.fst K V V).comp R.subtype).range ∧
    2≤Module.finrank K ((LinearMap.snd K V V).comp R.subtype).range := by
  let A: R→ₗ[K]V:=(LinearMap.fst K V V).comp R.subtype
  let B: R→ₗ[K]V:=(LinearMap.snd K V V).comp R.subtype
  let theta:Fin 4→V×V:=fun j=>(a j,b j)
  have haA:Submodule.span K (Set.range (theta ∘ Fin.castSucc:Fin 3→V×V))≤A.range.prod A.range:=by
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    exact ⟨⟨⟨_,ha j⟩,rfl⟩,⟨⟨_,hb j⟩,rfl⟩⟩
  have hbB:Submodule.span K (Set.range (theta ∘ Fin.succ:Fin 3→V×V))≤B.range.prod B.range:=by
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    exact ⟨⟨⟨_,ha j⟩,rfl⟩,⟨⟨_,hb j⟩,rfl⟩⟩
  have hda:=Submodule.finrank_mono haA
  have hdb:=Submodule.finrank_mono hbB
  have hiA := hI.comp (Fin.castSucc:Fin 3→Fin 4) (Fin.castSucc_injective 3)
  have hiB := hI.comp (Fin.succ:Fin 3→Fin 4) (Fin.succ_injective 3)
  change LinearIndependent K (theta ∘ Fin.castSucc:Fin 3→V×V) at hiA
  change LinearIndependent K (theta ∘ Fin.succ:Fin 3→V×V) at hiB
  rw [finrank_span_eq_card hiA,Fintype.card_fin,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod] at hda
  rw [finrank_span_eq_card hiB,Fintype.card_fin,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod] at hdb
  change 2≤Module.finrank K A.range ∧ 2≤Module.finrank K B.range
  exact ⟨by omega,by omega⟩

theorem critical_window_aggregate_le_two (R:Submodule K (V×V))
    (hV:Module.finrank K V=3) (hR:Module.finrank K R≤3)
    (a b:Fin 4→V)
    (ha:∀ j:Fin 3,(a j.castSucc,a j.succ)∈R)
    (hb:∀ j:Fin 3,(b j.castSucc,b j.succ)∈R)
    (hI:LinearIndependent K (fun j=>(a j,b j)))
    (hA:2≤Module.finrank K ((LinearMap.fst K V V).comp R.subtype).range)
    (hB:2≤Module.finrank K ((LinearMap.snd K V V).comp R.subtype).range) :
    Module.finrank K (((LinearMap.fst K V V).comp R.subtype).range⊔
      ((LinearMap.snd K V V).comp R.subtype).range:Submodule K V)≤2:=by
  let A: R→ₗ[K]V:=(LinearMap.fst K V V).comp R.subtype
  let B: R→ₗ[K]V:=(LinearMap.snd K V V).comp R.subtype
  change 2≤Module.finrank K A.range at hA
  change 2≤Module.finrank K B.range at hB
  change Module.finrank K (A.range⊔B.range:Submodule K V)≤2
  have ha3:=Submodule.finrank_le A.range
  have hb3:=Submodule.finrank_le B.range
  have hS3:=Submodule.finrank_le (A.range⊔B.range:Submodule K V)
  by_contra! hS
  by_cases h3:Module.finrank K A.range=3
  · exact window_full_endpoint_impossible R hV hR a b ha hb hI h3
  by_cases h3':Module.finrank K B.range=3
  · exact window_full_second_endpoint_impossible R hV hR a b ha hb hI h3'
  exact window_distinct_two_planes_impossible R hV hR a b ha hb hI
    (by change Module.finrank K A.range=2;omega)
    (by change Module.finrank K B.range=2;omega)
    (by change Module.finrank K (A.range⊔B.range:Submodule K V)=3;omega)

#print axioms window_distinct_two_planes_impossible
#print axioms critical_window_endpoints_ge_two
#print axioms critical_window_aggregate_le_two
end M3Foundation
