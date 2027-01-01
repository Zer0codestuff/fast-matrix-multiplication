import NativeCommonRowLine
/-! For a two-dimensional physical input-row plane sent to one row-map
line, extract two scalar coefficient forms. Zero-free forces the
line's conductor evaluation to be invertible; q≥5 forces the two
scalar forms to be independent. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

structure CommonLineData (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (h:T.BrentExact) (eta:Fin 3→K)
    (E:Submodule K (Fin 3→K)) where
  c : Fin 2→Fin 3→K
  c_ind : LinearIndependent K c
  c_span : Submodule.span K (Set.range c)=E
  F : T.secondZ eta→ₗ[K](Fin 3→K)
  F_nonzero : ∀ z:T.secondZ eta,z≠0→F z≠0
  F_ann : ∀ z,dotProduct (F z) eta=0
  g : (Fin 3→K)→ₗ[K](Fin 2→K)
  g_rank : Module.finrank K g.range=2
  row_coeff : ∀ u j,h.secondRowMap eta u (c j)=g u j•F

theorem MatrixTape.BrentExact.common_line_coefficients
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (E:Submodule K (Fin 3→K)) (hE:Module.finrank K E=2)
    (L:Submodule K (T.secondZ eta→ₗ[K](Fin 3→K))) (hL:Module.finrank K L≤1)
    (hEL:∀ u r,r∈E→h.secondRowMap eta u r∈L) :
    Nonempty (CommonLineData T h eta E):=by
  classical
  obtain ⟨z0,z1,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
  have hz0:z0≠0:=by simpa using hZi 1 0 (Or.inl one_ne_zero)
  have he:∃ u r,r∈E∧h.secondRowMap eta u r z0≠0:=by
    by_contra! hn
    exact h.second_fixed_word_not_ann_plane eta heta h1 hnz z0 hz0 E hE hn
  obtain ⟨u0,r0,hr0,hF0⟩:=he
  let F:=h.secondRowMap eta u0 r0
  have hF:F∈L:=hEL u0 r0 hr0
  have hFn:F≠0:=fun he=>hF0 (by rw [show h.secondRowMap eta u0 r0=0 from he,LinearMap.zero_apply])
  have hLspan:K∙F=L:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hF) (by rwa [finrank_span_singleton hFn])
  have hFz (z:T.secondZ eta) (hz:z≠0):F z≠0:=by
    intro he
    apply h.second_fixed_word_not_ann_plane eta heta h1 hnz z hz E hE
    intro u r hr
    have hh:h.secondRowMap eta u r∈K∙F:=by rw [hLspan];exact hEL u r hr
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hh
    rw [←ha,LinearMap.smul_apply,he,smul_zero]
  have hFa (z:T.secondZ eta):dotProduct (F z) eta=0:=by
    change dotProduct (h.secondRowMap eta u0 r0 z) eta=0
    rw [←h.secondRowMap_dot_response eta u0 r0 eta z,h.secondResponse_apply,h.secondRep_zero,dotProduct_zero]
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord (hFz z0 hz0)
  let e:=Module.finBasisOfFinrankEq K E hE
  let c:Fin 2→Fin 3→K:=fun j=>(e j).val
  have hc:LinearIndependent K c:=e.linearIndependent.map' E.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hcs:Submodule.span K (Set.range c)=E:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j,rfl⟩
      exact (e j).property
    · intro r hr
      have hh:=congrArg Subtype.val (e.sum_repr ⟨r,hr⟩)
      simp only [Submodule.coe_sum,Submodule.coe_smul] at hh
      change (∑ j,e.repr ⟨r,hr⟩ j•c j)=r at hh
      rw [←hh]
      exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  let A:=h.secondRowFamily eta
  let g:(Fin 3→K)→ₗ[K](Fin 2→K):={
    toFun u j:=(A u (c j) z0 p)/(F z0 p)
    map_add' u v:=by funext j;change A (u+v) (c j) z0 p / _=_;rw [map_add];simp [add_div]
    map_smul' a u:=by funext j;change A (a•u) (c j) z0 p / _=_;rw [map_smul];simp [mul_div_assoc] }
  have hrow (u:Fin 3→K) (j:Fin 2):h.secondRowMap eta u (c j)=g u j•F:=by
    have hh:h.secondRowMap eta u (c j)∈K∙F:=by rw [hLspan];exact hEL u (c j) (e j).property
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hh
    have he:g u j=a:=by
      change A u (c j) z0 p / (F z0 p)=a
      rw [show A u (c j)=a•F from ha.symm]
      change (a*(F z0 p))/(F z0 p)=a
      exact mul_div_cancel_right₀ _ hp
    rw [he,ha]
  have hg:Module.finrank K g.range=2:=by
    have hmax:=Submodule.finrank_le g.range
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hmax
    by_contra hn
    let N:=laneAnnihilator g.range
    have hN:=laneAnnihilator_finrank g.range
    rw [Fintype.card_fin] at hN
    have hN0:N≠⊥:=by intro he;change Module.finrank K N+Module.finrank K g.range=2 at hN;rw [he,finrank_bot] at hN;omega
    obtain ⟨d,hd,hd0⟩:=(Submodule.ne_bot_iff _).mp hN0
    let w:=∑ j:Fin 2,d j•c j
    have hw:w≠0:=by
      intro he
      exact hd0 (funext ((Fintype.linearIndependent_iff.mp hc) d he))
    have hAnn (u:Fin 3→K):dotProduct d (g u)=0:=by
      change dotLin d∈g.range.dualAnnihilator at hd
      exact (Submodule.mem_dualAnnihilator _).mp hd _ ⟨_,rfl⟩
    have hzero (u:Fin 3→K):h.secondRowMap eta u w=0:=by
      change A u (∑ j,d j•c j)=0
      rw [map_sum]
      simp_rw [map_smul,show ∀ j,A u (c j)=g u j•F from hrow u,smul_smul,←Finset.sum_smul]
      change dotProduct d (g u)•F=0
      rw [hAnn,zero_smul]
    have hq4:=h.second_common_row_ann_bound eta heta ht w hw hzero
    omega
  exact ⟨⟨c,hc,hcs,F,hFz,hFa,g,hg,hrow⟩⟩

#print axioms MatrixTape.BrentExact.common_line_coefficients
end M3Foundation
