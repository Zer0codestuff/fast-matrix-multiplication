import RegularLawRankOneTerminal
import RegularI4AlphaInjective
/-! Zero fixed projected probe: all but the one extra label send the
literal selected inner vector into two physical column rays. A single
native rank-one test annihilates both, violating support mass three. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem two_annihilator_ray_given (k r a:Fin 3→K) (hk:k≠0) (hr:r∉K∙k) (ha:a≠0)
    (hka:dotProduct k a=0) (hra:dotProduct r a=0):
    ∀ x:Fin 3→K,dotProduct k x=0→dotProduct r x=0→x∈K∙a:=by
  obtain ⟨b,hb,hB⟩:=two_annihilator_ray k r hk hr
  have haB:a∈K∙b:=hB a hka hra
  have he:K∙a=K∙b:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr haB) (by rw [finrank_span_singleton ha,finrank_span_singleton hb])
  intro x hx hy
  rw [he]
  exact hB x hx hy

theorem vector_in_ray_annihilated (u a x:Fin 3→K) (hua:dotProduct u a=0) (h:x∈K∙a):dotProduct u x=0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  rw [←hc,dotProduct_smul,hua,smul_zero]

theorem zero_t_literal_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (H J0 J:Finset I) (e:I) (hcover:∀ i:I,i≠e→i∈H∨i∈J0∨i∈J)
    (k r a aK v:Fin 3→K) (hk:k≠0) (hr:r∉K∙k) (ha:a≠0) (hv:v≠0)
    (hka:dotProduct k a=0) (hra:dotProduct r a=0) (hkaK:aK∉K∙a)
    (hP:retainedRowProbe T H k v=0) (hQ:retainedRowProbe T H r v=0)
    (hOld:∀ i∈J0,T.U i∈pointBank a) (hJ:∀ i∈J,T.U i∈pointBank aK):False:=by
  classical
  let P:=retainedRowProbe T H k
  let Q:=retainedRowProbe T H r
  -- A nonzero vector in the annihilator of both rows exists by rank-nullity.
  -- Retrieve it directly from the two-dimensional span's dual annihilator.
  let L:=(K∙a)⊔(K∙aK)
  have hL:Module.finrank K L=2:=by
    have hLI:LinearIndependent K ![a,aK]:=by rw [LinearIndependent.pair_iff' ha];intro c hc;exact hkaK (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)
    have he:Submodule.span K (Set.range ![a,aK])=L:=by
      change Submodule.span K (Set.range ![a,aK])=(K∙a)⊔(K∙aK)
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        fin_cases i
        · exact (show K∙a≤L from le_sup_left) (Submodule.mem_span_singleton_self a)
        · exact (show K∙aK≤L from le_sup_right) (Submodule.mem_span_singleton_self aK)
      · apply sup_le
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨0,rfl⟩)
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨1,rfl⟩)
    rw [←he,finrank_span_eq_card hLI,Fintype.card_fin]
  have hd:=laneAnnihilator_finrank L
  rw [hL,Fintype.card_fin] at hd
  have hk0:laneAnnihilator L≠⊥:=by intro hz;rw [hz,finrank_bot] at hd;omega
  obtain ⟨p,hp,hp0⟩:=(Submodule.ne_bot_iff _).mp hk0
  have hpa:dotProduct p a=0:=(Submodule.mem_dualAnnihilator _).mp hp a ((show K∙a≤L from le_sup_left) (Submodule.mem_span_singleton_self a))
  have hpK:dotProduct p aK=0:=(Submodule.mem_dualAnnihilator _).mp hp aK ((show K∙aK≤L from le_sup_right) (Submodule.mem_span_singleton_self aK))
  have hAll:∀ i:I,i≠e→T.alpha (Matrix.vecMulVec v p) i=0:=by
    intro i hi
    have hcol: (T.U i).mulVec v∈K∙a∨(T.U i).mulVec v∈K∙aK:=by
      rcases hcover i hi with hi|hi|hi
      · left
        apply two_annihilator_ray_given k r a hk hr ha hka hra
        · have hh:=congrFun hP i;change (if i∈H then dotProduct k ((T.U i).mulVec v) else 0)=0 at hh;rwa [if_pos hi] at hh
        · have hh:=congrFun hQ i;change (if i∈H then dotProduct r ((T.U i).mulVec v) else 0)=0 at hh;rwa [if_pos hi] at hh
      · exact Or.inl (mulVec_mem_pointBank _ a (hOld i hi) v)
      · exact Or.inr (mulVec_mem_pointBank _ aK (hJ i hi) v)
    rw [alpha_outer_eval,←Matrix.dotProduct_mulVec]
    rcases hcol with hcol|hcol
    · exact vector_in_ray_annihilated p a _ hpa hcol
    · exact vector_in_ray_annihilated p aK _ hpK hcol
  have hsub:activeSlice T.rotate (Matrix.vecMulVec v p)⊆{e}:=by
    intro i hi
    apply Finset.mem_singleton.mpr
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hAll i hn)
  have hmass:=rankOne_support_mass h.rotate v p hv hp0
  rw [Fintype.card_fin] at hmass
  have hcard:=Finset.card_le_card hsub
  simp at hcard
  omega

#print axioms zero_t_literal_impossible
end M3Atoms
