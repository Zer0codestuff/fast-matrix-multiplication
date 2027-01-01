import RegularI5JNoZero
import RegularJSelectAtom
/-! The common-zero special bank gives an actual opposite atom
containing both omitted extra labels, when their quotient U factors
are proportional. Any five-label alternative is excluded by the
exact literal D7 rank and native two-support minimum. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_literal_A_ann_station_support_subset
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (A:Matrix (Fin 3) (Fin 3) K) (hAa:A.mulVec a=0)
    (hA:∀ i∈G,i∉J→T.alpha A i=0):
    activeSlice T.rotate A⊆J∪(Gᶜ\activeSlice T (Matrix.vecMulVec a s)):=by
  classical
  intro i hi
  by_cases hI:i∈G
  · by_cases hJ:i∈J
    · exact Finset.mem_union_left _ hJ
    · exact False.elim ((Finset.mem_filter.mp hi).2 (hA i hI hJ))
  · apply Finset.mem_union_right
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_compl.mpr hI,?_⟩
    intro hstat
    have hU:=rankOne_support3_bank h a s ha hs (by simp) h3
    obtain ⟨r,hr⟩:=pointBank_outer_exists a (T.U i) (hU ▸ activeU_mem T _ i hstat)
    apply (Finset.mem_filter.mp hi).2
    change Matrix.trace (A*T.U i)=0
    rw [hr,Matrix.mul_vecMulVec,hAa,Matrix.zero_vecMulVec,Matrix.trace_zero]

theorem I5_singleton_ann_selects_both
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (hG:Gᶜ.card=5) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (i:G) (v r:Fin 3→K) (hv:v≠0) (hr:r≠0) (hra:dotProduct r a=0)
    (hA:retainedAlphaLin T G (Matrix.vecMulVec v r)=Pi.single i 1):
    ∀ q∈Gᶜ\activeSlice T (Matrix.vecMulVec a s),(T.W q).transpose∈pointBank r:=by
  classical
  let A:=Matrix.vecMulVec v r
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  let H:=Gᶜ\J0
  have hH:H.card=2:=by rw [Finset.card_sdiff_of_subset hsub,hG,h3]
  have hAa:A.mulVec a=0:=by rw [show A=Matrix.vecMulVec v r from rfl,Matrix.vecMulVec_mulVec,hra,op_smul_eq_smul,zero_smul]
  have hAs:∀ j∈G,j∉({i.val}:Finset I)→T.alpha A j=0:=by
    intro j hj hn
    have hh:=congrFun hA (⟨j,hj⟩:G)
    have hne:(⟨j,hj⟩:G)≠i:=fun he=>hn (Finset.mem_singleton.mpr (congrArg Subtype.val he))
    change T.alpha A j= (Pi.single i (1:K):G→K) ⟨j,hj⟩ at hh
    rwa [Pi.single_eq_of_ne hne] at hh
  have hS:=I5_literal_A_ann_station_support_subset h G {i.val} a s ha hs h3 A hAa hAs
  have hcard:({i.val}∪H).card=3:=by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun j hj hH=>by
      have he:=Finset.mem_singleton.mp hj
      exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hH).1) (he.symm ▸ i.property))),
      Finset.card_singleton,hH]
  have hmin:=rankOne_support_mass h.rotate v r hv hr
  rw [Fintype.card_fin] at hmin
  change 3≤(activeSlice T.rotate A).card at hmin
  have hEq:activeSlice T.rotate A={i.val}∪H:=Finset.eq_of_subset_of_card_le hS (by omega)
  have h3':(activeSlice T.rotate (Matrix.vecMulVec v r)).card=3:=by rw [show Matrix.vecMulVec v r=A from rfl,hEq,hcard]
  have hW:=rankOne_support3_transpose_bank h.rotate v r hv hr (by simp) h3'
  intro q hq
  exact hW q (by change q∈activeSlice T.rotate A;rw [hEq];exact Finset.mem_union_right _ hq)

theorem I5_common_zero_selects_both_extras
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    {eta:Fin 3→K} {z:T.secondZ eta} {X Y:Matrix (Fin 3) (Fin 3) K}
    (c:RegularResponseRows h eta z X Y)
    (G J:Finset I) (hG:Gᶜ.card=5) (hJG:J⊆G) (hJ:J.card≤3) (hJnon:J.Nonempty)
    (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hker:(literalDMap T G axes k).ker=(retainedAlphaLin T G).range)
    (hAlpha:Function.Injective (retainedAlphaLin T G))
    (hDinj:Function.Injective ((literalRightProbeMap c.f c.g).domRestrict (literalDMap T G axes k).range))
    (hplane:∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J)
    (hshare:∀ (v r:Fin 3→K),dotProduct r a=0→
       ∀ (i j:I),i∈Gᶜ\activeSlice T (Matrix.vecMulVec a s)→j∈Gᶜ\activeSlice T (Matrix.vecMulVec a s)→
       (T.alpha (Matrix.vecMulVec v r) i=0↔T.alpha (Matrix.vecMulVec v r) j=0)):
    ∃ r:Fin 3→K,r≠0∧dotProduct r a=0∧∀ q∈Gᶜ\activeSlice T (Matrix.vecMulVec a s),(T.W q).transpose∈pointBank r:=by
  classical
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  let H:=Gᶜ\J0
  have hH:H.card=2:=by rw [Finset.card_sdiff_of_subset hsub,hG,h3]
  by_cases hEx:∃ (i:J) (v r:Fin 3→K),v≠0∧r≠0∧
    retainedAlphaLin T G (Matrix.vecMulVec v r)=Pi.single (⟨i.val,hJG i.property⟩:G) 1∧dotProduct r a=0
  · obtain ⟨i,v,r,hv,hr,hA,hra⟩:=hEx
    exact ⟨r,hr,hra,I5_singleton_ann_selects_both h G hG a s ha hs h3 hsub ⟨i.val,hJG i.property⟩ v r hv hr hra hA⟩
  have hNot(i:J)(v r:Fin 3→K)(hv:v≠0)(hr:r≠0)
      (hA:retainedAlphaLin T G (Matrix.vecMulVec v r)=Pi.single (⟨i.val,hJG i.property⟩:G) 1):
      dotProduct r a≠0:=fun he=>hEx ⟨i,v,r,hv,hr,hA,he⟩
  have hNo:=q5_I5_literal_D_no_zero_if_singleton_no_station_ann h G J hG hJG hJ a s k ha hs hk h3 hsub axes haxes hV hker hplane hNot
  obtain ⟨hJ3,hW,hLine,hPure,hNZero⟩:=q5_literal_J_geometry T G J hJG hJ hJnon a k ha hk axes haxes hplane hNo
  obtain ⟨A,hA0,hAS⟩:=c.J_literal_alpha_relation G J hJG hJ3 axes k hker hDinj hLine
  have hAa:=literal_supported_relation_ann_station h G J hJG a k hk axes haxes hV hPure A hAS
  let S:=activeSlice T.rotate A
  have hS:S⊆J∪H:=I5_literal_A_ann_station_support_subset h G J a s ha hs h3 A hAa hAS
  have h5:S.card≤5:=(Finset.card_le_card hS).trans ((Finset.card_union_le J H).trans (by omega))
  have hd:=native_slice_support_rank h.rotate A
  change 3*Module.finrank K A.mulVecLin.range≤S.card at hd
  obtain ⟨v,r,hv,hr,hEq⟩:=matrix_outer_of_range_le_one A hA0 (by omega)
  have hra:dotProduct r a=0:=by rw [hEq,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hAa;exact (smul_eq_zero.mp hAa).resolve_right hv
  have hmin:=rankOne_support_mass h.rotate v r hv hr
  rw [←hEq,Fintype.card_fin] at hmin
  have h4: S.card≠4:=by
    have hh:=(noSupportFour_all_actual_fin3 h hi).2.1 v r hv hr
    rw [←hEq] at hh
    exact hh
  have hAny:∃ q∈H,q∈S:=by
    by_contra! hNo
    have hSJ:S⊆J:=by intro i hi;rcases Finset.mem_union.mp (hS hi) with hh|hh;exact hh;exact False.elim (hNo i hh hi)
    have he:S=J:=Finset.eq_of_subset_of_card_le hSJ (by change 3≤S.card at hmin;omega)
    have hcard:S.card=3:=by rw [he,hJ3]
    have hW' :=rankOne_support3_transpose_bank h.rotate v r hv hr (by simp) (hEq ▸ hcard)
    exact row_pointbank_conflict_pure_plane T J a k r ha hk hr hplane (fun i hi=>hW' i (by rw [←hEq];change i∈S;rwa [he]))
  obtain ⟨q,hq,hqS⟩:=hAny
  have hAll:H⊆S:=by
    intro i hi
    have hq0:T.alpha (Matrix.vecMulVec v r) q≠0:=by rw [←hEq];exact (Finset.mem_filter.mp hqS).2
    have hi0:T.alpha (Matrix.vecMulVec v r) i≠0:=fun he=>hq0 ((hshare v r hra i q hi hq).mp he)
    rw [←hEq] at hi0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi0⟩
  have hS3:S.card=3:=by
    change 3≤S.card at hmin
    by_contra h3n
    have hS5:S.card=5:=by omega
    have hSJ:S=J∪H:=Finset.eq_of_subset_of_card_le hS (by have hh:=Finset.card_union_le J H;omega)
    have hAct:∀ i∈J,T.alpha (Matrix.vecMulVec v r) i≠0:=by
      intro i hi
      rw [←hEq]
      exact (Finset.mem_filter.mp (show i∈S from hSJ.symm ▸ Finset.mem_union_left _ hi)).2
    have hAS':∀ i∈G,i∉J→T.alpha (Matrix.vecMulVec v r) i=0:=by rw [←hEq];exact hAS
    have hDim:=I5_J_supported_relation_dim_le_one h G J hG hJG hJ a s k ha hs hk h3 hsub axes haxes hV hPure hker hAlpha
    exact I5_J_full_support_impossible h G J hJG hJ3 k v r hk hv hr hV hW axes hLine hAS' hAct hDim
  have hW' :=rankOne_support3_transpose_bank h.rotate v r hv hr (by simp) (hEq ▸ hS3)
  exact ⟨r,hr,hra,fun i hi=>hW' i (hEq ▸ hAll hi)⟩

#print axioms I5_common_zero_selects_both_extras
end M3Atoms
