import FiniteConductorGroups

/-! Finite-dyad selector groups with a high proportional first factor.
A selector supported on at most two proportional groups cannot be
native; a mixed low/high pair can be separated by a physical projection. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem nativeCB_range_le {T:MatrixTape K P Q S I}
    (C:Matrix P S K) (c:I→K) (hc:nativeCB T C c)
    (L:Submodule K (Matrix P Q K)) (hL:∀ i,c i≠0→T.U i∈L) :
    (mulLeftLin (Q:=Q) C).range≤L := by
  rintro M ⟨B,rfl⟩
  change C*B∈L
  rw [←hc B]
  apply Submodule.sum_mem
  intro i hi
  by_cases hci:c i=0
  · rw [hci,mul_zero,zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hL i hci)

theorem nativeCB_nonzero_mass (C:Matrix P S K) (hC:C≠0) (hq:Fintype.card Q=3) :
    3≤Module.finrank K (mulLeftLin (Q:=Q) C).range := by
  have hn:C.mulVecLin.range≠⊥ := by
    intro he
    apply hC
    apply Matrix.mulVecLin_injective
    rw [LinearMap.range_eq_bot.mp he]
    apply LinearMap.ext
    intro x
    simp [Matrix.mulVecLin_apply]
  have hp:0<Module.finrank K C.mulVecLin.range := by
    by_contra hn'
    exact hn (Submodule.finrank_eq_zero.mp (by omega))
  rw [mulLeftLin_finrank,hq]
  omega

theorem nativeCB_no_two_proportional_groups
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (C:Matrix P S K) (c:I→K) (hc:nativeCB T C c) (hq:Fintype.card Q=3)
    (X Y:Matrix P Q K)
    (hU:∀ i,c i≠0→T.U i∈K∙X ∨ T.U i∈K∙Y)
    (hact:∃ i,c i≠0) : False := by
  have hC:C≠0 := by
    intro he
    rw [he] at hc
    obtain ⟨i,hi⟩:=hact
    have hh:=congrFun (nativeCB_unique hm 0 c hc) i
    apply hi
    simpa [MatrixTape.gamma] using hh
  have hle := nativeCB_range_le C c hc (K∙X ⊔ K∙Y) (fun i hi=>by
    rcases hU i hi with h|h
    · exact (show K∙X≤K∙X ⊔ K∙Y from le_sup_left) h
    · exact (show K∙Y≤K∙X ⊔ K∙Y from le_sup_right) h)
  have hmass:=nativeCB_nonzero_mass C hC hq
  have hdim:=Submodule.finrank_mono hle
  have hsup:=Submodule.finrank_sup_add_finrank_inf_eq (K∙X) (K∙Y)
  have hx:Module.finrank K (K∙X)≤1 := by
    by_cases h:X=0
    · rw [h,Submodule.span_zero_singleton,finrank_bot]; omega
    · rw [finrank_span_singleton h]
  have hy:Module.finrank K (K∙Y)≤1 := by
    by_cases h:Y=0
    · rw [h,Submodule.span_zero_singleton,finrank_bot]; omega
    · rw [finrank_span_singleton h]
  omega

theorem exists_killing_point_projection (X:Matrix P Q K) (b:P→K) (hb:b≠0)
    (hX:X∉pointBank b) :
    ∃ L:(P→K)→ₗ[K] (P→K), L b=0 ∧ mapCols L X≠0 := by
  classical
  have hq : ∃ q:Q,(fun p=>X p q)∉K∙b := by
    by_contra! hn
    exact hX hn
  obtain ⟨q,hq⟩:=hq
  obtain ⟨g,hg,hker⟩:=Submodule.exists_le_ker_of_notMem hq
  let L: (P→K)→ₗ[K] (P→K):=(LinearMap.toSpanSingleton K _ b).comp g
  have hgb:g b=0:=LinearMap.mem_ker.mp (hker (Submodule.mem_span_singleton_self b))
  refine ⟨L,?_,?_⟩
  · change g b • b=0
    rw [hgb,zero_smul]
  · intro he
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hb
    have hh:=congrFun (congrFun he p) q
    change g (fun p=>X p q)*b p=0 at hh
    exact (mul_ne_zero hg hp) hh

theorem mixed_point_proportional_impossible
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (C:Matrix P S K) (c:I→K) (hc:nativeCB T C c) (hq:Fintype.card Q=3)
    (X:Matrix P Q K) (b:P→K) (hb:b≠0) (hX:X∉pointBank b)
    (A:Finset I)
    (d:I→K) (hA:∀ i∈A,T.U i=d i • X)
    (hB:∀ i∉A,c i≠0→T.U i∈pointBank b)
    (hact:∃ i∈A,c i≠0) : False := by
  classical
  obtain ⟨L,hLb,hLX⟩:=exists_killing_point_projection X b hb hX
  let C':=mapCols L C
  let X':=mapCols L X
  let μ:Matrix S Q K→K:=fun B=>∑ i∈A,T.beta B i*c i*d i
  have hμ (B:Matrix S Q K) : μ B • X'=C'*B := by
    have hh:=nativeCB_mapCols C c hc L B
    have hsum : (∑ i∈A,(T.beta B i*c i) • mapCols L (T.U i))=
        ∑ i,(T.beta B i*c i) • mapCols L (T.U i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hiA
      by_cases hci:c i=0
      · simp [hci]
      · rw [mapCols_of_point_kill b L hLb _ (hB i hiA hci),smul_zero]
    rw [←hsum] at hh
    rw [show μ B=∑ i∈A,T.beta B i*c i*d i from rfl,Finset.sum_smul]
    rw [←hh]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hA i hi,map_smul,smul_smul]
  have hC':C'≠0 := by
    intro he
    have hzero (B:Matrix S Q K):μ B=0 := by
      have he' := hμ B
      rw [he,Matrix.zero_mul] at he'
      exact (smul_eq_zero.mp he').resolve_right hLX
    let cA:I→K:=fun i=>if i∈A then c i else 0
    have hrepr:nativeCB T 0 cA := by
      intro B
      rw [Matrix.zero_mul,←zero_smul K X,←hzero B]
      rw [show μ B=∑ i∈A,T.beta B i*c i*d i from rfl,Finset.sum_smul]
      symm
      calc
        _ = ∑ i∈A,(T.beta B i*cA i) • T.U i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hA i hi,smul_smul]
          simp [cA,hi]
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i hi hnot
          simp [cA,hnot]
    obtain ⟨i,hi,hci⟩:=hact
    have hh:=congrFun (nativeCB_unique hm 0 cA hrepr) i
    exact hci (by simpa [cA,hi,MatrixTape.gamma] using hh)
  have hle : (mulLeftLin (Q:=Q) C').range≤K∙X' := by
    rintro B ⟨M,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨μ M,hμ M⟩
  have hmass:=nativeCB_nonzero_mass C' hC' hq
  have hdim:=Submodule.finrank_mono hle
  rw [finrank_span_singleton hLX] at hdim
  omega

#print axioms nativeCB_range_le
#print axioms nativeCB_nonzero_mass
#print axioms nativeCB_no_two_proportional_groups
#print axioms exists_killing_point_projection
#print axioms mixed_point_proportional_impossible
end M3Integration
