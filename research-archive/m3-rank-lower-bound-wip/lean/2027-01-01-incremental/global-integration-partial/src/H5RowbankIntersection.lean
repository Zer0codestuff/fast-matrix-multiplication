import H5RootNativeProjection

/-! Two distinct native full rowbanks are disjoint. A bank of
dimension s containing one full rowbank therefore meets every
other full rowbank in dimension at most s−3. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem distinct_root_rowbanks_disjoint (r s:Fin 3→F) (hr:r≠0)
    (hs:s∉F∙r): (rootRowBankLin r).range⊓(rootRowBankLin s).range=⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro X hx
  obtain ⟨a,ha⟩:=hx.1
  obtain ⟨b,hb⟩:=hx.2
  by_contra hn
  have hb0:b≠0:=by intro hz;apply hn;rw [←hb,hz,map_zero]
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hb0
  have hEq:rootRowBankLin r a=rootRowBankLin s b:=ha.trans hb.symm
  apply hs
  refine Submodule.mem_span_singleton.mpr ⟨a p/b p,?_⟩
  funext j
  change a p/b p*r j=s j
  have hh:=congrFun (congrFun hEq p) j
  change a p*r j=b p*s j at hh
  field_simp [hp] <;> linear_combination hh

theorem root_rowbank_intersection_le_excess (S:Submodule F (MatThree F))
    (r s:Fin 3→F) (hr:r≠0) (hs:s∉F∙r) (hR:(rootRowBankLin r).range≤S):
    Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))+3≤Module.finrank F S := by
  let A:=S⊓(rootRowBankLin s).range
  let B:=(rootRowBankLin r).range
  have hd:A⊓B=⊥:=by
    apply le_antisymm _ bot_le
    calc
      A⊓B≤(rootRowBankLin s).range⊓(rootRowBankLin r).range:=
        inf_le_inf inf_le_right le_rfl
      _=⊥:=by rw [inf_comm];exact distinct_root_rowbanks_disjoint r s hr hs
  have hB:Module.finrank F B=3:=by
    change Module.finrank F (rootRowBankLin r).range=3
    rw [LinearMap.finrank_range_of_inj (rootRowBankLin_injective r hr),
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hd,finrank_bot,add_zero,hB] at hh
  change Module.finrank F A+3≤Module.finrank F S
  rw [←hh]
  exact Submodule.finrank_mono (sup_le inf_le_left hR)

/-- The extra two dimensions cannot themselves form a second native
rowbank section unless the whole bank has a common right kernel. -/
theorem root_rowbank_intersection_le_one_no_common_kernel
    (S:Submodule F (MatThree F)) (r s:Fin 3→F) (hr:r≠0) (hs:s∉F∙r)
    (hR:(rootRowBankLin r).range≤S) (hDim:Module.finrank F S≤5)
    (hNo:∀k:Fin 3→F,k≠0→∃M∈S,M.mulVec k≠0):
    Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))≤1 := by
  by_contra! hbig
  let A:=S⊓(rootRowBankLin s).range
  let B:=(rootRowBankLin r).range
  have hd:A⊓B=⊥:=by
    apply le_antisymm _ bot_le
    calc
      A⊓B≤(rootRowBankLin s).range⊓(rootRowBankLin r).range:=
        inf_le_inf inf_le_right le_rfl
      _=⊥:=by rw [inf_comm];exact distinct_root_rowbanks_disjoint r s hr hs
  have hB:Module.finrank F B=3:=by
    change Module.finrank F (rootRowBankLin r).range=3
    rw [LinearMap.finrank_range_of_inj (rootRowBankLin_injective r hr),
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hd,finrank_bot,add_zero,hB] at hh
  have hAB:A⊔B=S:=Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left hR) (by
    change 1<Module.finrank F A at hbig
    omega)
  let M:Matrix (Fin 2) (Fin 3) F:=![r,s]
  have hRank:M.rank≤2:=by simpa using Matrix.rank_le_card_height M
  have hker:=M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hker
  have hKer:M.mulVecLin.ker≠⊥:=by intro hz;rw [hz,finrank_bot] at hker;omega
  obtain ⟨k,hk,hk0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hKer
  have hkM:=LinearMap.mem_ker.mp hk
  have hrk:dotProduct r k=0:=congrFun hkM 0
  have hsk:dotProduct s k=0:=congrFun hkM 1
  have hBker:B≤(rightApply k).ker:=by
    rintro X ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (Matrix.vecMulVec v r).mulVec k=0
    rw [Matrix.vecMulVec_mulVec,hrk]
    simp
  have hAker:A≤(rightApply k).ker:=by
    intro X hX
    obtain ⟨v,rfl⟩:=hX.2
    apply LinearMap.mem_ker.mpr
    change (Matrix.vecMulVec v s).mulVec k=0
    rw [Matrix.vecMulVec_mulVec,hsk]
    simp
  have hSker:S≤(rightApply k).ker:=by rw [←hAB];exact sup_le hAker hBker
  obtain ⟨X,hX,hX0⟩:=hNo k hk0
  exact hX0 (LinearMap.mem_ker.mp (hSker hX))

/-- The nonbasepoint passive row has been absorbed into the existing
full pointbank, not merely into its generic projection. -/
theorem root_rowbank_absorbed_of_large_intersection
    (S:Submodule F (MatThree F)) (r s:Fin 3→F) (hr:r≠0)
    (hR:(rootRowBankLin r).range≤S)
    (hDim:Module.finrank F S≤4∨(Module.finrank F S≤5∧
      ∀k:Fin 3→F,k≠0→∃M∈S,M.mulVec k≠0))
    (hLarge:2≤Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))):
    (rootRowBankLin s).range≤S := by
  have hs:s∈F∙r:=by
    by_contra hn
    rcases hDim with h4|⟨h5,hNo⟩
    · have h:=root_rowbank_intersection_le_excess S r s hr hn hR
      omega
    · have h:=root_rowbank_intersection_le_one_no_common_kernel S r s hr hn hR h5 hNo
      omega
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hs
  rintro X ⟨v,rfl⟩
  rw [←hc]
  change Matrix.vecMulVec v (c • r)∈S
  rw [Matrix.vecMulVec_smul]
  exact Submodule.smul_mem _ _ (hR ⟨v,rfl⟩)

set_option pp.fullNames true
#print axioms distinct_root_rowbanks_disjoint
#print axioms root_rowbank_intersection_le_excess
#print axioms root_rowbank_intersection_le_one_no_common_kernel
#print axioms root_rowbank_absorbed_of_large_intersection
end M3Integration
