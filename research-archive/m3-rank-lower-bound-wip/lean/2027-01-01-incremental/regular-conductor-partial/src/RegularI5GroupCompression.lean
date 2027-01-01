import RegularI5GroupInactiveRanks
/-! An arbitrary isolated physical test whose retained held subtotal
has rank at most one forces a second atom by the existing rebase
lemma. The bank inequality allows any certified exterior rank,
including the augmented group consisting of an inactive label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_group_simple_compression_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (G J:Finset I) (hG:Gᶜ.card=5) (hJG:J⊆G)
    (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:Matrix.vecMul k C=0)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hOff:∀ i∈G,i∉J→T.gamma C i=0)
    (i:I) (hI:i∈G) (hNZ:T.gamma C i≠0)
    (hRank:Module.finrank K (labelSpan (K:=K) T.U J)≤
      Module.finrank K ((labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k))+1):False:=by
  classical
  let Cs:=Matrix.vecMulVec a s
  have hCs:T.gamma Cs i=0:=by
    by_contra hn
    exact (Finset.mem_compl.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))) hI
  have hN:C∉K∙Cs:=by
    intro he
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp he
    apply hNZ
    rw [←ht,←MatrixTape.gammaLin_apply,map_smul,Pi.smul_apply,MatrixTape.gammaLin_apply,hCs,smul_zero]
  let U:=labelSpan (K:=K) T.U J
  let P:=leftApply (Q:=Fin 3) k
  let F:=nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma C i)
  have he:F.range≤U⊓P.ker:=right_group_subtotal_range_le hm.1 G J hJG k C hC hU hOff
  have hE:=Submodule.finrank_mono he
  have hDim:=finrank_map_inf_ker U P
  change Module.finrank K U≤Module.finrank K (U.map P)+1 at hRank
  have hF:Module.finrank K F.range≤1:=by omega
  apply station_simple_group_compression_impossible hm hi hAtoms a s ha hs h3 Gᶜ hG.le hsub C hN i (by simpa using hI) hNZ
  have he:(fun j=>if j∈Gᶜ then 0 else T.gamma C j)=(fun j=>if j∉G then 0 else T.gamma C j):=by
    funext j;by_cases hj:j∈G <;>simp [hj]
  rw [he]
  exact hF

theorem literal_group_map_positive_of_label
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) (k:Fin 3→K)
    (i:I) (hi:i∈J) (hn:Matrix.vecMul k (T.U i)≠0):
    1≤Module.finrank K ((labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k)):=by
  let U:=labelSpan (K:=K) T.U J
  let P:=leftApply (Q:=Fin 3) k
  have hP:U.map P≠⊥:=by
    intro he
    have hh:P (T.U i)∈U.map P:=⟨T.U i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,rfl⟩
    rw [he,Submodule.mem_bot] at hh
    exact hn (by simpa [P,leftApply_eq_vecMul] using hh)
  exact Nat.pos_of_ne_zero (fun he=>hP (Submodule.finrank_eq_zero.mp he))

theorem literal_group_insert_rank_le
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) (i:I):
    Module.finrank K (labelSpan (K:=K) T.U (insert i J))≤Module.finrank K (labelSpan (K:=K) T.U J)+1:=by
  classical
  have he:labelSpan (K:=K) T.U (insert i J)=labelSpan (K:=K) T.U J⊔K∙T.U i:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rcases Finset.mem_insert.mp j.property with he|hj
      · apply (show K∙T.U i≤labelSpan (K:=K) T.U J⊔K∙T.U i from le_sup_right)
        change T.U j.val∈K∙T.U i
        rw [he]
        exact Submodule.mem_span_singleton_self (T.U i)
      · apply (show labelSpan (K:=K) T.U J≤labelSpan (K:=K) T.U J⊔K∙T.U i from le_sup_left)
        exact Submodule.subset_span ⟨⟨j.val,hj⟩,rfl⟩
    · apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact Submodule.subset_span ⟨⟨j.val,Finset.mem_insert_of_mem j.property⟩,rfl⟩
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        exact Submodule.subset_span ⟨⟨i,Finset.mem_insert_self _ _⟩,rfl⟩
  rw [he]
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (labelSpan (K:=K) T.U J) (K∙T.U i)
  have h1:Module.finrank K (K∙T.U i)≤1:=(finrank_span_le_card _).trans (by simp)
  omega

#print axioms I5_group_simple_compression_impossible
#print axioms literal_group_map_positive_of_label
#print axioms literal_group_insert_rank_le
end M3Atoms
