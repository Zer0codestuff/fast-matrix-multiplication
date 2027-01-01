import RegularJActualRelation
/-! Select the actual opposite A atom inside J plus the single extra.
All three J labels alone are impossible by the pure station two-plane;
the selected atom must use the extra and exactly two J labels. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem row_pointbank_conflict_pure_plane
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) (a k r:Fin 3→K)
    (ha:a≠0) (hk:k≠0) (hr:r≠0)
    (hplane:∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J)
    (hW:∀ i∈J,(T.W i).transpose∈pointBank r):False:=by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hk
  let u:Fin 3→K:=Pi.single p (k p)⁻¹
  have hu:dotProduct u k=1:=by simp [u,single_dotProduct,inv_mul_cancel₀ hp]
  let X:=labelSpan (K:=K) T.W J
  have hmap:X≤(K∙r).comap (rowApply u):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Matrix.vecMul u (T.W i.val)∈K∙r
    have he:Matrix.vecMul u (T.W i.val)=∑ p,u p•(fun q=>T.W i.val p q):=by funext q;simp [Matrix.vecMul,dotProduct,Finset.sum_apply,mul_comm]
    rw [he]
    exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (hW i.val i.property j))
  have hle:(dotLin a).ker≤K∙r:=by
    intro v hv
    have hh:=hmap (hplane ⟨v,hv⟩)
    change Matrix.vecMul u (Matrix.vecMulVec k v)∈K∙r at hh
    rwa [Matrix.vecMul_vecMulVec,hu,one_smul] at hh
  have hd:=Submodule.finrank_mono hle
  rw [dotLin_kernel_finrank_two a ha,finrank_span_singleton hr] at hd
  omega

theorem q5_select_actual_opposite_atom
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G J:Finset I) (hJG:J⊆G) (hJ:J.card=3) (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (e:I) (he0:e∉activeSlice T (Matrix.vecMulVec a s)) (heG:e∉G)
    (hcover:∀ i∉G,i≠e→i∈activeSlice T (Matrix.vecMulVec a s))
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hplane:∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J)
    (A:Matrix (Fin 3) (Fin 3) K) (hA0:A≠0) (hAa:A.mulVec a=0)
    (hA:∀ i∈G,i∉J→T.alpha A i=0) :
    ∃ v r:Fin 3→K,v≠0∧r≠0∧dotProduct r a=0∧A=Matrix.vecMulVec v r∧
      (activeSlice T.rotate A).card=3∧activeSlice T.rotate A⊆insert e J∧e∈activeSlice T.rotate A:=by
  classical
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  let S:=activeSlice T.rotate A
  have hAstat(i:I)(hi:i∈J0):T.alpha A i=0:=by
    have hU:=rankOne_support3_bank h a s ha hs (by simp) h3
    obtain ⟨b,hb⟩:=pointBank_outer_exists a (T.U i) (hU ▸ activeU_mem T J0 i hi)
    change Matrix.trace (A*T.U i)=0
    rw [hb,Matrix.mul_vecMulVec,hAa,Matrix.zero_vecMulVec,Matrix.trace_zero]
  have hS:S⊆insert e J:=by
    intro i hi
    by_cases hI:i∈G
    · by_cases hJi:i∈J
      · exact Finset.mem_insert_of_mem hJi
      · exact False.elim ((Finset.mem_filter.mp hi).2 (hA i hI hJi))
    · by_cases heq:i=e
      · simp [heq]
      · exact False.elim ((Finset.mem_filter.mp hi).2 (hAstat i (hcover i hI heq)))
  have heJ:e∉J:=fun hi=>heG (hJG hi)
  have hS4:S.card≤4:=by have hh:=Finset.card_le_card hS;rw [Finset.card_insert_of_notMem heJ,hJ] at hh;exact hh
  have hd:=native_slice_support_rank h.rotate A
  change 3*Module.finrank K A.mulVecLin.range≤S.card at hd
  obtain ⟨v,r,hv,hr,hEq⟩:=matrix_outer_of_range_le_one A hA0 (by omega)
  have hra:dotProduct r a=0:=by rw [hEq,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hAa;exact (smul_eq_zero.mp hAa).resolve_right hv
  have hS3:S.card=3:=by
    have hmin:=rankOne_support_mass h.rotate v r hv hr
    rw [←hEq,Fintype.card_fin] at hmin
    have hnot: (activeSlice T.rotate (Matrix.vecMulVec v r)).card≠4:=(noSupportFour_all_actual_fin3 h hI).2.1 v r hv hr
    rw [←hEq] at hnot
    change 3≤S.card at hmin
    change S.card≠4 at hnot
    omega
  have hSe:e∈S:=by
    by_contra hn
    have hSJ:S⊆J:=fun i hi=>by
      rcases Finset.mem_insert.mp (hS hi) with rfl|hj
      · exact False.elim (hn hi)
      · exact hj
    have hSJ':S=J:=Finset.eq_of_subset_of_card_le hSJ (by rw [hJ,hS3])
    have hW:=rankOne_support3_transpose_bank h.rotate v r hv hr (by simp) (hEq ▸ hS3)
    exact row_pointbank_conflict_pure_plane T J a k r ha hk hr hplane (fun i hi=>hW i (by rw [←hEq];change i∈S;rwa [hSJ']))
  exact ⟨v,r,hv,hr,hra,hEq,hS3,hS,hSe⟩

#print axioms q5_select_actual_opposite_atom
end M3Atoms
