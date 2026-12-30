import CHigh222Proof03

/-! Canonical source body: HighSplitRank -/

/-! The exact projected-five budget entails two literal U banks of
rank three, complementary with the full old pointbank. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]
variable {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} {a r:Fin 3→K} {I₀:Finset I}

theorem group_U_rank_le_three (hT:T.BrentExact) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hI₀:∀i∈I₀,wRow T r i=0) (C:TwinPlaneSplit T a r I₀) (g h:Fin 2) (hne:g≠h):
    Module.finrank K (activeU T (C.group g))≤3:=by
  classical
  obtain ⟨u,hu,hv⟩:=group_probe C g h hne
  let G:=C.group g
  let b:({i // i∈G}→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K:=
    bankMap (fun i:{i // i∈G}=>T.gamma (Matrix.vecMulVec u r) i • T.U i)
  have hb:b.range=activeU T G:=by
    change (bankMap (fun i:{i // i∈G}=>T.gamma (Matrix.vecMulVec u r) i • T.U i)).range=activeU T G
    rw [bankMap_range,weighted_span (fun i:{i // i∈G}=>T.U i) (fun i:{i // i∈G}=>T.gamma (Matrix.vecMulVec u r) i) (fun i=>gamma_probe_nonzero C g u hu i i.property)] <;>rfl
  have hle:(exteriorBeta T r G).range≤b.ker:=by
    rintro z ⟨B,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (∑ i:{i // i∈G},exteriorBeta T r G B i • (T.gamma (Matrix.vecMulVec u r) i • T.U i))=0
    simp_rw [smul_smul]
    have hb' (i:{i // i∈G}):exteriorBeta T r G B i=T.beta B.val i:=rfl
    simp_rw [hb']
    calc
      _ = ∑ i∈G,(T.beta B.val i*T.gamma (Matrix.vecMulVec u r) i) • T.U i:=
        (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>(T.beta B.val i*T.gamma (Matrix.vecMulVec u r) i) • T.U i)).symm
      _ = ∑ i:I,(T.beta B.val i*T.gamma (Matrix.vecMulVec u r) i) • T.U i:=by
        apply Finset.sum_subset (Finset.subset_univ G)
        intro i _ hi
        by_cases hI:i∈I₀
        · rw [gamma_outer_wRow,hI₀ i hI,zero_dotProduct,mul_zero,zero_smul]
        · by_cases hL:i∈activeSlice T (Matrix.vecMulVec a r)
          · rw [beta_old_zero hT ha hr h3 B i hL,zero_mul,zero_smul]
          · have hh:=group_other_mem C g h hne i hI hL hi
            rw [gamma_probe_zero C h u hv i hh,mul_zero,zero_smul]
      _ = Matrix.vecMulVec u r * B.val:=hT.mul_cycleCB _ _
      _ = 0:=exterior_B_native_zero r u B
  have hβ:Module.finrank K (exteriorBeta T r G).range=2:=by
    have he:=exterior_beta_rank_rowbank T r hr G
    have hh:=C.projectedFive g
    change Module.finrank K (rowOnlyBank (P:=Fin 3) (K∙r)⊔activeV T G:Submodule K (Matrix (Fin 3) (Fin 3) K))=5 at hh
    rw [hh,Fintype.card_fin] at he
    omega
  have hk:=Submodule.finrank_mono hle
  rw [hβ] at hk
  have he:=LinearMap.finrank_range_add_finrank_ker b
  rw [hb,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at he
  have hc:G.card=5:=C.groupCard g
  change Module.finrank K (activeU T G)≤3
  omega

theorem group_U_direct (hT:T.BrentExact) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hI₀:∀i∈I₀,wRow T r i=0) (C:TwinPlaneSplit T a r I₀):
    (∀g,Module.finrank K (activeU T (C.group g))=3)∧
    Disjoint (activeU T (C.group 0)) (activeU T (C.group 1))∧
    (∀g,Disjoint (activeU T (C.group g)) (pointBank a)):=by
  classical
  let X:=activeU T (C.group 0)
  let Y:=activeU T (C.group 1)
  let A:=pointBank (Q:=Fin 3) a
  let J:=Finset.univ\I₀
  have hz:∀i∉J,wRow T r i=0:=fun i hi=>hI₀ i (by simpa [J] using hi)
  have hle:activeU T J≤X⊔Y⊔A:=by
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    by_cases hL:i.val∈activeSlice T (Matrix.vecMulVec a r)
    · apply (le_sup_right : A≤X⊔Y⊔A)
      rw [show A=pointBank a from rfl,←rankOne_support3_bank hT a r ha hr (by simp) h3]
      exact activeU_mem T _ i hL
    · have hJ:i.val∉I₀:=(Finset.mem_sdiff.mp i.property).2
      have hh: i.val∈C.group 0∪C.group 1:=(C.exterior i).mpr ⟨hJ,hL⟩
      rcases Finset.mem_union.mp hh with hi|hi
      · exact (show X≤X⊔Y⊔A from le_sup_left.trans le_sup_left) (show T.U i∈X from activeU_mem T _ i hi)
      · exact (show Y≤X⊔Y⊔A from le_sup_right.trans le_sup_left) (show T.U i∈Y from activeU_mem T _ i hi)
  have htop:X⊔Y⊔A=⊤:=by
    rw [exterior_U_top hT r hr J hz] at hle
    exact top_unique hle
  have hA:Module.finrank K A=3:=by
    change Module.finrank K (pointBank (Q:=Fin 3) a)=3
    rw [pointBank_finrank a ha,Fintype.card_fin]
  have hx:Module.finrank K X≤3:=group_U_rank_le_three hT ha hr h3 hI₀ C 0 1 (by decide)
  have hy:Module.finrank K Y≤3:=group_U_rank_le_three hT ha hr h3 hI₀ C 1 0 (by decide)
  have hrXY:=Submodule.finrank_sup_add_finrank_inf_eq X Y
  have hrA:=Submodule.finrank_sup_add_finrank_inf_eq (X⊔Y) A
  rw [htop,finrank_top,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one,hA] at hrA
  have hx3:Module.finrank K X=3:=by omega
  have hy3:Module.finrank K Y=3:=by omega
  have hxy0:Module.finrank K (X⊓Y:Submodule K (Matrix (Fin 3) (Fin 3) K))=0:=by omega
  have hA0:Module.finrank K ((X⊔Y)⊓A:Submodule K (Matrix (Fin 3) (Fin 3) K))=0:=by omega
  have hxy:Disjoint X Y:=disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hxy0)
  have hAxy:Disjoint (X⊔Y) A:=disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hA0)
  refine ⟨?_,hxy,?_⟩
  · intro g;fin_cases g;exact hx3;exact hy3
  · intro g;fin_cases g
    · exact hAxy.mono_left le_sup_left
    · exact hAxy.mono_left le_sup_right

#print axioms group_U_rank_le_three
#print axioms group_U_direct
end M3High222
