import E630Proof07B


/- Exact body of SliceAugmentLower630.lean; imports hoisted. -/
/-! The same augmented spaces contain the named old literal factors,
via explicit physical column/row recovery. SOURCE DRAFT. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def nativeAugU630 {T:Tape730 (K:=K)} (C:ExactTable630 T):Submodule K (M3Low223.Mat3 (K:=K)):=
  pointBank vec0⊔sliceUspace630 C

def nativeAugV630 {T:Tape730 (K:=K)} (C:ExactTable630 T):Submodule K (M3Low223.Mat3 (K:=K)):=
  rowOnlyBank (K∙(vec1:Vec3 K))⊔sliceVspace630 C

theorem mem_cancel_left630 {S:Submodule K (M3Low223.Mat3 (K:=K))} {a b:M3Low223.Mat3 (K:=K)}
    (hab:a+b∈S) (ha:a∈S):b∈S:=by
  convert Submodule.sub_mem S hab ha using 1
  abel

theorem mem_cancel_right630 {S:Submodule K (M3Low223.Mat3 (K:=K))} {a b:M3Low223.Mat3 (K:=K)}
    (hab:a+b∈S) (hb:b∈S):a∈S:=by
  convert Submodule.sub_mem S hab hb using 1
  abel

theorem nativeAugU_old630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (j:Fin 7):
    Matrix.vecMulVec vec0 (Uold630 C.p (sx630 T) j)∈nativeAugU630 C:=
  in_sup_left630 (pointBank_outer730 _ _)

theorem nativeAugV_old630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (j:Fin 7):
    Matrix.vecMulVec (Vold630 C.p (sy630 T) j) vec1∈nativeAugV630 C:=by
  apply in_sup_left630
  intro i
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem nativeAugU_col630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (j:Fin 7):
    liftU630 ((actualSlice630 C).col j)∈nativeAugU630 C:=
  in_sup_right630 (lift_column_mem630 (actualSlice630 C) liftU630 j)

theorem nativeAugV_row630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (j:Fin 7):
    liftV630 ((actualSlice630 C).row j)∈nativeAugV630 C:=
  in_sup_right630 (lift_column_mem630 (actualSlice630 C).transpose liftV630 j)

theorem nativeAugU_11_630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (hy:sy630 T≠0):
    T.U 11∈nativeAugU630 C:=by
  have hm:=nativeAugU_col630 C 5
  rw [lift_col_repr630 C 5] at hm
  simp [U4c630,U11c630,U12c630] at hm
  apply (Submodule.smul_mem_iff _ hy).mp
  simpa only [sx630,sy630,sz630,neg_smul] using (mem_cancel_left630 hm (nativeAugU_old630 C 5))

theorem nativeAugU_12_630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (hz:sz630 T≠0):
    T.U 12∈nativeAugU630 C:=by
  have hm:=nativeAugU_col630 C 4
  rw [lift_col_repr630 C 4] at hm
  simp [U4c630,U11c630,U12c630] at hm
  apply (Submodule.smul_mem_iff _ hz).mp
  simpa only [sx630,sy630,sz630,neg_smul] using (mem_cancel_left630 hm (nativeAugU_old630 C 4))

theorem nativeAugU_4_630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    T.U 4∈nativeAugU630 C:=by
  have hm:=nativeAugU_col630 C 2
  rw [lift_col_repr630 C 2] at hm
  simp [U4c630,U11c630,U12c630] at hm
  have hcor:(C.p.z6*sy630 T)•T.U 11∈nativeAugU630 C:=by
    by_cases hy:sy630 T=0
    · simp [hy]
    · exact Submodule.smul_mem _ _ (nativeAugU_11_630 C hy)
  have he:=mem_cancel_right630 hm (by simpa only [sx630,sy630,mul_neg,neg_smul] using hcor)
  -- Subtraction of the old pointbank leaves -U4.
  have hh:-(T.U 4)∈nativeAugU630 C:=by
    apply mem_cancel_left630 (a:=Matrix.vecMulVec vec0 (Uold630 C.p (sx630 T) 2))
    · simpa [sub_eq_add_neg] using he
    · exact nativeAugU_old630 C 2
  simpa using Submodule.neg_mem _ hh

theorem nativeAugV_10_630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (hx:sx630 T≠0):
    T.V 10∈nativeAugV630 C:=by
  have hm:=nativeAugV_row630 C 1
  rw [lift_row_repr630 C 1] at hm
  simp [V3c630,V10c630,V12c630] at hm
  apply (Submodule.smul_mem_iff _ hx).mp
  simpa only [sx630,sy630,sz630,neg_smul] using (mem_cancel_left630 hm (nativeAugV_old630 C 1))

theorem nativeAugV_12_630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (hz:sz630 T≠0):
    T.V 12∈nativeAugV630 C:=by
  have hm:=nativeAugV_row630 C 6
  rw [lift_row_repr630 C 6] at hm
  simp [V3c630,V10c630,V12c630] at hm
  apply (Submodule.smul_mem_iff _ hz).mp
  simpa only [sx630,sy630,sz630,neg_smul] using (mem_cancel_left630 hm (nativeAugV_old630 C 6))

theorem nativeAugV_3_630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    T.V 3∈nativeAugV630 C:=by
  have hm:=nativeAugV_row630 C 0
  rw [lift_row_repr630 C 0] at hm
  simp [V3c630,V10c630,V12c630] at hm
  have hcor:(C.p.z5*sx630 T)•T.V 10∈nativeAugV630 C:=by
    by_cases hx:sx630 T=0
    · simp [hx]
    · exact Submodule.smul_mem _ _ (nativeAugV_10_630 C hx)
  have he:=mem_cancel_right630 hm (by simpa only [sx630,sy630,mul_neg,neg_smul] using hcor)
  have hh:-(T.V 3)∈nativeAugV630 C:=by
    apply mem_cancel_left630 (a:=Matrix.vecMulVec (Vold630 C.p (sy630 T) 0) vec1)
    · simpa [sub_eq_add_neg] using he
    · exact nativeAugV_old630 C 0
  simpa using Submodule.neg_mem _ hh

theorem optLine_le630 (S:Submodule K (M3Low223.Mat3 (K:=K))) (t:K) (v:M3Low223.Mat3 (K:=K))
    (h:t≠0→v∈S):optLine630 t v≤S:=by
  by_cases ht:t=0
  · simp [optLine630,ht]
  · simpa [optLine630,ht] using (Submodule.span_singleton_le_iff_mem _ _).mpr (h ht)

theorem augU_eq630 {T:Tape730 (K:=K)} (C:ExactTable630 T):augU630 T=nativeAugU630 C:=by
  apply le_antisymm
  · exact sup_le (sup_le (sup_le le_sup_left
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (nativeAugU_4_630 C)))
      (optLine_le630 _ _ _ (nativeAugU_11_630 C)))
      (optLine_le630 _ _ _ (nativeAugU_12_630 C))
  · exact sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) (sliceU_aug_upper630 C)

theorem augV_eq630 {T:Tape730 (K:=K)} (C:ExactTable630 T):augV630 T=nativeAugV630 C:=by
  apply le_antisymm
  · exact sup_le (sup_le (sup_le le_sup_left
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (nativeAugV_3_630 C)))
      (optLine_le630 _ _ _ (nativeAugV_10_630 C)))
      (optLine_le630 _ _ _ (nativeAugV_12_630 C))
  · exact sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) (sliceV_aug_upper630 C)

#print axioms augU_eq630
#print axioms augV_eq630
end M3Low630
