import E630Proof07A


/- Exact body of SliceAugment630.lean; imports hoisted. -/
/-! Exact augmented physical point/rowbanks in the L slice. SOURCE DRAFT. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem in_sup_left630 {X:Type*} [AddCommGroup X] [Module K X]
    {S R:Submodule K X} {v:X} (hv:v∈S):v∈S⊔R:=
  (show S≤S⊔R from le_sup_left) hv

theorem in_sup_right630 {X:Type*} [AddCommGroup X] [Module K X]
    {S R:Submodule K X} {v:X} (hv:v∈R):v∈S⊔R:=
  (show R≤S⊔R from le_sup_right) hv

abbrev sx630 (T:Tape730 (K:=K)):K:= -T.gamma sliceTest630 10
abbrev sy630 (T:Tape730 (K:=K)):K:= -T.gamma sliceTest630 11
abbrev sz630 (T:Tape730 (K:=K)):K:= -T.gamma sliceTest630 12

def Uold630 (p:Params630 K) (x:K):Fin 7→Vec3 K:=
  ![![-1,0,0],![-1,0,0],vec1,0,![p.z5*(1+x),0,x],![p.z5*(1+x),0,1+x],![p.z5*(1+x),0,x]]

def U4c630:Fin 7→K:=![0,0,-1,0,0,0,0]
def U11c630 (p:Params630 K) (y:K):Fin 7→K:=![0,0,p.z6*y,0,0,y,0]
def U12c630 (p:Params630 K) (z:K):Fin 7→K:=![p.z7*z,0,0,0,z,0,0]

def Vold630 (p:Params630 K) (y:K):Fin 7→Vec3 K:=
  ![vec0,vec2,-vec1,![0,p.z6*(1+y),y],0,0,0]
def V3c630:Fin 7→K:=![-1,0,0,0,0,0,0]
def V10c630 (p:Params630 K) (x:K):Fin 7→K:=![p.z5*x,x,0,0,0,0,0]
def V12c630 (p:Params630 K) (z:K):Fin 7→K:=![0,0,0,0,0,-p.z9*z,z]

theorem lift_col_repr630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (j:Fin 7):
    liftU630 ((actualSlice630 C).col j)=
    Matrix.vecMulVec vec0 (Uold630 C.p (sx630 T) j)
      +U4c630 (K:=K) j•T.U 4+U11c630 C.p (sy630 T) j•T.U 11+
        U12c630 C.p (sz630 T) j•T.U 12:=by
  change liftU630 (fun i=>(actualSlice630 C) i j)=_
  simp only [C.U 4 (by decide),C.U 11 (by decide),C.U 12 (by decide)]
  ext a b;fin_cases j <;>fin_cases a <;>fin_cases b <;>
    simp [actualSlice630,sliceMatrix630,liftU630,Matrix.of_apply,Uold630,U4c630,U11c630,U12c630,
      Utable630,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec0,vec1,vec2] <;>ring

theorem lift_row_repr630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (j:Fin 7):
    liftV630 ((actualSlice630 C).row j)=
    Matrix.vecMulVec (Vold630 C.p (sy630 T) j) vec1
      +V3c630 (K:=K) j•T.V 3+V10c630 C.p (sx630 T) j•T.V 10+
        V12c630 C.p (sz630 T) j•T.V 12:=by
  simp only [C.V 3 (by decide),C.V 10 (by decide),C.V 12 (by decide)]
  ext a b;fin_cases j <;>fin_cases a <;>fin_cases b <;>
    simp [actualSlice630,sliceMatrix630,liftV630,Matrix.of_apply,Matrix.row,Vold630,V3c630,V10c630,V12c630,
      Vtable630,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec0,vec1,vec2,vecJ] <;>ring

theorem lift_column_mem630 (M:Matrix (Fin 7) (Fin 7) K)
    (L:(Fin 7→K)→ₗ[K]M3Low223.Mat3 (K:=K)) (j:Fin 7):
    L (M.col j)∈M.mulVecLin.range.map L:=by
  apply Submodule.mem_map.mpr
  rw [Matrix.range_mulVecLin]
  exact ⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩

theorem lift_range_le630 (M:Matrix (Fin 7) (Fin 7) K)
    (L:(Fin 7→K)→ₗ[K]M3Low223.Mat3 (K:=K)) (B:Submodule K (M3Low223.Mat3 (K:=K)))
    (h:∀j,L (M.col j)∈B):M.mulVecLin.range.map L≤B:=by
  rw [Matrix.range_mulVecLin,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  exact h j

noncomputable def optLine630 (t:K) (v:M3Low223.Mat3 (K:=K)):Submodule K (M3Low223.Mat3 (K:=K)):=by
  classical
  exact if t=0 then ⊥ else K∙v

noncomputable def augU630 (T:Tape730 (K:=K)):Submodule K (M3Low223.Mat3 (K:=K)):=
  pointBank vec0⊔K∙T.U 4⊔optLine630 (sy630 T) (T.U 11)⊔optLine630 (sz630 T) (T.U 12)

noncomputable def augV630 (T:Tape730 (K:=K)):Submodule K (M3Low223.Mat3 (K:=K)):=
  rowOnlyBank (K∙(vec1:Vec3 K))⊔K∙T.V 3⊔optLine630 (sx630 T) (T.V 10)⊔optLine630 (sz630 T) (T.V 12)

theorem optLine_smul630 (t c:K) (v:M3Low223.Mat3 (K:=K)) (h:t=0→c=0):
    c•v∈optLine630 t v:=by
  classical
  by_cases ht:t=0
  · simp [optLine630,ht,h ht]
  · simp only [optLine630,if_neg ht]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem sliceU_aug_upper630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    sliceUspace630 C≤augU630 T:=by
  apply lift_range_le630 (actualSlice630 C) liftU630
  intro j
  rw [lift_col_repr630 C j]
  have h0:Matrix.vecMulVec vec0 (Uold630 C.p (sx630 T) j)∈augU630 T:=
    in_sup_left630 (in_sup_left630 (in_sup_left630 (pointBank_outer730 _ _)))
  have h4:U4c630 (K:=K) j•T.U 4∈augU630 T:=
    in_sup_left630 (in_sup_left630 (in_sup_right630 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
  have h11:U11c630 C.p (sy630 T) j•T.U 11∈augU630 T:=
    in_sup_left630 (in_sup_right630 (optLine_smul630 _ _ _ (by intro hz;fin_cases j <;> simp [U11c630,hz])))
  have h12:U12c630 C.p (sz630 T) j•T.U 12∈augU630 T:=
    in_sup_right630 (optLine_smul630 _ _ _ (by intro hz;fin_cases j <;>simp [U12c630,hz]))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h0 h4) h11) h12

theorem sliceV_aug_upper630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    sliceVspace630 C≤augV630 T:=by
  apply lift_range_le630 (actualSlice630 C).transpose liftV630
  intro j
  change liftV630 ((actualSlice630 C).row j)∈augV630 T
  rw [lift_row_repr630 C j]
  have hbank:Matrix.vecMulVec (Vold630 C.p (sy630 T) j) vec1∈rowOnlyBank (K∙(vec1:Vec3 K)):=by
    intro k
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h0:Matrix.vecMulVec (Vold630 C.p (sy630 T) j) vec1∈augV630 T:=
    in_sup_left630 (in_sup_left630 (in_sup_left630 hbank))
  have h3:V3c630 (K:=K) j•T.V 3∈augV630 T:=
    in_sup_left630 (in_sup_left630 (in_sup_right630 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
  have h10:V10c630 C.p (sx630 T) j•T.V 10∈augV630 T:=
    in_sup_left630 (in_sup_right630 (optLine_smul630 _ _ _ (by intro hz;fin_cases j <;>simp [V10c630,hz])))
  have h12:V12c630 C.p (sz630 T) j•T.V 12∈augV630 T:=
    in_sup_right630 (optLine_smul630 _ _ _ (by intro hz;fin_cases j <;>simp [V12c630,hz]))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h0 h3) h10) h12

theorem rank_sup_one_le630 (S:Submodule K (M3Low223.Mat3 (K:=K)))
    (v:M3Low223.Mat3 (K:=K)):
    Module.finrank K ↥(S⊔K∙v)≤Module.finrank K S+1:=by
  classical
  rw [rank_sup_line630];split_ifs <;>omega

theorem rank_sup_opt_le630 (S:Submodule K (M3Low223.Mat3 (K:=K)))
    (t:K) (v:M3Low223.Mat3 (K:=K)):
    Module.finrank K ↥(S⊔optLine630 t v)≤Module.finrank K S+(if t≠0 then 1 else 0):=by
  classical
  by_cases ht:t=0
  · have he:optLine630 t v=⊥:=by unfold optLine630;exact if_pos ht
    rw [he,sup_bot_eq,if_neg (not_not_intro ht),add_zero]
  · have he:optLine630 t v=K∙v:=by unfold optLine630;exact if_neg ht
    rw [he,if_pos ht]
    exact rank_sup_one_le630 S v

theorem rank_augU_le630 (T:Tape730 (K:=K)):
    Module.finrank K (augU630 T)≤4+(if sy630 T≠0 then 1 else 0)+(if sz630 T≠0 then 1 else 0):=by
  classical
  let B:=pointBank (Q:=Fin 3) (vec0:Vec3 K)
  have hb:Module.finrank K B=3:=by
    dsimp [B];rw [pointBank_finrank vec0 frame_vec0_ne730,Fintype.card_fin]
  have h1:=rank_sup_one_le630 B (T.U 4)
  have h2:=rank_sup_opt_le630 (B⊔K∙T.U 4) (sy630 T) (T.U 11)
  have h3:=rank_sup_opt_le630 (B⊔K∙T.U 4⊔optLine630 (sy630 T) (T.U 11)) (sz630 T) (T.U 12)
  change Module.finrank K ↥(B⊔K∙T.U 4⊔optLine630 (sy630 T) (T.U 11)⊔optLine630 (sz630 T) (T.U 12))≤_
  calc
    _ ≤ Module.finrank K ↥(B⊔K∙T.U 4⊔optLine630 (sy630 T) (T.U 11))+(if sz630 T≠0 then 1 else 0) := h3
    _ ≤ (Module.finrank K ↥(B⊔K∙T.U 4)+(if sy630 T≠0 then 1 else 0))+(if sz630 T≠0 then 1 else 0) := Nat.add_le_add_right h2 _
    _ ≤ (Module.finrank K B+1+(if sy630 T≠0 then 1 else 0))+(if sz630 T≠0 then 1 else 0) :=
      Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
    _ = _ := by rw [hb]

theorem rank_augV_le630 (T:Tape730 (K:=K)):
    Module.finrank K (augV630 T)≤4+(if sx630 T≠0 then 1 else 0)+(if sz630 T≠0 then 1 else 0):=by
  classical
  let B:=rowOnlyBank (P:=Fin 3) (K∙(vec1:Vec3 K))
  have hb:Module.finrank K B=3:=by
    dsimp [B];rw [rowOnlyBank_finrank,finrank_span_singleton frame_vec1_ne730,Fintype.card_fin,mul_one]
  have h1:=rank_sup_one_le630 B (T.V 3)
  have h2:=rank_sup_opt_le630 (B⊔K∙T.V 3) (sx630 T) (T.V 10)
  have h3:=rank_sup_opt_le630 (B⊔K∙T.V 3⊔optLine630 (sx630 T) (T.V 10)) (sz630 T) (T.V 12)
  change Module.finrank K ↥(B⊔K∙T.V 3⊔optLine630 (sx630 T) (T.V 10)⊔optLine630 (sz630 T) (T.V 12))≤_
  calc
    _ ≤ Module.finrank K ↥(B⊔K∙T.V 3⊔optLine630 (sx630 T) (T.V 10))+(if sz630 T≠0 then 1 else 0) := h3
    _ ≤ (Module.finrank K ↥(B⊔K∙T.V 3)+(if sx630 T≠0 then 1 else 0))+(if sz630 T≠0 then 1 else 0) := Nat.add_le_add_right h2 _
    _ ≤ (Module.finrank K B+1+(if sx630 T≠0 then 1 else 0))+(if sz630 T≠0 then 1 else 0) :=
      Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
    _ = _ := by rw [hb]

#print axioms lift_col_repr630
#print axioms lift_row_repr630
#print axioms sliceU_aug_upper630
#print axioms sliceV_aug_upper630
#print axioms rank_augU_le630
#print axioms rank_augV_le630
end M3Low630
