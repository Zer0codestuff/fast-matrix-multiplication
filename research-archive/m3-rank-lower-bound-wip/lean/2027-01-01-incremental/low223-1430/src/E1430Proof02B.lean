import E1430Proof02A
import ProjectedPairForbidden730
import Chart730Planes
import PlaneSelectorDirection


/- Exact body of PhysicalOuter1430.lean; imports hoisted. -/
/-! Raw physical outer-vector calculations, all characteristic. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

theorem outer_same_col1430 (a b c d:Fin 3→K) (hb:b≠0)
    (h:Matrix.vecMulVec a b=Matrix.vecMulVec c d):a∈K∙c:=by
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hb
  have he:b j•a=d j•c:=by
    funext i
    have hh:=congrFun (congrFun h i) j
    simpa [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hh
  apply (Submodule.smul_mem_iff _ hj).mp
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem outer_same_row1430 (a b c d:Fin 3→K) (ha:a≠0)
    (h:Matrix.vecMulVec a b=Matrix.vecMulVec c d):b∈K∙d:=by
  have he:=congrArg Matrix.transpose h
  simp only [Matrix.transpose_vecMulVec] at he
  exact outer_same_col1430 b a d c ha he

theorem wRow_outer1430 {T:Tape730 (K:=K)} (r a b:Fin 3→K)
    (i:Fin 21) (h:T.W i=Matrix.vecMulVec a b):
    wRow T r i=dotProduct r a • b:=by
  rw [wRow,h,Matrix.vecMul_vecMulVec]

theorem wRow_outer_vanish1430 {T:Tape730 (K:=K)} (r a b:Fin 3→K)
    (i:Fin 21) (h:T.W i=Matrix.vecMulVec a b) (hb:b≠0):
    wRow T r i=0↔dotProduct r a=0:=by
  rw [wRow_outer1430 r a b i h]
  exact ⟨fun he=>(smul_eq_zero.mp he).resolve_right hb,
    fun he=>by rw [he,zero_smul]⟩

theorem dot_zero_of_span1430 (u v w:Fin 3→K)
    (h:u∈K∙v) (hz:dotProduct v w=0):dotProduct u w=0:=by
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp h
  rw [smul_dotProduct,hz,smul_zero]

theorem nonzero_dot_of_span1430 (u v w:Fin 3→K)
    (h:u∈K∙v) (hn:dotProduct v w≠0) (hu:u≠0):dotProduct u w≠0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  rw [←hc,smul_dotProduct,smul_eq_mul]
  apply mul_ne_zero _ hn
  intro hz; rw [hz,zero_smul] at hc;exact hu hc.symm

theorem same_span_symm1430 (a b:Fin 3→K) (ha:a≠0)
    (h:a∈K∙b):b∈K∙a:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have hn:c≠0:=by intro he;rw [he,zero_smul] at hc;exact ha hc.symm
  exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [←hc,smul_smul,inv_mul_cancel₀ hn,one_smul]⟩

theorem old_span_exterior1430 [IsAlgClosed K] {T:Tape730 (K:=K)}
    (h:T.BrentExact) (a r c:Fin 3→K) (ha:a≠0) (hr:r≠0) (hc:c≠0)
    (L:Finset (Fin 21)) (hL:activeSlice T (Matrix.vecMulVec a r)=L) (h3:L.card=3)
    (i:Fin 21) (hi:i∉L) (d:Fin 3→K) (hU:T.U i=Matrix.vecMulVec c d):
    ¬ c∈K∙a:=by
  intro hs
  have hbank:activeU T L=pointBank a:=by
    rw [←hL];exact rankOne_support3_bank h a r ha hr (by simp) (by rwa [hL])
  have hh:=exact_point_capacity3 h (by simp) a ha (insert i L) (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [hU]
      intro k
      have he:(fun p=>Matrix.vecMulVec c d p k)=d k•c:=by
        funext p;simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
      change (fun p=>Matrix.vecMulVec c d p k)∈K∙a
      rw [he]
      exact Submodule.smul_mem _ _ hs
    · rw [←hbank];exact activeU_mem T _ _ hj)
  rw [Finset.card_insert_of_notMem hi,h3] at hh
  omega

#print axioms outer_same_col1430
#print axioms outer_same_row1430
#print axioms wRow_outer1430
#print axioms old_span_exterior1430
end M3Low1430

/- Exact body of Orientations1430.lean; imports hoisted. -/
/-! Raw orientations for the two interacting physical planes. All support
equalities are exact (transpose and cyclic tape operations). -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def SB1430 (R:Raw1430 K):Tape730 (K:=K):=R.T.rotate.reverse
def SA1430 (R:Raw1430 K):Tape730 (K:=K):=R.T.rotate

structure FramesB1430 (R:Raw1430 K) where
  A0:HeldTriple730 (SB1430 R).rotate (R.A.row 0) (R.A.col 0) idxA0_1430
  A1:HeldTriple730 (SB1430 R).rotate (R.A.row 1) (R.A.col 1) idxA1_1430
  B0:HeldTriple730 (SB1430 R).rotate.rotate (R.C.row 0) (R.C.col 0) idxC0_1430
  B1:HeldTriple730 (SB1430 R).rotate.rotate (R.C.row 1) (R.C.col 1) idxC1_1430
  B2:HeldTriple730 (SB1430 R).rotate.rotate (R.C.row 2) (R.C.col 2) idxC2_1430
  C0:HeldTriple730 (SB1430 R) (R.B.row 0) (R.B.col 0) idxB0_1430
  C1:HeldTriple730 (SB1430 R) (R.B.row 1) (R.B.col 1) idxB1_1430

theorem SB_A_support1430 (R:Raw1430 K) (j:Fin 2):
    activeSlice (SB1430 R).rotate (Matrix.vecMulVec (R.A.row j) (R.A.col j))=setsA1430 j:=by
  change activeSlice R.T.reverse _=_
  rw [reverse_alpha730];exact R.A.support j

theorem SB_B_support1430 (R:Raw1430 K) (j:Fin 3):
    activeSlice (SB1430 R).rotate.rotate (Matrix.vecMulVec (R.C.row j) (R.C.col j))=setsC1430 j:=by
  change activeSlice R.T.reverse.rotate _=_
  rw [activeSlice_reverse_rotate_outer];exact R.C.support j

theorem SB_C_support1430 (R:Raw1430 K) (j:Fin 2):
    activeSlice (SB1430 R) (Matrix.vecMulVec (R.B.row j) (R.B.col j))=setsB1430 j:=by
  change activeSlice R.T.reverse.rotate.rotate _=_
  rw [reverse_beta730];exact R.B.support j

theorem framesB1430_exists (R:Raw1430 K):Nonempty (FramesB1430 R):=by
  classical
  have he:R.T.rotate.reverse.BrentExact:=R.exact.rotate.reverse
  obtain ⟨A0⟩:=held_at_set730 he.rotate _ _ (R.A.rowNZ 0) (R.A.colNZ 0)
    idxA0_1430 (by decide) A0set1430 (by decide) (SB_A_support1430 R 0) (by decide)
  obtain ⟨A1⟩:=held_at_set730 he.rotate _ _ (R.A.rowNZ 1) (R.A.colNZ 1)
    idxA1_1430 (by decide) A1set1430 (by decide) (SB_A_support1430 R 1) (by decide)
  obtain ⟨B0⟩:=held_at_set730 he.rotate.rotate _ _ (R.C.rowNZ 0) (R.C.colNZ 0)
    idxC0_1430 (by decide) C0set1430 (by decide) (SB_B_support1430 R 0) (by decide)
  obtain ⟨B1⟩:=held_at_set730 he.rotate.rotate _ _ (R.C.rowNZ 1) (R.C.colNZ 1)
    idxC1_1430 (by decide) C1set1430 (by decide) (SB_B_support1430 R 1) (by decide)
  obtain ⟨B2⟩:=held_at_set730 he.rotate.rotate _ _ (R.C.rowNZ 2) (R.C.colNZ 2)
    idxC2_1430 (by decide) C2set1430 (by decide) (SB_B_support1430 R 2) (by decide)
  obtain ⟨C0⟩:=held_at_set730 he _ _ (R.B.rowNZ 0) (R.B.colNZ 0)
    idxB0_1430 (by decide) B0set1430 (by decide) (SB_C_support1430 R 0) (by decide)
  obtain ⟨C1⟩:=held_at_set730 he _ _ (R.B.rowNZ 1) (R.B.colNZ 1)
    idxB1_1430 (by decide) B1set1430 (by decide) (SB_C_support1430 R 1) (by decide)
  exact ⟨⟨A0,A1,B0,B1,B2,C0,C1⟩⟩

theorem SB_coverA1430 (R:Raw1430 K) (G:Finset (Fin 21))
    (hG:CAtom (SB1430 R).rotate G):∃j,setsA1430 j=G:=by
  obtain ⟨h3,q,p,hq,hp,hs⟩:=hG
  change activeSlice R.T.reverse (Matrix.vecMulVec q p)=G at hs
  rw [reverse_alpha730] at hs
  exact R.coverA G ⟨h3,p,q,hp,hq,hs⟩

theorem SA_coverB1430 (R:Raw1430 K) (G:Finset (Fin 21))
    (hG:CAtom (SA1430 R).rotate.rotate G):∃j,setsC1430 j=G:=
  R.coverC G hG

theorem SB_AX7_absent1430 (R:Raw1430 K) (G:Finset (Fin 21))
    (hG:CAtom (SB1430 R).rotate G): (7:Fin 21)∉G:=by
  obtain ⟨j,hj⟩:=SB_coverA1430 R G hG
  rw [←hj];fin_cases j <;> decide

theorem SA_AX6_absent1430 (R:Raw1430 K) (G:Finset (Fin 21))
    (hG:CAtom (SA1430 R).rotate G): (6:Fin 21)∉G:=by
  obtain ⟨j,hj⟩:=R.coverB G hG
  rw [←hj];fin_cases j <;> decide

#print axioms framesB1430_exists
#print axioms SB_coverA1430
#print axioms SB_AX7_absent1430
#print axioms SA_AX6_absent1430
end M3Low1430
