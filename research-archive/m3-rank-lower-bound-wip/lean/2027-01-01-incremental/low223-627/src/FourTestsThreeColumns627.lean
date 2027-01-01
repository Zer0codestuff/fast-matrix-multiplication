import SevenMissingGuard627
import NativeFourProportional
/-! Four independent native matrix tests on three distinct physical
column axes force at least twelve labels. The last two tests share
the third column line but have independent rows. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem four_three_col_impossible627 {S:Tape730 (K:=K)} (h:S.BrentExact)
    (r0 r1 r2 r3:Vec3 K) (hr0:r0≠0) (hr1:r1≠0) (hr2:r2≠0) (hr3:r3≠0)
    (h23:K∙r2≠K∙r3) (G:Finset (Fin 21)) (hc:G.card≤11)
    (h0:activeSlice S (Matrix.vecMulVec vec0 r0)⊆G)
    (h1:activeSlice S (Matrix.vecMulVec vec1 r1)⊆G)
    (h2:activeSlice S (Matrix.vecMulVec vec2 r2)⊆G)
    (h3:activeSlice S (Matrix.vecMulVec vec2 r3)⊆G):False:=by
  classical
  let D:Fin 4→M3Low223.Mat3 (K:=K):=![Matrix.vecMulVec vec0 r0,Matrix.vecMulVec vec1 r1,Matrix.vecMulVec vec2 r2,Matrix.vecMulVec vec2 r3]
  have hi:LinearIndependent K D:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    rw [Fin.sum_univ_four] at he
    change c 0•Matrix.vecMulVec vec0 r0+c 1•Matrix.vecMulVec vec1 r1+
      c 2•Matrix.vecMulVec vec2 r2+c 3•Matrix.vecMulVec vec2 r3=0 at he
    obtain ⟨j0,hj0⟩:=M3Pointcap.exists_nonzero_coord hr0
    obtain ⟨j1,hj1⟩:=M3Pointcap.exists_nonzero_coord hr1
    have hc0:c 0=0:=by
      have hh:=congrFun (congrFun he 0) j0
      have he0:c 0*r0 j0=0:=by
        simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.zero_apply] at hh
        simpa [vec0,vec1,vec2] using hh
      exact (mul_eq_zero.mp he0).resolve_right hj0
    have hc1:c 1=0:=by
      have hh:=congrFun (congrFun he 1) j1
      have he1:c 1*r1 j1=0:=by
        simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.zero_apply] at hh
        simpa [vec0,vec1,vec2] using hh
      exact (mul_eq_zero.mp he1).resolve_right hj1
    have he23:c 2•r2+c 3•r3=0:=by
      funext j
      have hh:=congrFun (congrFun he 2) j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.zero_apply] at hh
      simpa [vec0,vec1,vec2] using hh
    have hc2:c 2=0:=by
      by_contra hn
      apply line_not_mem_other r2 r3 hr2 hr3 h23
      apply (Submodule.smul_mem_iff _ hn).mp
      rw [eq_neg_of_add_eq_zero_left he23]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have hc3:c 3=0:=by
      rw [hc2,zero_smul,zero_add] at he23
      exact (smul_eq_zero.mp he23).resolve_right hr3
    fin_cases i <;> assumption
  let E:=Submodule.span K (Set.range D)
  have he4:Module.finrank K E=4:=by
    change Module.finrank K (Submodule.span K (Set.range D))=4
    rw [finrank_span_eq_card hi,Fintype.card_fin]
  have hs:E≤testSpace S G:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩ i hi
    by_contra hn
    have hm:i∈activeSlice S (D j):=by simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hn
    apply hi
    fin_cases j
    · exact h0 hm
    · exact h1 hm
    · exact h2 hm
    · exact h3 hm
  have he0:vec0∈colAggregate E:=by
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr0
    apply (Submodule.smul_mem_iff _ hj).mp
    have hmem:(fun i=>D 0 i j)∈colAggregate E:=Submodule.subset_span ⟨_,Submodule.subset_span ⟨0,rfl⟩,j,rfl⟩
    convert hmem using 1
    funext i;simp [D,Matrix.vecMulVec_apply,mul_comm]
  have he1:vec1∈colAggregate E:=by
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr1
    apply (Submodule.smul_mem_iff _ hj).mp
    have hmem:(fun i=>D 1 i j)∈colAggregate E:=Submodule.subset_span ⟨_,Submodule.subset_span ⟨1,rfl⟩,j,rfl⟩
    convert hmem using 1
    funext i;simp [D,Matrix.vecMulVec_apply,mul_comm]
  have he2:vec2∈colAggregate E:=by
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr2
    apply (Submodule.smul_mem_iff _ hj).mp
    have hmem:(fun i=>D 2 i j)∈colAggregate E:=Submodule.subset_span ⟨_,Submodule.subset_span ⟨2,rfl⟩,j,rfl⟩
    convert hmem using 1
    funext i;simp [D,Matrix.vecMulVec_apply,mul_comm]
  have htop:colAggregate E=⊤:=by
    apply top_unique
    intro v hv
    have he:v=v 0•vec0+v 1•vec1+v 2•vec2:=by funext j;fin_cases j <;> simp [vec0,vec1,vec2]
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)) (Submodule.smul_mem _ _ he2)
  have hcol:Module.finrank K (colAggregate E)=3:=by rw [htop,finrank_top];simp
  have h12:=native_four_strict_colaggregate h (by simp) (by simp) (by simp) G E (fun C hC=>hs hC) he4 hcol
  omega
#print axioms four_three_col_impossible627
end M3Low627
