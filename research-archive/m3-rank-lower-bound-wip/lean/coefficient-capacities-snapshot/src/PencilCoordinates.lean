import PencilNoDefectEigenbasis
import Mathlib.LinearAlgebra.Matrix.Rank
/-! Exact coordinate transport for a pencil. The physical collision
witness and the rank of the commutator are unchanged by basis choice. -/
open scoped BigOperators Matrix
namespace M3Native
variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype J] [DecidableEq J]

theorem basis_matrix_coord (b : Module.Basis J K V) (A : Module.End K V) (x:V) :
    (LinearMap.toMatrix b b A).mulVecLin (b.equivFun x)=b.equivFun (A x) := by
  simpa only [Matrix.mulVecLin_apply,Module.Basis.equivFun_apply] using
    LinearMap.toMatrix_mulVec_repr b b A x

theorem basis_matrix_no_defect (b : Module.Basis J K V) (A : Module.End K V)
    (h : A.ker⊓A.range=(⊥ : Submodule K V)) :
    (LinearMap.toMatrix b b A).mulVecLin.ker⊓(LinearMap.toMatrix b b A).mulVecLin.range=⊥ := by
  let M:=(LinearMap.toMatrix b b A).mulVecLin
  change M.ker⊓M.range=⊥
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x,hx⟩:=hz.2
  obtain ⟨v,rfl⟩:=b.equivFun.surjective x
  have he : z=b.equivFun (A v):=hx.symm.trans (basis_matrix_coord b A v)
  have hk : A (A v)=0 := by
    apply b.equivFun.injective
    rw [← basis_matrix_coord,← he,map_zero]
    exact LinearMap.mem_ker.mp hz.1
  have hm : A v∈A.ker⊓A.range := ⟨LinearMap.mem_ker.mpr hk,⟨v,rfl⟩⟩
  rw [h,Submodule.mem_bot] at hm
  rw [he,hm,map_zero]
  exact Submodule.zero_mem _

theorem eigenbasis_matrix_diagonal (b : Module.Basis J K V) (A : Module.End K V)
    (a:J→K) (ha : ∀ i,A (b i)=a i • b i) :
    LinearMap.toMatrix b b A=Matrix.diagonal a := by
  ext i j
  rw [LinearMap.toMatrix_apply,ha,map_smul,Finsupp.smul_apply,Module.Basis.repr_self_apply]
  by_cases h:i=j <;> simp [Matrix.diagonal_apply,h,eq_comm]

theorem basis_matrix_rank (b : Module.Basis J K V) (A : Module.End K V) :
    (LinearMap.toMatrix b b A).rank=Module.finrank K A.range := by
  rw [(LinearMap.toMatrix b b A).rank_eq_finrank_range_toLin b b,Matrix.toLin_toMatrix]

theorem basis_matrix_comm_rank (b : Module.Basis J K V) (A B : Module.End K V) :
    (LinearMap.toMatrix b b A*LinearMap.toMatrix b b B-
      LinearMap.toMatrix b b B*LinearMap.toMatrix b b A).rank=
      Module.finrank K (A.comp B-B.comp A).range := by
  rw [← LinearMap.toMatrix_comp b b b A B,← LinearMap.toMatrix_comp b b b B A,
    ← map_sub,basis_matrix_rank]

#print axioms basis_matrix_no_defect
#print axioms basis_matrix_comm_rank
end M3Native
