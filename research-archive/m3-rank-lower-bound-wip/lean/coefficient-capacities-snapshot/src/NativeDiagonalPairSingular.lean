import NativeCenterGauge
import PencilRankOneReduction
/-! In a common eigenbasis, a singular two-dimensional pencil has a
common zero diagonal coordinate. Two distinct such coordinates force
rank at most one. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Conductor M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem diagonal_pair_has_common_zero
    (A X Y:Matrix (Fin 3) (Fin 3) K)
    (b:Module.Basis (Fin 3) K (Fin 3→K)) (x y:Fin 3→K)
    (hx:∀ i,(A⁻¹*X).mulVecLin (b i)=x i • b i)
    (hy:∀ i,(A⁻¹*Y).mulVecLin (b i)=y i • b i)
    (hSing:∀ s t:K,(s • X+t • Y).det=0) :
    ∃ i:Fin 3,x i=0∧y i=0 := by
  classical
  by_contra! h
  let f (i:Fin 3) : (K×K)→ₗ[K]K := {
    toFun p:=p.1*x i+p.2*y i
    map_add' p q:=by simp [add_mul]; ring
    map_smul' c p:=by dsimp; ring }
  have hf : ∀ i,(f i).ker≠⊤ := by
    intro i he
    have hz:=LinearMap.ker_eq_top.mp he
    have hx0:=LinearMap.congr_fun hz (1,0)
    have hy0:=LinearMap.congr_fun hz (0,1)
    change 1*x i+0*y i=0 at hx0
    change 0*x i+1*y i=0 at hy0
    simp at hx0 hy0
    exact h i hx0 hy0
  obtain ⟨p,hp⟩:=exists_avoid_fintype (fun i=>(f i).ker) hf
  have hn(i:Fin 3):p.1*x i+p.2*y i≠0:=fun he=>hp i (LinearMap.mem_ker.mpr he)
  have he (i:Fin 3) : (A⁻¹*(p.1 • X+p.2 • Y)).mulVecLin (b i)=
      (p.1*x i+p.2*y i) • b i := by
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mulVecLin_add,
      matrix_mulVecLin_smul,matrix_mulVecLin_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      hx,hy,smul_smul,smul_smul,add_smul]
  have hdiag:=eigenbasis_matrix_diagonal b _ (fun i=>p.1*x i+p.2*y i) he
  rw [← basis_matrix_leftRight] at hdiag
  have hh:=congrArg Matrix.det hdiag
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,hSing,mul_zero,mul_zero,zero_mul,Matrix.det_diagonal] at hh
  exact (Finset.prod_ne_zero_iff.mpr (fun i _=>hn i)) hh.symm

theorem diagonal_two_zeros_rank_le_one (x:Fin 3→K) (i j:Fin 3) (hij:i≠j)
    (hi:x i=0) (hj:x j=0) : (Matrix.diagonal x).rank≤1 := by
  classical
  rw [Matrix.rank_diagonal]
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  intro p q
  apply Subtype.ext
  have hp1:p.val≠i:=fun he=>p.property (he.symm ▸ hi)
  have hp2:p.val≠j:=fun he=>p.property (he.symm ▸ hj)
  have hq1:q.val≠i:=fun he=>q.property (he.symm ▸ hi)
  have hq2:q.val≠j:=fun he=>q.property (he.symm ▸ hj)
  by_contra hne
  omega

theorem rankOne_of_normalized_diag_two_zeros
    (A X:Matrix (Fin 3) (Fin 3) K) (hA:A.det≠0)
    (b:Module.Basis (Fin 3) K (Fin 3→K)) (x:Fin 3→K)
    (hx:∀ i,(A⁻¹*X).mulVecLin (b i)=x i • b i)
    (p q:Fin 3) (hpq:p≠q) (hp:x p=0) (hq:x q=0) : X.rank≤1 := by
  have hh:=eigenbasis_matrix_diagonal b _ x hx
  rw [← basis_matrix_leftRight] at hh
  have hX : X=A*basisRight b*Matrix.diagonal x*basisLeft b := by
    rw [← hh]
    calc
      _=A*(A⁻¹*X):=by rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mul]
      _=A*(basisRight b*basisLeft b)*(A⁻¹*X)*(basisRight b*basisLeft b):=by rw [basisRightLeft,Matrix.mul_one,Matrix.mul_one]
      _=_:=by simp only [Matrix.mul_assoc]
  rw [hX]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (diagonal_two_zeros_rank_le_one x p q hpq hp hq))

#print axioms diagonal_pair_has_common_zero
#print axioms rankOne_of_normalized_diag_two_zeros
end M3Native
