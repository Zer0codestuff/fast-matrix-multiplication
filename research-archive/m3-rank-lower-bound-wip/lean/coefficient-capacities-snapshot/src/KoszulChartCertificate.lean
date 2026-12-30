import KoszulFive
import Mathlib.LinearAlgebra.Matrix.Rank
/-! Native width-one degree-two Koszul matrix and all-characteristic
transfer of certified integer unit minors. -/
namespace M3Native
variable {R : Type*} [Ring R]

def koszulFiveMatrix (C : Fin 5→Matrix (Fin 3) (Fin 3) R) :
    Matrix (Triple5×Fin 3) (Pair5×Fin 3) R :=
  fun r c=>if c.1=tMH r.1 then C (tLo r.1) r.2 c.2
    else if c.1=tLH r.1 then -C (tMid r.1) r.2 c.2
    else if c.1=tLM r.1 then C (tHi r.1) r.2 c.2 else 0

theorem koszulFiveMatrix_intCast (K : Type*) [Field K]
    (C : Fin 5→Matrix (Fin 3) (Fin 3) ℤ) :
    (koszulFiveMatrix C).map (Int.castRingHom K) =
      koszulFiveMatrix (fun j=>(C j).map (Int.castRingHom K)) := by
  ext r c
  simp only [koszulFiveMatrix,Matrix.map_apply]
  split_ifs <;> simp

theorem int_leftInverse_minor_rank {K : Type*} [Field K]
    {M N J : Type*} [Fintype M] [Fintype N] [Fintype J] [DecidableEq J]
    (A : Matrix M N ℤ) (r : J→M) (c : J→N) (B : Matrix J J ℤ)
    (h : B*(A.submatrix r c)=1) :
    Fintype.card J≤(A.map (Int.castRingHom K)).rank := by
  have he := congrArg (fun X : Matrix J J ℤ=>X.map (Int.castRingHom K)) h
  simp only [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)] at he
  have hm : (A.submatrix r c).map (Int.castRingHom K)=
      (A.map (Int.castRingHom K)).submatrix r c := rfl
  rw [hm] at he
  have h1 := Matrix.rank_mul_le_right (B.map (Int.castRingHom K))
    ((A.map (Int.castRingHom K)).submatrix r c)
  rw [he,Matrix.rank_one] at h1
  exact h1.trans (Matrix.rank_submatrix_le_of_finite_width _ _ _)

theorem koszulFive_rank_of_certificate {K : Type*} [Field K] {n : ℕ}
    (C : Fin 5→Matrix (Fin 3) (Fin 3) ℤ)
    (r : Fin n→Triple5×Fin 3) (c : Fin n→Pair5×Fin 3)
    (B : Matrix (Fin n) (Fin n) ℤ)
    (h : B*((koszulFiveMatrix C).submatrix r c)=1) :
    n≤(koszulFiveMatrix (fun j=>(C j).map (Int.castRingHom K))).rank := by
  have hh := int_leftInverse_minor_rank (K:=K) _ r c B h
  rw [Fintype.card_fin,koszulFiveMatrix_intCast K C] at hh
  exact hh

#print axioms koszulFive_rank_of_certificate
end M3Native
