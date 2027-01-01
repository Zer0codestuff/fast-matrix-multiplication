import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Exact pivot determinant identity for a selected ordered square minor.
Every nonzero pivot is justified by a separate certificate. No numerical
or generic-full-rank argument is used. -/
namespace M3Graph
open scoped BigOperators Matrix
variable {K:Type*} [Field K]

def pivotSchur {n:Nat} (A:Matrix (Fin (n+1)) (Fin (n+1)) K):Matrix (Fin n) (Fin n) K:=
  fun i j=>A i.succ j.succ-(A i.succ 0/A 0 0)*A 0 j.succ

theorem det_pivotSchur {n:Nat} (A:Matrix (Fin (n+1)) (Fin (n+1)) K) (hp:A 0 0≠0):
    A.det=A 0 0*(pivotSchur A).det:=by
  let c:Fin (n+1)→K:=fun i=>if i=0 then 0 else -(A i 0/A 0 0)
  let E:Matrix (Fin (n+1)) (Fin (n+1)) K:=fun i j=>A i j+c i*A 0 j
  have he:E.det=A.det:=Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun i j=>rfl)
  have hz (i:Fin n):E i.succ 0=0:=by
    simp [E,c,Fin.succ_ne_zero]
    field_simp [hp]
    <;>ring
  have h0:E 0 0=A 0 0:=by simp [E,c]
  have hS:E.submatrix (0:Fin (n+1)).succAbove Fin.succ=pivotSchur A:=by
    ext i j
    change E ((0:Fin (n+1)).succAbove i) j.succ=pivotSchur A i j
    simp [E,c,pivotSchur,Fin.succ_ne_zero,sub_eq_add_neg,neg_mul]
  rw [←he,Matrix.det_succ_column_zero,Fin.sum_univ_succ,h0,hS]
  simp [hz]

def pivotAll : (n:Nat)→Matrix (Fin n) (Fin n) K→Prop
  | 0,_=>True
  | n+1,A=> A 0 0≠0 ∧ pivotAll n (pivotSchur A)

theorem det_ne_zero_of_pivotAll (n:Nat) (A:Matrix (Fin n) (Fin n) K) (h:pivotAll n A):A.det≠0:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    change A 0 0≠0∧pivotAll n (pivotSchur A) at h
    rw [det_pivotSchur A h.1]
    exact mul_ne_zero h.1 (ih (pivotSchur A) h.2)

/-- A certified pivot sequence in an ordered minor lower-bounds the
rank of the original rectangular matrix. -/
theorem rank_of_pivot_minor {M N:Type*} [Fintype M] [Fintype N]
    (A:Matrix M N K) (n:Nat) (r:Fin n→M) (c:Fin n→N)
    (h:pivotAll n (A.submatrix r c)):n≤A.rank:=by
  have hdet:=det_ne_zero_of_pivotAll n (A.submatrix r c) h
  have he:((A.submatrix r c)⁻¹*(A.submatrix r c))=1:=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hr:=Matrix.rank_mul_le_right (A.submatrix r c)⁻¹ (A.submatrix r c)
  rw [he,Matrix.rank_one,Fintype.card_fin] at hr
  exact hr.trans (Matrix.rank_submatrix_le_of_finite_width _ _ _)

end M3Graph
#print axioms M3Graph.det_pivotSchur
#print axioms M3Graph.rank_of_pivot_minor
