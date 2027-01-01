import KoszulFive
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


/- SOURCE ResidualKoszulFive.lean -/
/-! Width-independent degree-two Koszul rank bound for ordinary CP rank.
Uses D's verified wedgeTwoFive_rank_le, not an assumed native rank bound. -/
namespace M3Graph
open M3Native
open scoped BigOperators Matrix
variable {K B C I:Type*} [Field K]
variable [Fintype B] [Fintype C] [Fintype I]

def residualWedgeMatrix (a:Fin 5→K):Matrix Triple5 Pair5 K:=fun t p=>
  (if p=tMH t then a (tLo t) else 0)-
  (if p=tLH t then a (tMid t) else 0)+
  (if p=tLM t then a (tHi t) else 0)

theorem residualWedgeMatrix_map (a:Fin 5→K):
    (residualWedgeMatrix a).mulVecLin=wedgeTwoFive a:=by
  classical
  apply LinearMap.ext
  intro x
  funext t
  change (∑ p:Pair5,residualWedgeMatrix a t p*x p)=
    a (tLo t)*x (tMH t)-a (tMid t)*x (tLH t)+a (tHi t)*x (tLM t)
  simp_rw [residualWedgeMatrix,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul,zero_mul]
  simp

theorem residualWedgeMatrix_rank_le (a:Fin 5→K):(residualWedgeMatrix a).rank≤6:=by
  rw [←Matrix.finrank_range_mulVecLin,residualWedgeMatrix_map]
  exact wedgeTwoFive_rank_le a

def residualTermKoszul (a:Fin 5→K) (b:B→K) (c:C→K):Matrix (Triple5×C) (Pair5×B) K:=
  fun r j=>residualWedgeMatrix a r.1 j.1*b j.2*c r.2

def residualKoszulUp (c:C→K):Matrix (Triple5×C) Triple5 K:=fun r t=>if r.1=t then c r.2 else 0
def residualKoszulDown (b:B→K):Matrix Pair5 (Pair5×B) K:=fun p j=>if p=j.1 then b j.2 else 0

theorem residualTermKoszul_factor (a:Fin 5→K) (b:B→K) (c:C→K):
    residualTermKoszul a b c=residualKoszulUp c*(residualWedgeMatrix a*residualKoszulDown b):=by
  classical
  ext r j
  simp [residualTermKoszul,residualKoszulUp,residualKoszulDown,Matrix.mul_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc]

theorem residualTermKoszul_rank_le (a:Fin 5→K) (b:B→K) (c:C→K):
    (residualTermKoszul a b c).rank≤6:=by
  rw [residualTermKoszul_factor]
  exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans (residualWedgeMatrix_rank_le a))

theorem residual_matrix_rank_add_le {M N:Type*} [Fintype M] [Fintype N]
    (A D:Matrix M N K):(A+D).rank≤A.rank+D.rank:=by
  rw [←Matrix.finrank_range_mulVecLin,←Matrix.finrank_range_mulVecLin,←Matrix.finrank_range_mulVecLin]
  have hsub:(A+D).mulVecLin.range≤A.mulVecLin.range⊔D.mulVecLin.range:=by
    rintro y ⟨x,rfl⟩
    rw [Matrix.mulVecLin_add,LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem residualTermKoszul_sum_rank_le [DecidableEq I] (S:Finset I) (a:I→Fin 5→K) (b:I→B→K) (c:I→C→K):
    (∑ i∈S,residualTermKoszul (a i) (b i) (c i)).rank≤6*S.card:=by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    have h:=(residual_matrix_rank_add_le (residualTermKoszul (a i) (b i) (c i))
      (∑ j∈S,residualTermKoszul (a j) (b j) (c j))).trans
      (Nat.add_le_add (residualTermKoszul_rank_le (a i) (b i) (c i)) ih)
    omega

def residualKoszul (D:Fin 5→Matrix C B K):Matrix (Triple5×C) (Pair5×B) K:=fun r j=>
  (if j.1=tMH r.1 then D (tLo r.1) r.2 j.2 else 0)-
  (if j.1=tLH r.1 then D (tMid r.1) r.2 j.2 else 0)+
  (if j.1=tLM r.1 then D (tHi r.1) r.2 j.2 else 0)

theorem residualKoszul_sum (D:Fin 5→Matrix C B K) (a:I→Fin 5→K) (b:I→B→K) (c:I→C→K)
    (h:∀j u v,D j u v=∑i,a i j*b i v*c i u):
    residualKoszul D=∑i,residualTermKoszul (a i) (b i) (c i):=by
  classical
  ext r j
  simp only [residualKoszul,Matrix.sum_apply,residualTermKoszul,residualWedgeMatrix]
  simp_rw [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  split_ifs <;> simp [h]

theorem residualKoszul_rank_bound (D:Fin 5→Matrix C B K) (a:I→Fin 5→K) (b:I→B→K) (c:I→C→K)
    (h:∀j u v,D j u v=∑i,a i j*b i v*c i u):
    (residualKoszul D).rank≤6*Fintype.card I:=by
  classical
  rw [residualKoszul_sum D a b c h]
  simpa using residualTermKoszul_sum_rank_le Finset.univ a b c

/-- All rank-nine 6³ residuals have the rank54 Koszul upper bound after
an arbitrary linear five-coordinate projection of the first factor. -/
theorem nine_term_projected_koszul (D:Fin 6→Matrix (Fin 6) (Fin 6) K)
    (L:Fin 5→Fin 6→K)
    (a b c:Fin 9→Fin 6→K)
    (h:∀j u v,D j u v=∑i,a i j*b i v*c i u):
    (residualKoszul (fun j u v=>∑k,L j k*D k u v)).rank≤54:=by
  have he:∀j u v,(∑k,L j k*D k u v)=∑i,(∑k,L j k*a i k)*b i v*c i u:=by
    intro j u v
    simp_rw [h,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simpa using residualKoszul_rank_bound (I:=Fin 9) _ (fun i j=>∑k,L j k*a i k) b c he

/-- Over any field, an exact left inverse of an explicitly selected
minor gives the certified rank lower bound used in the symbolic chart. -/
theorem field_leftInverse_minor_rank {M N J:Type*} [Fintype M] [Fintype N] [Fintype J] [DecidableEq J]
    (A:Matrix M N K) (r:J→M) (c:J→N) (B':Matrix J J K)
    (h:B'*(A.submatrix r c)=1):Fintype.card J≤A.rank:=by
  have hr:=Matrix.rank_mul_le_right B' (A.submatrix r c)
  rw [h,Matrix.rank_one] at hr
  exact hr.trans (Matrix.rank_submatrix_le_of_finite_width _ _ _)

end M3Graph
#print axioms M3Graph.residualKoszul_rank_bound
#print axioms M3Graph.nine_term_projected_koszul
#print axioms M3Graph.field_leftInverse_minor_rank
