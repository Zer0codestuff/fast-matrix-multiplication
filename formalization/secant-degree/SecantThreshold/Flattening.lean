import SecantThreshold.Koszul
import SecantDegree.Polynomial

noncomputable section
namespace SecantThreshold
open Matrix Finset MvPolynomial SecantDegree
open scoped Kronecker

abbrev cube (d : ℕ) := fun _ : Fin 3 => d

theorem det_homogeneous {I σ : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I (MvPolynomial σ ℂ)) (h : ∀ i j, (M i j).IsHomogeneous 1) :
    M.det.IsHomogeneous (Fintype.card I) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro p _
  have hom := IsHomogeneous.prod univ (fun i => M (p i) i) (fun _ => 1) (fun i _ => h _ _)
  simpa using hom.C_mul (((p.sign : ℤ) : ℂ))

theorem rank_sum_bound {I J E : Type} [Fintype I] [Fintype J] (s : Finset E)
    (M : E → Matrix I J ℂ) {k : ℕ} (h : ∀ i, (M i).rank ≤ k) :
    (∑ i ∈ s, M i).rank ≤ s.card*k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let B := ∑ j ∈ s, M j
    have le : (M i + B).mulVecLin.range ≤ (M i).mulVecLin.range ⊔ B.mulVecLin.range := by
      rintro _ ⟨x,rfl⟩
      rw [mulVecLin_apply,add_mulVec]
      exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
    have hi' := (Submodule.finrank_mono le).trans (Nat.le.intro
      (Submodule.finrank_sup_add_finrank_inf_eq _ _))
    rw [finrank_range_mulVecLin,finrank_range_mulVecLin,finrank_range_mulVecLin] at hi'
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,Nat.add_comm (s.card*k)]
    exact hi'.trans (Nat.add_le_add (h i) ih)

namespace Koszul
variable {n a b d : ℕ}

abbrev Rows (n a b : ℕ) := (Blade n a × Blade n (a+1)) × Fin b

structure Packing (n a b d : ℕ) where
  x : Fin n ↪ Fin d
  y : (Blade n a × Fin b) ↪ Fin d
  z : (Blade n (a+1) × Fin b) ↪ Fin d

namespace Packing
variable (P : Packing n a b d)
def index (i : Fin n) (j : Blade n a × Fin b) (k : Blade n (a+1) × Fin b) :
    BasisIdx (cube d) := ![P.x i, P.y j, P.z k]

def flat (T : Tensor (cube d)) : Matrix (Rows n a b) (Rows n a b) ℂ :=
  Matrix.of fun r s => ∑ i, create a i r.1.2 s.1.1 *
    T (P.index i (r.1.1,r.2) (s.1.2,s.2))

def universal : Matrix (Rows n a b) (Rows n a b) (Poly (cube d)) :=
  Matrix.of fun r s => ∑ i, C (create a i r.1.2 s.1.1) *
    X (P.index i (r.1.1,r.2) (s.1.2,s.2))

theorem eval_det (T : Tensor (cube d)) :
    eval T P.universal.det = (P.flat T).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval T (P.universal i j) = _
  simp [universal,flat]

theorem pure_rank (v : Factors (cube d)) (t : ℂ) :
    (t • P.flat (rankOne v)).rank ≤ (n-1).choose a := by
  let A : Matrix (Rows n a b) (Blade n (a+1)) ℂ := Matrix.of fun r j =>
    if r.1.2 = j then t * v 1 (P.y (r.1.1,r.2)) else 0
  let B : Matrix (Blade n a) (Rows n a b) ℂ := Matrix.of fun i s =>
    if i = s.1.1 then v 2 (P.z (s.1.2,s.2)) else 0
  let x : Fin n → ℂ := fun i => v 0 (P.x i)
  have he : t • P.flat (rankOne v) = A * wedge a x * B := by
    ext r s
    simp [A,B,flat,Matrix.mul_apply,ite_mul,mul_ite,wedge,Matrix.sum_apply,x,rankOne,
      Fin.prod_univ_three,index,Matrix.cons_val,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (wedge_rank _ _))

theorem secant_rank {r : ℕ} (z : Fin r → ℂ) (v : Fin r → Factors (cube d)) :
    (P.flat (secantMap _ _ z v)).rank ≤ r * (n-1).choose a := by
  have he : P.flat (secantMap _ _ z v) = ∑ i, z i • P.flat (rankOne (v i)) := by
    ext x y
    simp only [flat,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,secantMap,
      Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  simpa using rank_sum_bound univ (fun i => z i • P.flat (rankOne (v i)))
    (fun i => P.pure_rank _ _)

def square (n a : ℕ) :=
  (transfer n a a).submatrix (Equiv.prodComm _ _) (Equiv.refl _)

theorem specialized : ∃ T : Tensor (cube d), P.flat T =
    square n a ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ) := by
  let idx := fun p : Fin n × (Blade n a × Fin b) × (Blade n (a+1) × Fin b) =>
    P.index p.1 p.2.1 p.2.2
  have hi : Function.Injective idx := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
    have e₁ := congrFun h 0
    have e₂ := congrFun h 1
    have e₃ := congrFun h 2
    exact Prod.ext (P.x.injective e₁) (Prod.ext (P.y.injective e₂) (P.z.injective e₃))
  let f := fun p : Fin n × (Blade n a × Fin b) × (Blade n (a+1) × Fin b) =>
    contract a p.1 p.2.1.1 p.2.2.1 * (1 : Matrix (Fin b) (Fin b) ℂ) p.2.1.2 p.2.2.2
  refine ⟨Function.extend idx f 0,?_⟩
  ext ⟨⟨j,l⟩,r⟩ ⟨⟨h,k⟩,s⟩
  simp only [flat,of_apply,kronecker_apply,square,submatrix_apply,Equiv.prodComm_apply,
    Equiv.refl_apply,transfer,Matrix.sum_apply,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [kroneckerMap_apply,mul_assoc]
  exact congrArg (create a i l h * ·) (hi.extend_apply f 0 (i,(j,r),(k,s)))

include P in
theorem equation {r : ℕ} (full : (transfer n a a).rank = n.choose a * n.choose (a+1))
    (hr : r * (n-1).choose a < n.choose a * n.choose (a+1) * b) :
    ∃ F : Poly (cube d), F ≠ 0 ∧ Equation (cube d) r (n.choose a * n.choose (a+1) * b) F := by
  have hc : Fintype.card (Rows n a b) = n.choose a * n.choose (a+1) * b := by
    simp [Rows]
  refine ⟨P.universal.det,?_,?_,?_⟩
  · obtain ⟨T,ht⟩ := P.specialized
    have hn : (square n a).det ≠ 0 := by
      apply isUnit_iff_ne_zero.mp
      apply ((square n a).isUnit_iff_isUnit_det).mp
      apply mulVec_surjective_iff_isUnit.mp
      apply mulVec_surjective_iff_rank_eq_card.mpr
      rw [square,rank_submatrix,full,Fintype.card_prod,blade_card,blade_card]
    intro he
    have eq := P.eval_det T
    rw [he,map_zero,ht,det_kronecker,det_one,one_pow,mul_one] at eq
    exact (pow_ne_zero _ hn) eq.symm
  · rw [← hc]
    apply det_homogeneous
    intro i j
    rw [universal,of_apply]
    apply IsHomogeneous.sum
    intro k _
    exact (isHomogeneous_X ℂ _).C_mul _
  · rw [closure_iff]
    intro z v
    dsimp only
    rw [P.eval_det]
    by_contra hn
    have h := P.secant_rank z v
    rw [rank_of_det_ne_zero hn,hc] at h
    exact hr.not_ge h
end Packing
end Koszul
end SecantThreshold
