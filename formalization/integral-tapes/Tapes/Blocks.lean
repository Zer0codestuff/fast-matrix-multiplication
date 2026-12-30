module
public import Tapes.Fixed
public import Tapes.Exterior

/-! Reduction of matrix computations and repeated binary blocks. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {U : Type} {n : ℕ}

def Drops (O : ValuationSubring L) (A : Matrix I J L) (B : Matrix I J (Red O)) :=
  ∀ i j, Falls O (A i j) (B i j)

namespace Drops
variable {A C : Matrix I J L} {B D : Matrix I J (Red O)}

theorem add (h : Drops O A B) (k : Drops O C D) : Drops O (A+C) (B+D) :=
  fun i j => (h i j).add (k i j)
theorem neg (h : Drops O A B) : Drops O (-A) (-B) := fun i j => (h i j).neg
theorem sub (h : Drops O A B) (k : Drops O C D) : Drops O (A-C) (B-D) :=
  fun i j => (h i j).sub (k i j)
theorem transpose (h : Drops O A B) : Drops O Aᵀ Bᵀ := fun i j => h j i
theorem col (h : Drops O A B) (j : J) : Links O (A.col j) (B.col j) := fun i => h i j
theorem smul {x : L} {a : Red O} (h : Drops O A B) (e : Falls O x a) :
    Drops O (x • A) (a • B) := fun i j => e.mul (h i j)
theorem mul [Fintype J] {P : Matrix J U L} {Q : Matrix J U (Red O)}
    (h : Drops O A B) (k : Drops O P Q) : Drops O (A*P) (B*Q) :=
  fun i j => Falls.sum _ fun r _ => (h i r).mul (k r j)
theorem mulVec [Fintype J] {x : J → L} {v : J → Red O} (h : Drops O A B) (e : Links O x v) :
    Links O (A *ᵥ x) (B *ᵥ v) := fun i => Falls.sum _ fun j _ => (h i j).mul (e j)
theorem sum (s : Finset U) {f : U → Matrix I J L} {g : U → Matrix I J (Red O)}
    (h : ∀ x ∈ s, Drops O (f x) (g x)) : Drops O (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  intro i j
  rw [Matrix.sum_apply,Matrix.sum_apply]
  exact Falls.sum _ fun x hx => h x hx i j

variable [DecidableEq I] {M N : Matrix I I L} {P Q : Matrix I I (Red O)}
theorem one : Drops O (1 : Matrix I I L) 1 := by
  intro i j
  rw [Matrix.one_apply,Matrix.one_apply]
  split <;> first | exact Falls.one | exact Falls.zero

variable [Fintype I]

omit [DecidableEq I] in
theorem bracket (h : Drops O M P) (k : Drops O N Q) :
    Drops O (Rect.bracket M N) (Rect.bracket P Q) := (h.mul k).sub (k.mul h)
theorem unit (h : Drops O M P) (hu : IsUnit P.det) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr ((Falls.det h).ne hu.ne_zero)
theorem inv (h : Drops O M P) (hu : IsUnit P.det) : Drops O M⁻¹ P⁻¹ := by
  have he : Drops O M.adjugate P.adjugate := by
    unfold Drops Falls at h
    choose D hd hr using h
    let A := Matrix.of D
    have e : O.subtype.mapMatrix A = M := ext hd
    have f : (residue O).mapMatrix A = P := ext hr
    rw [← e,← f,← RingHom.map_adjugate,← RingHom.map_adjugate]
    exact fun i j => Falls.fixed (A.adjugate i j)
  rw [Matrix.inv_def,Matrix.inv_def,Ring.inverse_eq_inv,Ring.inverse_eq_inv]
  exact he.smul ((Falls.det h).inv hu.ne_zero)

theorem inverse {Q : Matrix I I (Red O)} (h : Drops O M P) (e : P*Q = 1) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ Drops O M⁻¹ Q := by
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr (by
    have H : P.det*Q.det = 1 := by rw [← det_mul,e,det_one]
    exact left_ne_zero_of_mul (H ▸ one_ne_zero : P.det*Q.det ≠ 0))
  exact ⟨mul_nonsing_inv _ (h.unit hP),nonsing_inv_mul _ (h.unit hP),
    inv_eq_right_inv e ▸ h.inv hP⟩
end Drops

abbrev PairMat (R : Type) := Matrix Bit Bit R
abbrev Panel (R : Type) (n : ℕ) := Matrix (Lane n) (Lane n) R
variable {R : Type} [CommRing R]

def tile (n : ℕ) (A : PairMat R) : Panel R n :=
  Matrix.of fun i j => if i.2 = j.2 then A i.1 j.1 else 0
theorem tile_mul (A B : PairMat R) :
    tile n A * tile n B = tile n (A*B) := by
  ext ⟨i,h⟩ ⟨j,l⟩
  simp only [Matrix.mul_apply,tile,Matrix.of_apply,Fintype.sum_prod_type,ite_mul,zero_mul,
    sum_ite_eq', mem_univ,ite_true,mul_ite,mul_zero, sum_ite_irrel, sum_const_zero]
theorem tile_add (A B : PairMat R) : tile n A + tile n B = tile n (A+B) := by
  ext i j; simp [tile,ite_add_ite]
theorem tile_sub (A B : PairMat R) : tile n A - tile n B = tile n (A-B) := by
  ext i j; simp [tile,ite_sub_ite]
theorem tile_smul (x : R) (A : PairMat R) : x • tile n A = tile n (x • A) := by
  ext i j; simp [tile,mul_ite]
theorem tile_one : tile n (1 : PairMat R) = 1 := by
  ext ⟨i,h⟩ ⟨j,l⟩
  simp [tile,Matrix.one_apply,← ite_and,and_comm]
theorem tile_transpose (A : PairMat R) : (tile n A)ᵀ = tile n Aᵀ := by
  ext i j; simp [tile,eq_comm]
theorem Drops.tile {A : PairMat L} {B : PairMat (Red O)} (h : Drops O A B) (n : ℕ) :
    Drops O (Rect.tile n A) (Rect.tile n B) := by
  intro i j
  simp only [Rect.tile,Matrix.of_apply]
  split <;> first | exact h _ _ | exact Falls.zero

def wing (l : Fin n) (v : Bit → R) : Lane n → R := fun i => if i.2 = l then v i.1 else 0
theorem tile_wing (l : Fin n) (v : Bit → R) (M : PairMat R) :
    tile n M *ᵥ wing l v = wing l (M *ᵥ v) := by
  ext ⟨i,h⟩
  simp only [tile,wing,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.of_apply,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,mul_ite,mul_zero,sum_ite_irrel,sum_const_zero]
theorem tile_col (i : Lane n) (M : PairMat R) :
    (tile n M).col i = wing i.2 (M.col i.1) := rfl
theorem wing_smul (h : Fin n) (a : R) (v : Bit → R) :
    a • wing h v = wing h (a • v) := by ext i; simp [wing,mul_ite]
theorem wing_add (h : Fin n) (v u : Bit → R) :
    wing h v + wing h u = wing h (v+u) := by ext i; simp [wing,ite_add_ite]

end Tapes.Rect
