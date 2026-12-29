import SecantThreshold.SkewRank

noncomputable section
namespace SecantThreshold
open Matrix Finset Sum
open scoped Classical ComplexOrder MatrixOrder
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

def extended (X : E → Matrix I I ℂ) (b : Matrix I I ℂ) :
    E ⊕ I → Matrix (I ⊕ I) (I ⊕ I) ℂ
  | inl e => fromBlocks (X e) 0 0 0
  | inr j =>
    let B : Matrix I I ℂ := Matrix.of fun i k => if k = j then b i j else 0
    fromBlocks 0 B (-Bᵀ) 0

omit [Fintype I] [Fintype E] in
theorem extended_skew (X : E → Matrix I I ℂ) (b : Matrix I I ℂ) (hx : ∀ e, (X e)ᵀ = -X e) :
    ∀ e, (extended X b e)ᵀ = -extended X b e := by
  rintro (e|j) <;> simp [extended, fromBlocks_transpose, fromBlocks_neg,hx]
  rfl

def ordinary (X : E → Matrix I I ℂ) (b : Matrix I I ℂ) := density X + b * bᴴ

set_option maxHeartbeats 600000 in
theorem extended_density (X : E → Matrix I I ℂ) (b : Matrix I I ℂ) :
    density (extended X b) = fromBlocks (ordinary X b) 0 0
      (diagonal (fun i => (bᴴ * b) i i)) := by
  ext i j
  cases i <;> cases j <;>
    simp [ordinary,density,Matrix.sum_apply,Matrix.mul_apply,extended,Fintype.sum_sum_type,
      ite_mul,mul_ite,Function.swap,diagonal_apply, mul_comm]
  split <;> simp_all [eq_comm]

private theorem block_pos (A B : Matrix I I ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  let L : Matrix (I ⊕ I) I ℂ := Matrix.of fun i j => i.elim (fun k => if k = j then 1 else 0) (fun _ => 0)
  let R : Matrix (I ⊕ I) I ℂ := Matrix.of fun i j => L i.swap j
  have eq : fromBlocks A 0 0 B = L * A * Lᴴ + R * B * Rᴴ := by
    ext i j
    cases i <;> cases j <;> simp [L,R,Matrix.mul_apply,ite_mul,mul_ite,star_ite]
  rw [eq]
  exact (ha.mul_mul_conjTranspose_same _).add (hb.mul_mul_conjTranspose_same _)

/-- The auxiliary diagonal is bounded by the same m as the ordinary corner. -/
theorem extended_cap (X : E → Matrix I I ℂ) (b : Matrix I I ℂ) (m : ℝ)
    (hb : bᴴ = b) (h : ordinary X b ≤ (m : ℂ) • (1 : Matrix I I ℂ)) :
    density (extended X b) ≤ (m : ℂ) • (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) := by
  have pos : 0 ≤ density X := sum_nonneg fun e _ => (posSemidef_self_mul_conjTranspose _).nonneg
  have cap : bᴴ * b ≤ (m : ℂ) • (1 : Matrix I I ℂ) := by
    apply le_trans _ h
    unfold ordinary
    rw [hb]
    exact le_add_of_nonneg_left pos
  rw [Matrix.le_iff,extended_density]
  have e : (m : ℂ) • (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) -
      fromBlocks (ordinary X b) 0 0 (diagonal fun i => (bᴴ * b) i i) =
      fromBlocks ((m : ℂ) • (1 : Matrix I I ℂ) - ordinary X b) 0 0
        (diagonal fun i => (m : ℂ) - (bᴴ * b) i i) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply,diagonal_apply]
    split <;> simp_all
  rw [e]
  apply block_pos _ _ (Matrix.le_iff.mp h)
  apply PosSemidef.diagonal
  intro i
  simpa using (Matrix.le_iff.mp cap).diag_nonneg (i := i)

/-- The squared mixed Pfaffian in ordinary coordinates, via its bordered determinant.
The column set indexes the single vectors. -/
def mixedSquare (A b : Matrix I I ℂ) (s t : Finset I) : ℂ :=
  let B := b.submatrix (fun i : s => i.val) (fun j : t => j.val)
  (fromBlocks (principal A s) B (-Bᵀ) 0).det

private def coordEquiv (J : Finset (I ⊕ I)) : (↥J.toLeft ⊕ ↥J.toRight) ≃ ↥J where
  toFun := Sum.elim (fun i => ⟨inl i.val, mem_toLeft.mp i.property⟩)
    (fun i => ⟨inr i.val, mem_toRight.mp i.property⟩)
  invFun x := match x with
    | ⟨inl i,h⟩ => inl ⟨i,mem_toLeft.mpr h⟩
    | ⟨inr i,h⟩ => inr ⟨i,mem_toRight.mpr h⟩
  left_inv := by rintro (⟨i,h⟩|⟨i,h⟩) <;> rfl
  right_inv := by rintro ⟨i|i,h⟩ <;> rfl

set_option maxHeartbeats 600000 in
theorem remove_aux (X : E → Matrix I I ℂ) (b : Matrix I I ℂ) (z : E ⊕ I → ℂ)
    (J : Finset (I ⊕ I)) (hn : (principal (pencil (extended X b) z) J).det ≠ 0)
    (he : Even J.card) :
    mixedSquare (pencil X (z ∘ inl)) b J.toLeft J.toRight ≠ 0 ∧
      ∃ k : ℕ, 2*k + J.toRight.card = J.toLeft.card := by
  let B := b.submatrix (fun i : J.toLeft => i.val) (fun j : J.toRight => j.val)
  let A := principal (pencil X (z ∘ inl)) J.toLeft
  let M := fromBlocks A B (-Bᵀ) 0
  let D := Matrix.diagonal (Sum.elim (fun _ : J.toLeft => (1 : ℂ))
    (fun j : J.toRight => z (inr j)))
  have eq : (principal (pencil (extended X b) z) J).submatrix (coordEquiv J) (coordEquiv J) =
      D * M * D := by
    ext i j
    cases i <;> cases j <;>
      simp [coordEquiv,principal,pencil,extended,Fintype.sum_sum_type,Matrix.sum_apply,
        D,M,A,B,mul_diagonal,diagonal_mul,ite_mul,mul_comm]
  rw [← det_submatrix_equiv_self (coordEquiv J),eq,det_mul,det_mul] at hn
  have ne : M.det ≠ 0 := by intro h; simp [h] at hn
  refine ⟨ne,?_⟩
  have inj := mulVec_injective_iff_isUnit.mpr ((M.isUnit_iff_isUnit_det).mpr
    (isUnit_iff_ne_zero.mpr ne))
  have bi : Function.Injective B.mulVec := by
    intro x y h
    have ev := @inj (Sum.elim (fun _ => 0) x) (Sum.elim (fun _ => 0) y)
    have ee := ev (by
      simp only [M,fromBlocks_mulVec]
      have h1 : (Sum.elim (fun _ : J.toLeft => (0 : ℂ)) x ∘ inr) = x := rfl
      have h2 : (Sum.elim (fun _ : J.toLeft => (0 : ℂ)) y ∘ inr) = y := rfl
      simp [h1,h2,h, Function.comp_def])
    exact funext fun j => congrFun ee (inr j)
  have hc := (mulVec_injective_iff.mp bi).fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe,Fintype.card_coe] at hc
  obtain ⟨k,hk⟩ := he
  rw [← card_toLeft_add_card_toRight (u := J)] at hk
  exact ⟨k - J.toRight.card, by omega⟩
end SecantThreshold
