import SecantCubic.DivisionAlgebra
import Mathlib.Combinatorics.Hall.Basic

noncomputable section

namespace SecantCubic

open Finset Matrix Module MvPolynomial
open scoped Kronecker Classical

section FullSubstitutionCore

variable {h l : ℕ}

/-- Matrix-space image of a subspace `U ⊆ ℂ^h` under `A : Fin l -> Matrix (Fin h) (Fin h) ℂ`. -/
def matImage (A : Fin l → Matrix (Fin h) (Fin h) ℂ) (U : Submodule ℂ (Fin h → ℂ)) :
    Submodule ℂ (Fin h → ℂ) :=
  ⨆ j : Fin l, U.map (A j).mulVecLin

/-- Non-shrinking condition (`u(A) = h`): every subspace `U ⊆ ℂ^h` has `dim U <= dim (A U)`. -/
def NoShrunkSubspace (A : Fin l → Matrix (Fin h) (Fin h) ℂ) : Prop :=
  ∀ U : Submodule ℂ (Fin h → ℂ), finrank ℂ U ≤ finrank ℂ (matImage A U)

/-- Subspace of `ℂ^h ⊗ ℂ^t` corresponding to `V ⊗ ℂ^t`: all vectors `w : Fin h × Fin t -> ℂ`
whose `t` slice columns `i ↦ w (i, a)` all lie in `V`. -/
def tensorSubspace (t : ℕ) (V : Submodule ℂ (Fin h → ℂ)) : Submodule ℂ (Fin h × Fin t → ℂ) where
  carrier := { w | ∀ a : Fin t, (fun i => w (i, a)) ∈ V }
  add_mem' := fun h1 h2 a => V.add_mem (h1 a) (h2 a)
  zero_mem' := fun _ => V.zero_mem
  smul_mem' := fun c _ hw a => V.smul_mem c (hw a)

private def sliceLinear {t : ℕ} (a : Fin t) : (Fin h × Fin t → ℂ) →ₗ[ℂ] (Fin h → ℂ) where
  toFun w i := w (i, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First-factor projection span `Ũ ⊆ ℂ^h` of a subspace `U ⊆ ℂ^h ⊗ ℂ^t`. -/
def projFirst (t : ℕ) (U : Submodule ℂ (Fin h × Fin t → ℂ)) : Submodule ℂ (Fin h → ℂ) :=
  ⨆ a : Fin t, U.map (sliceLinear a)

private theorem le_tensorSubspace_projFirst (t : ℕ) (U : Submodule ℂ (Fin h × Fin t → ℂ)) :
    U ≤ tensorSubspace t (projFirst t U) := by
  intro w hw a
  unfold projFirst
  exact (le_iSup (fun b => U.map (sliceLinear b)) a) ⟨w, hw, rfl⟩

private theorem finrank_tensorSubspace (t : ℕ) (V : Submodule ℂ (Fin h → ℂ)) :
    finrank ℂ (tensorSubspace t V) = t * finrank ℂ V := by
  let e : tensorSubspace t V ≃ₗ[ℂ] (Fin t → V) :=
    { toFun := fun w a => ⟨fun i => w.1 (i, a), w.2 a⟩
      invFun := fun f => ⟨fun p => (f p.2).1 p.1, fun a => (f a).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨w, _⟩ => by ext ⟨i, a⟩; rfl
      right_inv := fun f => by ext a i; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The expanded matrix space contains all slices of the image of the projected space. -/
private theorem tensor_le_blowup (A : Fin l → Matrix (Fin h) (Fin h) ℂ) (t : ℕ)
    (U : Submodule ℂ (Fin h × Fin t → ℂ)) :
    tensorSubspace t (matImage A (projFirst t U)) ≤
    (⨆ (j : Fin l) (a : Fin t) (b : Fin t),
      U.map (A j ⊗ₖ Matrix.single a b (1 : ℂ)).mulVecLin) := by
  intro y hy
  have hdecomp : y = ∑ a : Fin t, fun p : Fin h × Fin t => if p.2 = a then y (p.1, a) else 0 := by
    ext ⟨i, c⟩
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro a _ ha; simp [ha.symm]
    · intro hm; exact (hm (mem_univ _)).elim
  rw [hdecomp]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hya : (fun i => y (i, a)) ∈ matImage A (projFirst t U) := hy a
  -- Define the slice insertion map `ins a : (Fin h -> ℂ) →ₗ[ℂ] (Fin h × Fin t -> ℂ)`
  let ins (a : Fin t) : (Fin h → ℂ) →ₗ[ℂ] (Fin h × Fin t → ℂ) :=
    { toFun := fun v p => if p.2 = a then v p.1 else 0
      map_add' := fun v₁ v₂ => by funext ⟨i, c⟩; by_cases h : c = a <;> simp [h]
      map_smul' := fun r v => by funext ⟨i, c⟩; by_cases h : c = a <;> simp [h] }
  change ins a (fun i => y (i, a)) ∈ _
  have hsub : (matImage A (projFirst t U)).map (ins a) ≤
      ⨆ (j : Fin l) (a' : Fin t) (b : Fin t),
        U.map (A j ⊗ₖ Matrix.single a' b (1 : ℂ)).mulVecLin := by
    unfold matImage projFirst
    rw [Submodule.map_iSup]
    refine iSup_le fun j => ?_
    rw [Submodule.map_iSup, Submodule.map_iSup]
    refine iSup_le fun b => ?_
    rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b ?_))
    refine ⟨w, hw, ?_⟩
    funext ⟨i, c⟩
    simp only [mulVecLin_apply, mulVec, dotProduct, kronecker_apply, Matrix.single, of_apply,
      Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk, ins, sliceLinear]
    by_cases hca : c = a
    · subst hca
      rw [ite_eq_left rfl]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro d _ hdb; simp [hdb.symm]
      · intro hm; exact (hm (mem_univ _)).elim
    · rw [ite_eq_right hca]
      refine sum_eq_zero fun k _ => sum_eq_zero fun d _ => ?_
      simp [Ne.symm hca]
  exact hsub ⟨fun i => y (i, a), hya, rfl⟩

theorem noShrunk_blowup (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (hns : NoShrunkSubspace A) (t : ℕ) (U : Submodule ℂ (Fin h × Fin t → ℂ)) :
    finrank ℂ U ≤ finrank ℂ ↥(⨆ (j : Fin l) (a : Fin t) (b : Fin t),
      U.map (A j ⊗ₖ Matrix.single a b (1 : ℂ)).mulVecLin) := by
  refine (Submodule.finrank_mono (le_tensorSubspace_projFirst t U)).trans ?_
  refine le_trans ?_ (Submodule.finrank_mono (tensor_le_blowup A t U))
  rw [finrank_tensorSubspace, finrank_tensorSubspace]
  exact Nat.mul_le_mul_left _ (hns _)

/-- A block lower-triangular matrix of size `N` over `A ⊗ M_t(ℂ)` with diagonal blocks equal to `B`. -/
structure LowerTriBlowup (A : Fin l → Matrix (Fin h) (Fin h) ℂ) (t : ℕ)
    (B : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ) where
  N : ℕ
  hN : 1 ≤ N
  Z : Fin l → Matrix (Fin N × Fin t) (Fin N × Fin t) ℂ
  hdiag : ∀ p : Fin N,
    (∑ j : Fin l, A j ⊗ₖ (Matrix.of fun a b => Z j (p, a) (p, b))) = B
  hupper : ∀ (p q : Fin N), p.val < q.val → ∀ j a b, Z j (p, a) (q, b) = 0

/-- Evaluate the `(N * t)`-block matrix represented by `L : LowerTriBlowup A t B`. -/
def LowerTriBlowup.mat {A : Fin l → Matrix (Fin h) (Fin h) ℂ} {t : ℕ}
    {B : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ} (L : LowerTriBlowup A t B) :
    Matrix (Fin L.N × (Fin h × Fin t)) (Fin L.N × (Fin h × Fin t)) ℂ :=
  Matrix.of fun ⟨p, i, a⟩ ⟨q, k, b⟩ =>
    ∑ j : Fin l, A j i k * L.Z j (p, a) (q, b)

/-- Block-lower-triangular rank lower bound: `L.mat.rank >= L.N * B.rank`! -/
theorem LowerTriBlowup.rank_ge {A : Fin l → Matrix (Fin h) (Fin h) ℂ} {t : ℕ}
    {B : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ} (L : LowerTriBlowup A t B) :
    L.N * B.rank ≤ L.mat.rank := by
  obtain ⟨rB, cB, hdetB⟩ := SecantThreshold.rank_minor B
  let rows : Fin L.N × Fin B.rank → Fin L.N × (Fin h × Fin t) := fun ⟨p, i⟩ => (p, rB i)
  let cols : Fin L.N × Fin B.rank → Fin L.N × (Fin h × Fin t) := fun ⟨p, i⟩ => (p, cB i)
  let M := L.mat.submatrix rows cols
  -- Prove `M.mulVec` is injective by induction on block index `p = 0, 1, ..., L.N - 1`!
  have hMinj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hzero : ∀ k : ℕ, ∀ p : Fin L.N, p.val < k → ∀ i : Fin B.rank, x (p, i) = 0 := by
      intro k
      induction k with
      | zero => intro p hp; omega
      | succ k ih =>
        intro p hp
        have hslice : (B.submatrix rB cB) *ᵥ (fun i => x (p, i)) = 0 := by
          funext i
          have hrow := congrFun (LinearMap.mem_ker.mp hx) (p, i)
          simp only [mulVecLin_apply, mulVec, dotProduct, M, submatrix_apply, rows, cols,
            Fintype.sum_prod_type] at hrow ⊢
          rw [Finset.sum_eq_single p] at hrow
          · -- Diagonal block `(p, p)` equals `B.submatrix rB cB`!
            have hdp : ∀ m : Fin B.rank, L.mat (p, rB i) (p, cB m) = B (rB i) (cB m) := fun m => by
              have h := congrArg (fun X : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ => X (rB i) (cB m))
                (L.hdiag p)
              simpa [LowerTriBlowup.mat, Matrix.sum_apply, kronecker_apply] using h
            simpa [hdp] using hrow
          · intro q _ hqp
            by_cases hlt : p.val < q.val
            · refine sum_eq_zero fun m _ => ?_
              have h0 : L.mat (p, rB i) (q, cB m) = 0 := by
                simp only [LowerTriBlowup.mat, of_apply]
                exact sum_eq_zero fun j _ => by rw [L.hupper p q hlt j, mul_zero]
              rw [h0, zero_mul]
            · have hqlt : q.val < k := by
                have : q.val ≠ p.val := fun h => hqp (Fin.ext h)
                omega
              refine sum_eq_zero fun m _ => by rw [ih q hqlt m, mul_zero]
          · intro hm; exact (hm (mem_univ _)).elim
        have hB_inj := mulVec_injective_iff_isUnit.mpr
          (((B.submatrix rB cB).isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hdetB))
        exact congrFun (hB_inj (hslice.trans (Matrix.mulVec_zero _).symm))
    funext ⟨p, i⟩
    exact hzero L.N p p.isLt i
  have hMrk : M.rank = L.N * B.rank := by
    have hd := (isUnit_iff_isUnit_det M).mp (mulVec_injective_iff_isUnit.mp hMinj)
    simpa using rank_of_det_ne_zero (isUnit_iff_ne_zero.mp hd)
  rw [← hMrk]
  exact rank_submatrix_le_of_finite_width _ _ _

/-- Block 0 of `L.mat *ᵥ u` ALWAYS lies in `B.mulVecLin.range` (because `L` is lower triangular
with diagonal `B`)! -/
theorem LowerTriBlowup.first_block_mem_range {A : Fin l → Matrix (Fin h) (Fin h) ℂ} {t : ℕ}
    {B : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ} (L : LowerTriBlowup A t B)
    (u : Fin L.N × (Fin h × Fin t) → ℂ) :
    (fun s => (L.mat *ᵥ u) (⟨0, L.hN⟩, s)) ∈ B.mulVecLin.range := by
  refine ⟨fun s => u (⟨0, L.hN⟩, s), ?_⟩
  funext ⟨i, a⟩
  simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single (⟨0, L.hN⟩ : Fin L.N)]
  · have hdp : ∀ (k : Fin h) (b : Fin t), L.mat (⟨0, L.hN⟩, i, a) (⟨0, L.hN⟩, k, b) = B (i, a) (k, b) := by
      intro k b
      have h := congrArg (fun X : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ => X (i, a) (k, b))
        (L.hdiag ⟨0, L.hN⟩)
      simpa [LowerTriBlowup.mat, Matrix.sum_apply, kronecker_apply] using h
    simp [hdp]
  · intro q _ hq0
    have hlt : (⟨0, L.hN⟩ : Fin L.N).val < q.val := by
      have : q.val ≠ 0 := fun h => hq0 (Fin.ext h)
      exact Nat.pos_of_ne_zero this
    refine sum_eq_zero fun k _ => sum_eq_zero fun b _ => ?_
    have h0 : L.mat (⟨0, L.hN⟩, i, a) (q, k, b) = 0 := by
      simp only [LowerTriBlowup.mat, of_apply]
      exact sum_eq_zero fun j _ => by rw [L.hupper _ _ hlt j, mul_zero]
    rw [h0, zero_mul]
  · intro hm; exact (hm (mem_univ _)).elim

end FullSubstitutionCore

end SecantCubic
