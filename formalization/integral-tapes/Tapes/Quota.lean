module
public import Tapes.Small

/-! Ranks of individual contributions and the two boundary edges of an adjacent cut. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

abbrev Slice (K : Type) := Bit → Sq K
abbrev Plane (K : Type) := Matrix (Bit × Bit) (Bit × Bit) K
def ThinL (a : Slice K) := ∃ v : Row K, ∃ f : Bit → Row K, ∀ i, a i = vecMulVec v (f i)
def ThinR (a : Slice K) := ∃ v : Row K, ∃ f : Bit → Row K, ∀ i, a i = vecMulVec (f i) v
def view (a b c d : Slice K) : Plane K :=
  Matrix.of fun i j => loop (a i.1) (b i.2) (c j.1) (d j.2)
def cost (a b c d : Slice K) := (view a b c d).rank

theorem rankAdd {I J : Type} [Fintype I] [Fintype J] (P Q : Matrix I J K) :
    (P+Q).rank ≤ P.rank + Q.rank := by
  rw [← finrank_range_mulVecLin (P + Q), ← finrank_range_mulVecLin P,
    ← finrank_range_mulVecLin Q, mulVecLin_add P Q]
  exact (Submodule.finrank_mono (LinearMap.range_add_le P.mulVecLin Q.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank P.mulVecLin.range Q.mulVecLin.range)

theorem rankSum {I J : Type} [Fintype I] [Fintype J] (M : T → Matrix I J K) (u : Finset T) :
    (∑ t ∈ u, M t).rank ≤ ∑ t ∈ u, (M t).rank := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (rankAdd _ _).trans (Nat.add_le_add_left ih _)

theorem need [Fintype T] (w : Works A B C D) {a b c d : Form K V}
    (hn : tally A B C D a b c d ≠ 0) :
    4 ≤ ∑ t, cost (A.run t a) (B.run t b) (C.run t c) (D.run t d) := by
  let M := fun t => view (A.run t a) (B.run t b) (C.run t c) (D.run t d)
  have he : ∑ t, M t = tally A B C D a b c d • (1 : Plane K) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [M,view,of_apply,w a b c d i j k l,pulse,Prod.mk.injEq,smul_eq_mul,mul_ite,
      mul_zero,mul_one]
  have h := rankSum M univ
  rw [he,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hn),rank_one] at h
  exact h

variable {a b c d : Slice K}
theorem cost_left (ha : ThinL a) : cost a b c d ≤ 2 := by
  obtain ⟨v,f,h⟩ := ha
  let X : Matrix (Bit × Bit) Bit K := Matrix.of fun i j => (f i.1 ᵥ* b i.2) j
  let Y : Matrix Bit (Bit × Bit) K := Matrix.of fun j i => ((c i.1 * d i.2) *ᵥ v) j
  have he : view a b c d = X * Y := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change loop (a i) (b j) (c k) (d l) = _
    rw [loop, h, vecMulVec_mul, mul_assoc, vecMulVec_mul, trace_vecMulVec,
      dotProduct_comm, ← dotProduct_mulVec]
    rfl
  unfold cost
  rw [he]
  exact (rank_mul_le_left X Y).trans (rank_le_card_width X)

theorem cost_right (hb : ThinR b) : cost a b c d ≤ 2 := by
  obtain ⟨v,f,h⟩ := hb
  let X : Matrix (Bit × Bit) Bit K := Matrix.of fun i j => (a i.1 *ᵥ f i.2) j
  let Y : Matrix Bit (Bit × Bit) K := Matrix.of fun j i => (v ᵥ* (c i.1 * d i.2)) j
  have he : view a b c d = X * Y := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change loop (a i) (b j) (c k) (d l) = _
    rw [loop, h, mul_vecMulVec, mul_assoc, vecMulVec_mul, trace_vecMulVec]
    rfl
  unfold cost
  rw [he]
  exact (rank_mul_le_left X Y).trans (rank_le_card_width X)

theorem cost_both (ha : ThinL a) (hb : ThinR b) : cost a b c d ≤ 1 := by
  obtain ⟨v,f,h⟩ := ha
  obtain ⟨w,g,h'⟩ := hb
  let x := fun i : Bit × Bit => f i.1 ⬝ᵥ g i.2
  let y := fun i : Bit × Bit => v ⬝ᵥ (w ᵥ* (c i.1 * d i.2))
  have he : view a b c d = vecMulVec x y := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change loop (a i) (b j) (c k) (d l) = _
    rw [loop,h,h',vecMulVec_mul_vecMulVec,mul_assoc,vecMulVec_mul,trace_vecMulVec,
      smul_vecMul,dotProduct_smul]
    rfl
  unfold cost
  rw [he]
  exact rank_vecMulVec_le x y

theorem cost_opposite (ha : ThinL a) (hc : ThinL c) : cost a b c d ≤ 1 := by
  obtain ⟨v,f,h⟩ := ha
  obtain ⟨w,g,h'⟩ := hc
  let x := fun i : Bit × Bit => (f i.1 ᵥ* b i.2) ⬝ᵥ w
  let y := fun i : Bit × Bit => v ⬝ᵥ (g i.1 ᵥ* d i.2)
  have he : view a b c d = vecMulVec x y := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change loop (a i) (b j) (c k) (d l) = _
    rw [loop,h,h',vecMulVec_mul,vecMulVec_mul_vecMulVec,vecMulVec_mul,
      trace_vecMulVec,smul_vecMul,dotProduct_smul]
    rfl
  unfold cost
  rw [he]
  exact rank_vecMulVec_le x y

theorem cost_zero_left (h : ∀ i, a i = 0) : cost a b c d = 0 := by
  have he : view a b c d = 0 := by ext; simp [view,loop,h]
  rw [cost,he,rank_zero]
theorem cost_zero_right (h : ∀ i, b i = 0) : cost a b c d = 0 := by
  have he : view a b c d = 0 := by ext; simp [view,loop,h]
  rw [cost,he,rank_zero]

end Tapes.Cycle
