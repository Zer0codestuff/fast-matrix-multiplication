module

public import BinaryMatroid.Parameters
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The first Reed-Solomon case of the pinned verifier. -/
@[expose] public section
noncomputable section
namespace BinaryMatroid.RS4
open Module Submodule

abbrev K := GaloisField 2 2

def points : Fin 4 ≃ K := by
  let := Fintype.ofFinite K
  exact Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, GaloisField.card _ _ (by decide)]
    norm_num)

def mon (j : Fin 4) : Word K 4 := fun i => points i ^ j.val
def lo (i : Fin 2) : Fin 4 := ⟨i.val,by omega⟩
def hi (i : Fin 2) : Fin 4 := ⟨2+i.val,by omega⟩
def D := span K (Set.range (mon ∘ lo))
def C := span K ({1} : Set (Word K 4))
def s := mon 2

theorem independent : LinearIndependent K mon :=
  Matrix.linearIndependent_cols_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr points.injective)

theorem shifted : D.map (LinearMap.mulLeft K s) = span K (Set.range (mon ∘ hi)) := by
  have he : (LinearMap.mulLeft K s) ∘ (mon ∘ lo) = mon ∘ hi := by
    funext j i
    change points i ^ 2 * points i ^ j.val = points i ^ (2+j.val)
    rw [pow_add]
  rw [D,Submodule.map_span,← Set.range_comp,he]

def compiler : Defect K 4 2 where
  C := C
  D := D
  W := D
  s := s
  dim := by
    have h : Function.Injective lo := fun _ _ he => Fin.ext (congrArg (fun x : Fin 4 => x.val) he)
    rw [D,finrank_span_eq_card (independent.comp lo h),Fintype.card_fin]
  product := by
    intro x hx v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_mul_assoc,one_mul]
    exact D.smul_mem a hv
  shiftedDim := by
    have h : Function.Injective hi := by
      intro i j he
      have e : 2+i.val = 2+j.val := congrArg Fin.val he
      exact Fin.ext (by omega)
    rw [shifted,finrank_span_eq_card (independent.comp hi h),Fintype.card_fin]
  separate := by
    rw [shifted,D,Set.range_comp,Set.range_comp]
    apply independent.disjoint_span_image
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    have e : j.val = 2+i.val := congrArg Fin.val hj
    omega

def theta : Basis (Fin 2) Bit K := finBasisOfFinrankEq Bit K
  (GaloisField.finrank 2 (by decide : 2 ≠ 0))

/-- The actual matrix has eight rows and 32 labelled columns.
All four centers and all four translates satisfy the stated ranks. -/
theorem witness :
    Nat.card (Padded K 4 2 0) = 32 ∧ compiler.matrix theta 0 = (fun i j => compiler.rep theta 0 j i) ∧
    ∀ x ∈ C, rk K (fun i => compiler.col i (x i)) = 2 ∧
      rk K (fun i => compiler.col i ((s+x) i)) = 4 ∧
      rankOn (compiler.rep theta 0) (pick 2 0 x) = 4 ∧
      rankOn (compiler.rep theta 0) (pick 2 0 (s+x)) = 8 ∧
      Base (compiler.rep theta 0) (pick 2 0 (s+x)) := by
  refine ⟨?_,rfl,fun x hx => ⟨compiler.center_rank hx,compiler.shift_rank hx,
    compiler.binary_center theta 0 hx,?_,compiler.binary_basis theta 0 hx⟩⟩
  · rw [Defect.ground_size, GaloisField.card _ _ (by decide)]
    norm_num
  · rw [compiler.pick_rank theta 0]
    exact congrArg (2 * ·) (compiler.shift_rank hx)

def selected (x : Word K 4) :=
  (compiler.matrix theta 0).submatrix id (label (h := 2) (p := 0) x)

theorem matrix_ranks :
    (compiler.matrix theta 0).rank = 8 ∧
    ∀ x ∈ C, (selected x).rank = 4 ∧ (selected (s+x)).rank = 8 := by
  have eq (x : Word K 4) :
      (selected x).rank = rankOn (compiler.rep theta 0) (pick 2 0 x) := by
    rw [rankOn,pick,← Set.range_comp]
    rfl
  constructor
  · have hb := compiler.binary_basis theta 0 (compiler.C.zero_mem)
    have ht : span Bit (Set.range (compiler.rep theta 0)) = ⊤ := by
      apply top_unique
      rw [← hb.2]
      exact span_mono (Set.image_subset_range _ _)
    change finrank Bit (span Bit (Set.range (compiler.rep theta 0))) = 8
    rw [ht,finrank_top,finrank_fin_fun]
  · intro x hx
    rw [eq,eq]
    obtain ⟨_,_,h₁,h₂,_⟩ := witness.2.2 x hx
    exact ⟨h₁,h₂⟩

end BinaryMatroid.RS4
