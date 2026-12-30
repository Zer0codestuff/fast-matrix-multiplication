import SecantCubic.Format
import SecantCubic.PencilRank

/-!
# Comparing compression optima across cubic formats

The same finite family may be viewed as an ordinary, mixed or Waring
pencil by merging colors. For three distinct colors the definition is
equivalent to the subspace definition in the endpoint theorem.
-/

noncomputable section

namespace SecantCubic

open Matrix Finset Module SecantThreshold
open scoped Classical ComplexOrder MatrixOrder


/-- Two row colors and the color of a generator have the required multiplicities. -/
def ColorTriple (κ : CubicFormat) (d x y : κ.Color) : Prop :=
  ∀ e : κ.Color, (if e = x then 1 else 0) + (if e = y then 1 else 0) +
    (if e = d then 1 else 0) = κ.mult e

instance (κ : CubicFormat) (d x y : κ.Color) : Decidable (ColorTriple κ d x y) :=
  Fintype.decidableForallFintype

section AdmissibleSkewPencils

/-- Admissible color-supported skew pencil for a cubic format `kappa` (Theorem B). -/
structure AdmissibleSkewPencil (κ : CubicFormat) where
  n : ℕ
  l : ℕ
  color : Fin n → κ.Color
  genColor : Fin l → κ.Color
  S : Fin l → Matrix (Fin n) (Fin n) ℂ
  skew : ∀ j, (S j)ᵀ = -S j
  supported : ∀ j r s, S j r s ≠ 0 → ColorTriple κ (genColor j) (color r) (color s)

/-- Upper bound `compRank P.S ≤ 4a - min(a, 2)` for any skew pencil of max rank `≤ 2a`. -/
theorem compRank_le_budget_bound {I E : Type} [Fintype I] [Fintype E]
    (S : E → Matrix I I ℂ) {a : ℕ} (hr : maxRank S ≤ 2 * a) :
    compRank S ≤ 4 * a - min a 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : maxRank S = 0 := by omega
    rw [(maxRank_eq_zero_iff S).mp h0, compRank_zero]
    simp
  · by_cases hS0 : maxRank S = 0
    · rw [(maxRank_eq_zero_iff S).mp hS0, compRank_zero]; exact Nat.zero_le _
    · by_cases ha1 : a = 1
      · subst ha1
        have h := compRank_le_two_mul_sub_one (maxRank S) S rfl (by omega)
        omega
      · have ha2 : 2 ≤ a := by omega
        by_cases hr3 : maxRank S < 3
        · have h := compRank_le_two_mul_sub_one (maxRank S) S rfl (by omega)
          omega
        · have h := compRank_le_two_mul_sub_two (maxRank S) S rfl (by omega)
          omega

/-- Exact asymptotic constant `H_kappa(a)` (Eq. 2 of Theorem B): maximum `u(S)` over admissible
color-supported skew pencils of maximum ordinary rank at most `2a`. -/
def H_kappa (κ : CubicFormat) (a : ℕ) : ℕ :=
  Nat.findGreatest
    (fun h => ∃ P : AdmissibleSkewPencil κ, maxRank P.S ≤ 2 * a ∧ compRank P.S = h)
    (4 * a)

theorem compRank_le_H_kappa {κ : CubicFormat} {a : ℕ} (P : AdmissibleSkewPencil κ)
    (hr : maxRank P.S ≤ 2 * a) : compRank P.S ≤ H_kappa κ a :=
  Nat.le_findGreatest
    ((compRank_le_budget_bound P.S hr).trans (Nat.sub_le _ _))
    ⟨P, hr, rfl⟩


def emptyPencil (κ : CubicFormat) : AdmissibleSkewPencil κ where
  n := 0
  l := 0
  color := Fin.elim0
  genColor := Fin.elim0
  S := 0
  skew := fun j => Fin.elim0 j
  supported := fun j => Fin.elim0 j

theorem exists_H_kappa_maximizer (κ : CubicFormat) (a : ℕ) :
    ∃ P : AdmissibleSkewPencil κ, maxRank P.S ≤ 2 * a ∧ compRank P.S = H_kappa κ a :=
  Nat.findGreatest_spec
    (P := fun h => ∃ P : AdmissibleSkewPencil κ, maxRank P.S ≤ 2 * a ∧ compRank P.S = h)
    (Nat.zero_le _)
    ⟨emptyPencil κ, by rw [(maxRank_eq_zero_iff (emptyPencil κ).S).mpr rfl]; omega, compRank_zero⟩

private def recolor : (κ : CubicFormat) → Fin 3 → κ.Color
  | .ordinary, x => x
  | .waring, _ => (0 : Fin 1)
  | .mixed, x => if x = 2 then (1 : Fin 2) else (0 : Fin 2)

private theorem recolorExists (κ : CubicFormat) : ∀ x y : Fin 3, x ≠ y →
    ∃ d : κ.Color, ColorTriple κ d (recolor κ x) (recolor κ y) ∧
      ColorTriple κ d (recolor κ y) (recolor κ x) := by
  unfold ColorTriple
  cases κ <;> decide

private theorem supportColor {n : ℕ} (κ : CubicFormat) {bank : Fin n → Fin 3}
    {M : Matrix (Fin n) (Fin n) ℂ} (h : SecantEndpoint.PairSupported bank M) :
    ∃ d : κ.Color, ∀ i j, M i j ≠ 0 → ColorTriple κ d (recolor κ (bank i)) (recolor κ (bank j)) := by
  obtain ⟨x, y, hxy, hp⟩ := h
  obtain ⟨d, h₁, h₂⟩ := recolorExists κ x y hxy
  refine ⟨d, fun i j hij => ?_⟩
  rcases hp i j hij with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rwa [hx, hy]
  · rwa [hx, hy]

private theorem ordinaryPair : ∀ d : Fin 3, ∃ x y : Fin 3, x ≠ y ∧
    ∀ i j : Fin 3, ColorTriple .ordinary d i j →
      (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by unfold ColorTriple; decide

theorem Na_le_H_kappa (κ : CubicFormat) (a : ℕ) : SecantEndpoint.Na a ≤ H_kappa κ a := by
  obtain ⟨n, bank, L, ⟨hsk, hr, G, hp, hs⟩, heq⟩ := SecantEndpoint.Na_spec a
  let V : G → Matrix (Fin n) (Fin n) ℂ := fun g => g.val
  obtain ⟨K, f, _, hspan, hli⟩ := exists_linearIndependent' ℂ V
  let _ : Finite K := hli.finite
  let _ : Fintype K := Fintype.ofFinite _
  let e := (Fintype.equivFin K).symm
  let T := V ∘ f ∘ e
  have ht : SecantEndpoint.spanSpace T = L := by
    have hrg : Set.range T = Set.range (V ∘ f) := e.surjective.range_comp (V ∘ f)
    have hV : Set.range V = G := Subtype.range_coe
    rw [SecantEndpoint.spanSpace, hrg, hspan, hV, hs]
  choose d hd using fun j => supportColor κ (hp (T j) (f (e j)).property)
  let P : AdmissibleSkewPencil κ :=
    ⟨n, Fintype.card K, recolor κ ∘ bank, d, T, fun j => hsk (T j)
      (by rw [← ht]; exact Submodule.subset_span (Set.mem_range_self j)), hd⟩
  have hr' : maxRank T ≤ 2 * a := by rwa [maxRank_eq, ht]
  have h := compRank_le_H_kappa P hr'
  change compRank T ≤ _ at h
  rwa [compRank_eq, ht, heq] at h

theorem H_ordinary_eq_Na (a : ℕ) : H_kappa .ordinary a = SecantEndpoint.Na a := by
  apply le_antisymm _ (Na_le_H_kappa _ _)
  obtain ⟨P, hr, he⟩ := exists_H_kappa_maximizer .ordinary a
  rw [← he, compRank_eq]
  apply SecantEndpoint.compressionRank_le_Na (bank := P.color)
  refine ⟨?_, by rwa [← maxRank_eq], Set.range P.S, ?_, rfl⟩
  · intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨e, rfl⟩ := hx; exact P.skew e
    | zero => simp
    | add x y _ _ hx hy => rw [transpose_add, hx, hy, neg_add]
    | smul c x _ hx => rw [transpose_smul, hx, smul_neg]
  · rintro _ ⟨e, rfl⟩
    obtain ⟨x, y, hxy, hp⟩ := ordinaryPair (P.genColor e)
    exact ⟨x, y, hxy, fun i j h => hp _ _ (P.supported e i j h)⟩

/-- Keeping the matrices and forgetting all colors preserves rank and compression rank. -/
theorem H_le_waring (κ : CubicFormat) (a : ℕ) : H_kappa κ a ≤ H_kappa .waring a := by
  obtain ⟨P, hr, he⟩ := exists_H_kappa_maximizer κ a
  let Q : AdmissibleSkewPencil .waring :=
    ⟨P.n, P.l, fun _ => (0 : Fin 1), fun _ => (0 : Fin 1), P.S, P.skew,
     fun _ _ _ _ => by unfold ColorTriple; decide⟩
  rw [← he]
  exact compRank_le_H_kappa Q hr

theorem H_kappa_bounds (κ : CubicFormat) (a : ℕ) :
    3 * a ≤ H_kappa κ a ∧ H_kappa κ a ≤ 4 * a - min a 2 := by
  constructor
  · exact (SecantEndpoint.three_mul_le_Na a).trans (Na_le_H_kappa κ a)
  · obtain ⟨P, hP_rk, hP_comp⟩ := exists_H_kappa_maximizer κ a
    rw [← hP_comp]
    exact compRank_le_budget_bound P.S hP_rk

theorem H_kappa_zero (κ : CubicFormat) : H_kappa κ 0 = 0 := by
  have h := (H_kappa_bounds κ 0).2; omega

theorem H_kappa_one (κ : CubicFormat) : H_kappa κ 1 = 3 := by
  have ⟨h1, h2⟩ := H_kappa_bounds κ 1; omega

theorem H_kappa_two (κ : CubicFormat) : H_kappa κ 2 = 6 := by
  have ⟨h1, h2⟩ := H_kappa_bounds κ 2; omega

end AdmissibleSkewPencils

end SecantCubic
