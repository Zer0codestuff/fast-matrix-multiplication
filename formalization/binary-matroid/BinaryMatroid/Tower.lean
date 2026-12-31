module

public import BinaryMatroid.Goppa
public import PaperLib.FieldTheory.FunctionField.GarciaStichtenothPlaces
public import Papers.arxiv_1807_01166.GarciaStichtenothGenus

/-! Fixed-field codes at geometrically spaced lengths. -/
@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module FunctionField.GarciaStichtenoth Papers.arxiv_1807_01166

theorem tower_length_eq (R e : ℕ) :
    towerLength R e = R^(e+1)*(R-1) := by
  rw [towerLength,pow_succ R e,sq R,← Nat.mul_sub_one]
  ring

theorem tower_codes (K : Type) [Field K] [Fintype K] {R : ℕ}
    (hr : Fintype.card K = R^2) (e : ℕ) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/32)
    (small : (R:ℝ)^(e+1) < δ * towerLength R e / 4)
    (big : 2 ≤ δ * towerLength R e) :
    ∃ k : ℕ, δ * towerLength R e ≤ ((k/2 : ℕ) : ℝ) ∧
      ∃ D : Submodule K (Word K (towerLength R e)),
        1/2 - 17/4*δ ≤ (finrank K D : ℝ)/towerLength R e ∧
        SquareCode.Far (SquareCode.square D) k := by
  classical
  let A := splittingTupleSet K hr e
  let eq : Fin (towerLength R e) ≃ ↥A := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,tower_length_eq]
    exact (card_splittingTupleSet K hr e).symm)
  let pt (i : Fin (towerLength R e)) := fullFieldEvalPlace K hr (eq i).val
    (isTowerEvalTuple_of_mem_splittingTupleSet hr (eq i).property)
  have hi : Function.Injective pt := by
    intro i j h
    exact eq.injective (Subtype.ext ((fullFieldEvalPlace_eq_iff K hr _ _).mp h))
  have hp (i) : (pt i).degree = 1 := degree_fullFieldEvalPlace K hr _ _
  have hn (i) : pt i ≠ fullFieldInftyPlace K hr e := fullFieldEvalPlace_ne_infty K hr _ _
  apply Goppa.level hp (fullField_isFunctionField K hr e) (fullField_isIntegrallyClosedIn K hr e)
    hi _ (degree_fullFieldInftyPlace K hr e) hn hd hu _ big
  rw [genus_fullField_eq K hr]
  exact lt_of_le_of_lt (by exact_mod_cast gsGenus_le R e) small

/-- All lengths use the same alphabet, fixed after the desired margin is chosen. -/
theorem schur_supply {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/32) : SchurSupply δ := by
  obtain ⟨t,ht,hr,hg⟩ := select_field (half_pos hd)
  let R := 2^t
  have hR : 1 < R := hr
  obtain ⟨T,hT⟩ := exists_nat_gt (2/δ)
  refine ⟨2*t,R,max (ground R 1 1 0) (R*T),by omega,by omega,?_⟩
  intro l hl
  obtain ⟨e,fit,close⟩ := tower_bracket hR (by decide : 0 < 1) (by decide : 0 < 1)
    ((le_max_left _ _).trans hl)
  let m := towerLength R e
  have hm : l < R*m := by simpa [ground,m,mul_comm] using close
  have htm : T < m := Nat.lt_of_mul_lt_mul_left
    (lt_of_le_of_lt (show R*T ≤ l from (le_max_right _ _).trans hl) hm)
  have big : 2 ≤ δ*m := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact hT.le.trans (by exact_mod_cast htm.le)
  have hr' : (1:ℝ) < R := by exact_mod_cast hR
  have small : (R:ℝ)^(e+1) < δ*m/4 := by
    have h₁ : 1/((R:ℝ)-1) ≤ δ/2/4 := by simpa [R] using hg
    have h₂ := (div_le_iff₀ (by linarith : 0 < (R:ℝ)-1)).mp h₁
    have h₃ : 1 < δ/4*((R:ℝ)-1) := by linarith
    have h₄ := mul_lt_mul_of_pos_left h₃ (by positivity : 0 < (R:ℝ)^(e+1))
    unfold m
    rw [tower_length_eq,Nat.cast_mul,Nat.cast_pow R (e+1),Nat.cast_sub (by omega : 1 ≤ R),Nat.cast_one]
    linarith
  let := Fintype.ofFinite (Square t)
  have card : Fintype.card (Square t) = R^2 := by
    rw [← Nat.card_eq_fintype_card,square_card ht]
  obtain ⟨k,hk,D,hD,hs⟩ := tower_codes _ card e hd hu small big
  exact ⟨m,k,by simpa [ground,m] using fit,hm,hk,D,hD,hs⟩

end BinaryMatroid
