module

public import BinaryMatroid.LowerBound
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace BinaryMatroid

def delta (α₀ : ℝ) := min (1/32) ((2-α₀)/64)
def aPole (δ : ℝ) (m : ℕ) := ⌊4*δ*m⌋₊
def bPole (δ : ℝ) (m : ℕ) := ⌊(1/2-4*δ)*m⌋₊

theorem delta_pos {α₀ : ℝ} (ha : α₀ < 2) : 0 < delta α₀ :=
  lt_min (by norm_num) (by linarith)

theorem parameters {δ : ℝ} {g h m : ℕ} (hd : 0 < δ) (hu : δ ≤ 1/32)
    (hg : (g : ℝ) < δ*m/4) (hm : (h:ℝ)+2 ≤ δ*m) :
    let a := aPole δ m
    let b := bPole δ m
    let c := a+b+1
    let k := a-2*g+1
    2*g ≤ a ∧ 2*g ≤ b ∧ 2*g ≤ c ∧ c+b < m ∧
    1/2-17/4*δ ≤ ((b+1-g:ℕ):ℝ)/m ∧
    7/2*δ*m ≤ (k:ℝ) ∧ h ≤ k/2 ∧ δ*m ≤ ((k/2:ℕ):ℝ) := by
  let a := aPole δ m
  let b := bPole δ m
  have hn := Nat.cast_nonneg (α := ℝ) h
  have hn' := Nat.cast_nonneg (α := ℝ) g
  have hp : (0:ℝ) < m := by nlinarith
  have ha₁ : (a:ℝ) ≤ 4*δ*m := Nat.floor_le (by positivity)
  have ha₂ : 4*δ*m < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hb₁ : (b:ℝ) ≤ (1/2-4*δ)*m :=
    Nat.floor_le (mul_nonneg (by linarith) hp.le)
  have hb₂ : (1/2-4*δ)*m < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : δ*m ≤ m/32 := by nlinarith
  have haa : 2*g ≤ a := by exact_mod_cast (show 2*(g:ℝ) ≤ a by linarith)
  have hbb : 2*g ≤ b := by exact_mod_cast (show 2*(g:ℝ) ≤ b by linarith)
  have hx : a+b+1+b < m := by
    exact_mod_cast (show (a:ℝ)+b+1+b < m by linarith)
  have hl : 1/2-17/4*δ ≤ ((b+1-g:ℕ):ℝ)/m := by
    rw [le_div_iff₀ hp,Nat.cast_sub (show g ≤ b+1 by omega)]
    push_cast
    linarith
  let k := a-2*g+1
  have hk : 7/2*δ*m ≤ (k:ℝ) := by
    rw [show k = a-2*g+1 from rfl, Nat.cast_add, Nat.cast_sub haa]
    push_cast
    linarith
  have hk' : (k:ℝ) ≤ 2*((k/2:ℕ):ℝ)+1 := by exact_mod_cast (show k ≤ 2*(k/2)+1 by omega)
  have hj : δ*m ≤ ((k/2:ℕ):ℝ) := by linarith
  have hh : h ≤ k/2 := by exact_mod_cast (show (h:ℝ) ≤ ((k/2:ℕ):ℝ) by linarith)
  exact ⟨haa,hbb,show 2*g ≤ a+b+1 by omega,hx,hl,hk,hh,hj⟩

def towerLength (R e : ℕ) := (R^2-R)*R^e
abbrev Square (t : ℕ) := GaloisField 2 (2*t)

/-- Level zero is the rational function field. The places, affine ring, evaluations and
Riemann-Roch input are all bundled in OnePointCurveData. -/
structure GarciaStichtenoth : Prop where
  level : ∀ t : ℕ, 0 < t → ∀ e : ℕ, ∃ g : ℕ,
    (g:ℝ) < (towerLength (2^t) e:ℝ)/((2:ℝ)^t-1) ∧
    Nonempty (OnePointCurveData (Square t) (towerLength (2^t) e) g)

theorem square_card {t : ℕ} (ht : 0 < t) : Nat.card (Square t) = (2^t)^2 := by
  rw [Square,GaloisField.card _ _ (by omega),← pow_mul,Nat.mul_comm t]

theorem select_field {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧ 1 < (2:ℕ)^t ∧ 1/((2:ℝ)^t-1) ≤ δ/4 := by
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (1+4/δ) (show (1:ℝ) < 2 by norm_num)
  have hp : 1 < (2:ℝ)^t := by linarith [show (0:ℝ) < 4/δ by positivity]
  refine ⟨t, Nat.pos_of_ne_zero (by intro h; simp [h] at hp),by exact_mod_cast hp,?_⟩
  have he := (div_lt_iff₀ hd).mp (show 4/δ < (2:ℝ)^t-1 by linarith)
  exact (div_le_iff₀ (by linarith : 0 < (2:ℝ)^t-1)).mpr (by linarith)

theorem tower_large {R : ℕ} (hr : 1 < R) (bound : ℝ) :
    ∃ e₀, ∀ e ≥ e₀, bound < (towerLength R e:ℝ) := by
  obtain ⟨e₀,he⟩ := pow_unbounded_of_one_lt bound (show (1:ℝ) < R by exact_mod_cast hr)
  have hR : 1 ≤ R^2-R := by nlinarith [Nat.sub_add_cancel (show R ≤ R^2 by nlinarith)]
  refine ⟨e₀,fun e h => he.trans_le ?_⟩
  have hi := Nat.pow_le_pow_right (by omega : 0 < R) h
  exact_mod_cast hi.trans (Nat.le_mul_of_pos_left (R^e) hR)

def ground (R h q e : ℕ) := h * towerLength R e * q

theorem tower_bracket {R h q n : ℕ} (hr : 1 < R) (hh : 0 < h) (hq : 0 < q)
    (hn : ground R h q 0 ≤ n) :
    ∃ e, ground R h q e ≤ n ∧ n < ground R h q e * R := by
  let B := ground R h q 0
  have hR : 0 < R^2-R := Nat.sub_pos_of_lt (by nlinarith)
  have hb : 0 < B := by unfold B ground towerLength; positivity
  obtain ⟨e,he,he'⟩ := exists_nat_pow_near
    (show 1 ≤ n/B from (Nat.le_div_iff_mul_le hb).mpr (by simpa using hn)) hr
  have eq (j : ℕ) : ground R h q j = R^j*B := by
    simp only [B,ground,towerLength,pow_zero]
    ring
  refine ⟨e,by rw [eq]; exact (Nat.le_div_iff_mul_le hb).mp he,?_⟩
  have hlt := (Nat.div_lt_iff_lt_mul hb).mp he'
  rw [eq]
  rw [pow_succ] at hlt
  rwa [mul_right_comm] at hlt

end BinaryMatroid
