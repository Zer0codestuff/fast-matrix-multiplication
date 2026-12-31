module

public import Reed.Color

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed
variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Option C}
  {h y x z j : V} {W : Finset V} {D w t k : ℕ}

lemma cube_exists (n : ℕ) : ∃ r : ℕ, n ≤ r^3 :=
  ⟨n,by cases n with
    | zero => simp
    | succ n => simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 3 by decide)⟩

/-- Ceiling of the nonnegative cube root, using only natural arithmetic. -/
def root (n : ℕ) := Nat.find (cube_exists n)
lemma root_spec (n : ℕ) : n ≤ root n ^ 3 := Nat.find_spec (cube_exists n)
lemma root_le {n r : ℕ} (h : n ≤ r^3) : root n ≤ r := Nat.find_min' (cube_exists n) h

def slack (D w : ℕ) :=
  max (4 * root (D * (w^2 + D))) (max (16 * Nat.clog 2 (D+2)) 8)

theorem reed (deg : ∀ v, #(nbr G v) ≤ D) :
    G.Colorable (min (D+1) ((D+1)/2+2*slack D G.cliqueNum)) := by
  apply finite_bound deg
  · exact le_max_of_le_right (le_max_right _ _)
  · let n := D * (G.cliqueNum^2 + D)
    calc
      _ = 64 * n := by unfold n; ring
      _ ≤ 64 * root n ^ 3 := Nat.mul_le_mul_left _ (root_spec n)
      _ = (4 * root n)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (le_max_left _ _) _
  · let e := Nat.clog 2 (D+2)
    have h : D+2 ≤ 2^e := Nat.le_pow_clog (by decide) _
    calc
      16*D^5 ≤ (D+2)^4 * (D+2)^5 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (show 2 ≤ D+2 by omega) 4) (Nat.pow_le_pow_left (by omega) _)
      _ = (D+2)^9 := by ring
      _ ≤ (2^e)^9 := Nat.pow_le_pow_left h _
      _ = 2^(e*9) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_of_le_right
        (le_max_of_le_left (show e*9 ≤ 16*e by omega)))

/-- The finite inequality for ordinary chromatic number. -/
theorem chromatic [DecidableRel G.Adj] :
    G.chromaticNumber ≤ (↑(min (G.maxDegree+1)
      ((G.maxDegree+1)/2+2*slack G.maxDegree G.cliqueNum)) : ℕ∞) :=
  (reed (degree_bound (G := G))).chromaticNumber_le

lemma square_exp (n : ℕ) (h : 8 ≤ n) : n^2+2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

lemma small_slack {m : ℕ} (hm : 1 ≤ m) (hd : 512 + 2*m^3 ≤ D)
    (hw : 2*m^3 * w ≤ D) : m * slack D w ≤ 16*(D+m) := by
  let r := root (D*(w^2+D))
  have hr : D*(w^2+D) ≤ r^3 := root_spec _
  have md : 2*m^3 ≤ D := by omega
  have mw : w ≤ D := (Nat.le_mul_of_pos_left w (by positivity : 0 < 2*m^3)).trans hw
  have a : (m*r) ≤ D+m := by
    have e : (m*(r-1))^3 ≤ D^3 := by
      by_cases zero : r = 0
      · simp [zero]
      have prev : (r-1)^3 ≤ D*(w^2+D) :=
        le_of_not_gt (fun b => (show r-1 < r by omega).not_ge (root_le b.le))
      have b : m^3 * (w^2+D) ≤ D^2 := by
        have s := Nat.mul_le_mul hw mw
        have v := Nat.mul_le_mul_right D md
        nlinarith only [s, v]
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ prev).trans (by
        rw [← mul_assoc, mul_comm (m^3), mul_assoc]
        simpa [pow_succ', pow_one] using Nat.mul_le_mul_left D b)
    have f := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp e
    rw [Nat.mul_sub, mul_one] at f
    omega
  have r8 : 8 ≤ r := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    have hl := Nat.mul_le_mul (show 512 ≤ D by omega) (show 512 ≤ w^2 + D by omega)
    omega
  have d2 : D ≤ r^2 := by
    by_contra! h
    have : r ≤ r^2 := by nlinarith
    nlinarith [Nat.mul_le_mul h.le (show r ≤ D by omega)]
  have l : Nat.clog 2 (D+2) ≤ r :=
    Nat.clog_le_of_le_pow ((Nat.add_le_add_right d2 2).trans (square_exp r r8))
  have s : slack D w ≤ 16*r := max_le (by change 4*r ≤ _; omega) (max_le (by omega) (by omega))
  exact (Nat.mul_le_mul_left _ s).trans (by nlinarith)

/-- A uniform modulus for the half-degree bound. No order parameter occurs. -/
theorem uniform {m : ℕ} (hm : 1 ≤ m) (deg : ∀ v, #(nbr G v) ≤ D)
    (hd : 512 + 2*(256*m)^3 ≤ D) (hw : 2*(256*m)^3 * G.cliqueNum ≤ D) :
    ∃ k : ℕ, G.Colorable k ∧ 2*m*k ≤ (m+1)*D := by
  refine ⟨_, reed deg, ?_⟩
  have a := small_slack (m := 256*m) (by omega) hd hw
  have b : 256*m ≤ D := by
    have := Nat.pow_le_pow_right (by omega : 0 < 256*m) (show 1 ≤ 3 by decide)
    rw [pow_one] at this
    omega
  refine (Nat.mul_le_mul_left _ (min_le_right _ _)).trans ?_
  have h : 2*((D+1)/2) ≤ D+1 := by omega
  nlinarith only [a,b,Nat.mul_le_mul_left m h,hm]

end Reed
