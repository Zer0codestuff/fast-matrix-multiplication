module

public import BinaryMatroid.Noise

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module Set

variable {F E : Type} [Field F] [Algebra Bit F] [Finite F] {m d h p r : ℕ}

namespace Defect
variable (A : Defect F m d) (θ : Basis (Fin h) Bit F)

omit [Algebra Bit F] [Finite F] in
include A in
theorem defect_le : d ≤ m := by
  have e := A.D.finrank_le
  rw [A.dim,finrank_fin_fun] at e
  exact e

theorem outside {B : Set (Padded F m h p)} (hb : Base (A.rep θ p) B)
    {x} (hx : x ∈ A.C) : h*d ≤ (B \ pick h p x).ncard := by
  have e := inter_bound hb.1 (pick h p x)
  rw [A.binary_center θ p hx,Nat.mul_sub] at e
  have t := ncard_inter_add_ncard_sdiff_eq_ncard B (pick h p x)
  rw [base_size hb] at t
  have := Nat.mul_le_mul_left h A.defect_le
  omega

theorem attain_both (p : ℕ) {x} (hx : x ∈ A.C) :
    ∃ B, Base (A.rep θ p) B ∧ (B ∩ pick h p x).ncard = h*(m-d) ∧
      (B \ pick h p x).ncard = h*d := by
  obtain ⟨B,hb,he⟩ := attain (A.binary_basis θ p hx) (pick h p x)
  rw [A.binary_center θ p hx] at he
  refine ⟨B,hb,he,?_⟩
  have t := ncard_inter_add_ncard_sdiff_eq_ncard B (pick h p x)
  rw [base_size hb,he,Nat.mul_sub] at t
  have := Nat.mul_le_mul_left h A.defect_le
  omega

omit [Field F] [Algebra Bit F] in
theorem pick_outside (p : ℕ) (x y : Word F m) :
    (pick h p y \ pick h p x).ncard = h * dist x y := by
  have t := ncard_inter_add_ncard_sdiff_eq_ncard (pick h p y) (pick h p x)
  rw [pick_inter,pick_size,Nat.mul_sub] at t
  have := Nat.mul_le_mul_left h (dist_le x y)
  omega

include θ in
theorem distance {x z} (hx : x ∈ A.C) (hz : z ∈ A.C) : d ≤ dist x (A.s+z) := by
  have hh : 0 < h := by
    have hh := finrank_pos (R := Bit) (M := F)
    rw [finrank_eq_card_basis θ,Fintype.card_fin] at hh
    exact hh
  have e := A.outside θ (A.binary_basis θ 0 hz) hx
  rw [pick_outside] at e
  exact Nat.le_of_mul_le_mul_left e hh

omit [Finite F] in
theorem exact_slack (p : ℕ) {x z} (hx : x ∈ A.C) (_hz : z ∈ A.C) :
    rankOn (A.rep θ p) (pick h p x) - (pick h p (A.s+z) ∩ pick h p x).ncard =
      h * (dist x (A.s+z) - d) := by
  rw [A.binary_center θ p hx,pick_inter,← Nat.mul_sub]
  have := dist_le x (A.s+z)
  congr 1
  omega

end Defect

/-- All values are oriented for maximization. Costs are negated. -/
inductive Objective
  | max (α : ℝ)
  | min (β : ℝ) (c T : ℕ)

namespace Objective

def value (o : Objective) (X S : Set E) : ℝ :=
  match o with
  | .max _ => (S ∩ X).ncard
  | .min _ c T => -((c : ℝ)*S.ncard + (T : ℝ)*(S \ X).ncard)

def bound (o : Objective) (opt : ℝ) : ℝ :=
  match o with
  | .max α => α * opt
  | .min β _ _ => opt / β

def optimum (o : Objective) (h m d : ℕ) : ℝ :=
  match o with
  | .max _ => (h : ℝ)*(m-d : ℝ)
  | .min _ c T => -((c : ℝ)*h*m + (T : ℝ)*h*d)

def scale (o : Objective) (h m : ℕ) : ℝ :=
  match o with
  | .max _ => (h : ℝ)*m
  | .min _ _ T => (T : ℝ)*h*m

def margin (o : Objective) (m d : ℕ) : ℝ :=
  match o with
  | .max α => 1 - α*(1-(d : ℝ)/m)
  | .min β c T => ((d : ℝ)/m - c*(β-1)/T)/β

def allowed (α₀ β : ℝ) (bases : Bool) : Objective → Prop
  | .max α => 1 ≤ α ∧ α ≤ α₀
  | .min b c T => bases = true ∧ b = β ∧ 0 < T ∧ (8:ℝ)*c*(β-1) ≤ T

end Objective

def feasible (M : Representation E r) (bases : Bool) (S : Set E) :=
  Indep M S ∧ (bases = true → Base M S)

def Optimal (M : Representation E r) (bases : Bool) (o : Objective) (X : Set E) (u : ℝ) :=
  (∃ S, feasible M bases S ∧ o.value X S = u) ∧
    ∀ S, feasible M bases S → o.value X S ≤ u

namespace Defect
variable (A : Defect F m d) (θ : Basis (Fin h) Bit F)
  {α₀ β : ℝ} {bases : Bool} {o : Objective}

theorem optimal (ho : Objective.allowed α₀ β bases o) (p : ℕ) {x} (hx : x ∈ A.C) :
    Optimal (A.rep θ p) bases o (pick h p x) (o.optimum h m d) := by
  obtain ⟨B,hb,hi,hu⟩ := A.attain_both θ p hx
  have hd := A.defect_le
  constructor
  · refine ⟨B,⟨hb.1,fun _ => hb⟩,?_⟩
    cases o <;> simp [Objective.value,Objective.optimum,hi,hu,base_size hb,Nat.cast_sub hd]
    ring
  · intro S hs
    cases o with
    | max α =>
      have e := inter_bound hs.1 (pick h p x)
      rw [A.binary_center θ p hx] at e
      simpa [Objective.value,Objective.optimum,Nat.cast_sub hd] using
        (Nat.cast_le (α := ℝ)).mpr e
    | min b c T =>
      have hs' := hs.2 ho.1
      have e := (Nat.cast_le (α := ℝ)).mpr (A.outside θ hs' hx)
      simp only [Objective.value,Objective.optimum,base_size hs',Nat.cast_mul,neg_le_neg_iff]
      push_cast at e
      linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) T)]

omit [Field F] [Algebra Bit F] in
theorem normalized (hm : 0 < m) (hh : 0 < h) (hb : 1 ≤ β)
    (ho : Objective.allowed α₀ β bases o) (p : ℕ) (x y : Word F m) :
    (o.bound (o.optimum h m d) - o.value (pick h p x) (pick h p y)) / o.scale h m =
      (dist x y : ℝ)/m - o.margin m d := by
  cases o with
  | max α =>
    simp only [Objective.bound,Objective.optimum,Objective.value,Objective.margin,
      Objective.scale,pick_inter,Nat.cast_mul,Nat.cast_sub (dist_le x y)]
    field_simp
    ring
  | min b c T =>
    obtain ⟨_,rfl,ht,_⟩ := ho
    have hbp : 0 < b := by linarith
    simp only [Objective.bound,Objective.optimum,Objective.value,Objective.margin,
      Objective.scale,pick_size,pick_outside,Nat.cast_mul]
    field_simp
    ring

end Defect

def epsilon (α₀ β : ℝ) := min ((2-α₀)/4) (1/(8*β))
theorem epsilon_pos {α₀ β : ℝ} (ha : α₀ < 2) (hb : 1 ≤ β) : 0 < epsilon α₀ β :=
  lt_min (by linarith) (by have : 0 < β := by linarith
                           positivity)

theorem margins {δ α₀ β : ℝ} {bases : Bool} {o : Objective}
    (hm : 0 < m) (hh : 0 < h) (ha : α₀ < 2) (hb : 1 ≤ β)
    (hδ : δ ≤ 1/32) (hd : δ ≤ (2-α₀)/64) (hdm : d ≤ m)
    (hl : 1/2 - 17/4*δ ≤ (d : ℝ)/m) (ho : Objective.allowed α₀ β bases o) :
    0 < o.scale h m ∧ epsilon α₀ β ≤ o.margin m d ∧ o.margin m d ≤ (d : ℝ)/m ∧
      o.margin m d ≤ 1 ∧ (∀ α, o = .max α → (2-α₀)/4 ≤ o.margin m d) := by
  have hmp : (0 : ℝ) < m := by positivity
  have hu : (d : ℝ)/m ≤ 1 := (div_le_one hmp).mpr (by exact_mod_cast hdm)
  have hlo : (1:ℝ)/4 ≤ d/(m : ℝ) := by linarith
  cases o with
  | max α =>
    obtain ⟨h1,h2⟩ := ho
    have l : (2-α₀)/4 ≤ 1 - α*(1-(d : ℝ)/m) := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1-(d:ℝ)/m ≤ 1/2+17/4*((2-α₀)/64)
        by linarith) (show 0 ≤ α by linarith),
        mul_le_mul_of_nonneg_right (show α ≤ 2 by linarith) (show 0 ≤ 2-α₀ by linarith)]
    have u : 1 - α*(1-(d : ℝ)/m) ≤ d/(m : ℝ) := by nlinarith
    exact ⟨by simp [Objective.scale]; positivity,(min_le_left _ _).trans l,u,u.trans hu,fun _ _ => l⟩
  | min b c T =>
    obtain ⟨_,rfl,ht,hT⟩ := ho
    have hbp : 0 < b := by linarith
    have htp : (0 : ℝ) < T := by positivity
    have ub : (c:ℝ)*(b-1)/T ≤ 1/8 := (div_le_iff₀ htp).mpr (by linarith)
    have lb : 0 ≤ (c:ℝ)*(b-1)/T := div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) htp.le
    have u : ((d:ℝ)/m-c*(b-1)/T)/b ≤ (d:ℝ)/m :=
      (div_le_iff₀ hbp).mpr (by nlinarith)
    refine ⟨by simp [Objective.scale]; positivity,(min_le_right _ _).trans ?_,u,u.trans hu,
      fun α he => by cases he⟩
    change 1/(8*b) ≤ ((d:ℝ)/m-c*(b-1)/T)/b
    rw [show 1/(8*b) = 1/8/b by ring, div_le_div_iff_of_pos_right hbp]
    linarith

end BinaryMatroid
