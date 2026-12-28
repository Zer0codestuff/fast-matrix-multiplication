module

public import BinaryMatroid.Formulations
public import BinaryMatroid.Curve

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module Lifts

/-- The two extended-natural ranks in rankMin are finite on the stated domain. -/
theorem finite_ranks {X Y : Type} [Fintype X] (M : Matrix X Y ℝ) (hp : ∀ i j, 0 ≤ M i j) :
    nonnegRank M ≤ Fintype.card X ∧ psdRank M ≤ Fintype.card X := by
  classical
  let T : Matrix X X ℝ := fun i j => if i = j then 1 else 0
  have ht : IsNonnegFactorization M T M :=
    ⟨fun i j => by simp [T]; split <;> norm_num, hp, fun i j => by simp [T,ite_mul]⟩
  let A (i : X) := Matrix.diagonal (T i)
  let B (j : Y) := Matrix.diagonal fun i => M i j
  have hs : IsPSDFactorization M A B := by
    refine ⟨fun i => Matrix.PosSemidef.diagonal (ht.1 i),
      fun j => Matrix.PosSemidef.diagonal fun i => hp i j, fun i j => ?_⟩
    simpa [A,B, Matrix.trace] using ht.2.2 i j
  exact ⟨ht.nonnegRank_le,hs.psdRank_le⟩

/-- Quantifiers and constants of arXiv:2612.35578v1, Theorem 3.1.
The lists are indexed by independent uniform finite sources. -/
def RankEstimate (c₁ c₂ : ℝ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {n d : ℕ} (φ : X → Cube n) (ψ : Y → Cube n) (M : Matrix X Y ℝ)
    (f : Y → Cube n → ℝ) (ρ δ : ℝ), 1 ≤ d →
    KWise (2*d) φ → KWise (2*d) ψ →
    (∀ x y, M x y = f y (φ x) ∧ M x y ∈ Set.Icc (0:ℝ) 1) →
    (∀ y, f y ∈ polys n d) → 0 < ρ → ρ < 1 → 0 < δ →
    avg (fun y => noise (ρ^2) (ψ y) (f y)) ≤ -δ →
    δ * Real.exp (c₁*d*(1-ρ)^((3:ℝ)/2)) ≤ c₂ * rankMin M

structure PelleritiPokuttaThm31 : Prop where
  constants : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ RankEstimate c₁ c₂

def exponent (c δ ε : ℝ) (h : ℕ) := c * δ * (ε/(2*h))^((3:ℝ)/2)

theorem exponent_pos {c δ ε : ℝ} {h : ℕ} (hc : 0 < c) (hd : 0 < δ)
    (he : 0 < ε) (hh : 0 < h) : 0 < exponent c δ ε h :=
  mul_pos (mul_pos hc hd) (Real.rpow_pos_of_pos (by positivity) _)

theorem exponent_le {c δ ε η : ℝ} {h m j : ℕ} (hc : 0 < c) (he : 0 < ε)
    (hh : 2 ≤ h) (hle : ε ≤ η) (hu : η ≤ 1) (hj : δ*m ≤ (j:ℝ)) :
    exponent c δ ε h * m ≤ c*j*(1-rho h η)^((3:ℝ)/2) := by
  have hη := he.trans_le hle
  have cor := correlation hh hη hu
  have hp : (0 : ℝ) < h := by positivity
  have l : ε/(2*h) ≤ 1-rho h η := by
    have e : ε/(2*h) ≤ η/(2*h) := div_le_div_of_nonneg_right hle (by positivity)
    rw [← cor.2.2.2] at e
    nlinarith [sq_nonneg (1-rho h η)]
  unfold exponent
  rw [mul_right_comm _ _ (m:ℝ), mul_assoc c δ]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hj hc.le)
    (Real.rpow_le_rpow (by positivity) l (by norm_num)) (by positivity) (by positivity)

namespace Defect
variable {F : Type} [Field F] [Algebra Bit F] [Finite F] {m h d k : ℕ}
    (A : Defect F m d) (θ : Basis (Fin h) Bit F)

def slack (η : ℝ) : Matrix A.C A.C ℝ :=
  fun x y => (dist x.val (A.s + y.val) : ℝ) / m - η

include θ in
theorem slack_range {η : ℝ} (hm : 0 < m) (he : 0 < η) (hle : η ≤ (d:ℝ)/m)
    (x y : A.C) : A.slack η x y ∈ Set.Icc (0:ℝ) 1 := by
  have hl := Nat.cast_le (α := ℝ) |>.mpr (A.distance θ x.property y.property)
  have hu := Nat.cast_le (α := ℝ) |>.mpr (dist_le x.val (A.s+y.val))
  exact ⟨sub_nonneg.mpr (hle.trans (div_le_div_of_nonneg_right hl (by positivity))),
    (sub_le_self _ he.le).trans ((div_le_one (by positivity : (0:ℝ) < m)).mpr hu)⟩

include θ in
theorem rank_lower {c₁ c₂ η : ℝ} (pp : RankEstimate c₁ c₂) (hm : 0 < m)
    (hh : 2 ≤ h) (hj : h ≤ k/2) (hw : ∀ s, KWise k (fun x : A.C => s+x.val))
    (he : 0 < η) (hu : η ≤ 1) (hle : η ≤ (d:ℝ)/m) :
    η/2 * Real.exp (c₁*((k/2 : ℕ):ℝ)*(1-rho h η)^((3:ℝ)/2)) ≤ c₂*rankMin (A.slack η) := by
  classical
  let := Fintype.ofFinite A.C
  let bin := θ.equivFun.toEquiv
  let φ (x : A.C) := serialize bin x.val
  let ψ (y : A.C) := serialize bin (A.s + y.val)
  have hx : KWise (2*(k/2)) φ := by
    have h₀ : KWise k (fun x : A.C => x.val) := by simpa using hw 0
    exact (h₀.bits bin).mono (by omega)
  have hy : KWise (2*(k/2)) ψ := ((hw A.s).bits bin).mono (by omega)
  have hc := correlation hh he hu
  refine pp (d := k/2) φ ψ (A.slack η) (fun y => polynomial m h η (ψ y))
    (rho h η) (η/2) (by omega) hx hy (fun x y => ?_) (fun y => degree_bound hj η _)
    hc.1 hc.2.1 (by positivity) (noisy_average hm hh he hu ψ)
  exact ⟨(polynomial_eval bin _ _ η).symm,A.slack_range θ hm he hle x y⟩

theorem finite_bound {α₀ β δ c₁ c₂ : ℝ} {o : Objective} {bases : Bool}
    {kind : Kind} {q p : ℕ} (pp : RankEstimate c₁ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm : 0 < m) (hh : 2 ≤ h) (hj : h ≤ k/2) (hj' : δ*m ≤ ((k/2 : ℕ):ℝ))
    (hw : ∀ s, KWise k (fun x : A.C => s+x.val))
    (ha : α₀ < 2) (hb : 1 ≤ β) (hδ : δ ≤ 1/32) (hd : δ ≤ (2-α₀)/64)
    (hl : 1/2 - 17/4*δ ≤ (d : ℝ)/m) (ho : Objective.allowed α₀ β bases o)
    (hf : Formulates kind q (A.rep θ p) bases o) :
    epsilon α₀ β/2 * Real.exp (exponent c₁ δ (epsilon α₀ β) h * m) ≤ c₂*((q:ℝ)+1)^2 := by
  obtain ⟨hs,he,hmax,hu,_⟩ := margins hm (by omega : 0 < h) ha hb hδ hd A.defect_le hl ho
  have ep := epsilon_pos ha hb
  have hpp := A.rank_lower θ pp hm hh hj hw (ep.trans_le he) hu hmax
  refine le_trans (b := _ * Real.exp _) (mul_le_mul (by linarith : epsilon α₀ β/2 ≤ o.margin m d/2)
    (Real.exp_le_exp.mpr (exponent_le hc₁ ep hh he hu hj')) (by positivity) (by linarith))
    (hpp.trans (mul_le_mul_of_nonneg_left ?_ hc₂.le))
  exact selected_rank hf (fun x : A.C => pick h p x.val)
    (fun y : A.C => pick h p (A.s+y.val))
    (fun y => ⟨(A.binary_basis θ p y.property).1,fun _ => A.binary_basis θ p y.property⟩)
    _ _ hs (fun x => A.optimal θ ho p x.property) _
    (fun x y => normalized hm (by omega : 0 < h) hb ho p x.val (A.s+y.val))

end Defect
end BinaryMatroid
