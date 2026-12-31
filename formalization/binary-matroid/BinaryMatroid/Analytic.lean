module

public import BinaryMatroid.Walsh
public import BinaryMatroid.LowerBound
public import Lemmata.BoundedIndependence.Method.Printed

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Finset Lemmata.BoundedIndependence Lemmata.BoundedIndependence.FixedHost Lifts
open scoped BigOperators

/-- Literal products read only their indicated coordinates. Extend by linearity. -/
theorem Walsh.degree {n d : ℕ} {f : Cube n → ℝ} (hf : f ∈ polys n d) :
    Rank.Local.Degree d (Walsh.pull f) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨S,hS,v,rfl⟩ := h
    apply Rank.Local.Reads.degree _ hS
    intro x y he
    apply Finset.prod_congr rfl
    intro i hi
    change (if Walsh.bit.symm (x i) = v i then (1:ℝ) else 0) =
      if Walsh.bit.symm (y i) = v i then 1 else 0
    rw [he i hi]
  | zero => exact Rank.Local.degree_const 0
  | add f g _ _ hf hg =>
    intro S hS
    change Rank.coeff id (fun x => Walsh.pull f x + Walsh.pull g x) S = 0
    rw [Rank.coeff_add,hf S hS,hg S hS,zero_add]
  | smul a f _ hf => exact hf.smul a

/-- The project statement with its original quantifiers and extended-natural ranks. -/
theorem pelleritiPokutta : PelleritiPokuttaThm31 := by
  obtain ⟨c,C,hc,hC,H⟩ := Method.rank_lower_bound
  refine ⟨c,C,hc,hC,?_⟩
  intro X Y _ _ _ _ n d φ ψ M f ρ δ _ hφ hψ hM hf hρ hρ' _ hnoise
  have hn : (𝔼 y, Rank.noise (ρ^2) (Walsh.pull (f y)) (Walsh.bits n (ψ y))) ≤ -δ := by
    simp_rw [← Walsh.noise_eq]
    rw [Fintype.expect_eq_sum_div_card]
    exact hnoise
  have he (x : X) (y : Y) : M x y = Walsh.pull (f y) (Walsh.bits n (φ x)) := by
    simpa [Walsh.pull] using (hM x y).1
  obtain ⟨h₁,h₂⟩ := H _ _ d (Walsh.uniform hφ) (Walsh.uniform hψ) M
    (fun y => Walsh.pull (f y)) (fun y => Walsh.degree (hf y)) he
    (fun x y => (hM x y).2.2) ρ δ hρ hρ' hn
  obtain ⟨b₁,b₂⟩ := finite_ranks M (fun x y => (hM x y).2.1)
  have nn := (lt_of_le_of_lt b₁ (ENat.natCast_lt_top _)).ne
  have ps := (lt_of_le_of_lt b₂ (ENat.natCast_lt_top _)).ne
  rw [rankMin,mul_min_of_nonneg _ _ hC.le]
  exact le_min (h₁ _ (ENat.natCast_toNat nn).symm.le) (h₂ _ (ENat.natCast_toNat ps).symm.le)

end BinaryMatroid
