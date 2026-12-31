module

public import Reed.Sharp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter SimpleGraph
open scoped Topology
noncomputable section
namespace Reed

/-- A finite graph with its own vertex type, for varying-order families. -/
structure Graph where
  V : Type*
  fin : Fintype V
  G : SimpleGraph V
  dec : DecidableRel G.Adj

namespace Graph
variable (X : Graph)
attribute [local instance] Graph.fin Graph.dec
def D := X.G.maxDegree
def w := X.G.cliqueNum
def chi := X.G.chromaticNumber.toNat
def cliqueRatio := (X.w : ℝ) / X.D
def chromaticRatio := (X.chi : ℝ) / X.D

lemma bound (m : ℕ) (hm : 1 ≤ m) (hd : 512 + 2*(256*m)^3 ≤ X.D)
    (hw : 2*(256*m)^3 * X.w ≤ X.D) : 2*m*X.chi ≤ (m+1)*X.D := by
  obtain ⟨k,c,h⟩ := uniform hm (degree_bound (G := X.G)) hd hw
  exact (Nat.mul_le_mul_left _ (ENat.toNat_le_of_le_natCast c.chromaticNumber_le)).trans h

end Graph

/-- The uniform upper limit, along any filter, for any family of finite graphs. -/
theorem asymptotic {ι : Type*} {l : Filter ι} (F : ι → Graph)
    (hd : Tendsto (fun i => (F i).D) l atTop)
    (hw : Tendsto (fun i => (F i).cliqueRatio) l (𝓝 0)) :
    ∀ b : ℝ, 1/2 < b → ∀ᶠ i in l, (F i).chromaticRatio < b := by
  intro b hb
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < 2*b-1 by linarith)
  let m := n+1
  let K := 2*(256*m)^3
  have hm : 1 ≤ m := by unfold m; omega
  have hk : (0 : ℝ) < K := by unfold K; positivity
  have em : (m:ℝ)+1 < 2*m*b := by
    have e : (0:ℝ) < n+1 := by positivity
    have := (div_lt_iff₀ e).mp hn
    unfold m
    push_cast
    linarith
  filter_upwards [hd.eventually (eventually_ge_atTop (512+K)),
    hw.eventually (gt_mem_nhds (show (0:ℝ) < 1 / K by positivity))] with i di wi
  change 512+K ≤ (F i).D at di
  have d : 0 < (F i).D := by omega
  have dr : (0:ℝ) < (F i).D := by exact_mod_cast d
  change ((F i).w : ℝ) / (F i).D < 1 / K at wi
  have a : (K:ℝ) * (F i).w < (F i).D := by
    linarith only [(div_lt_div_iff₀ dr hk).mp wi]
  have aa : K * (F i).w ≤ (F i).D := by exact_mod_cast a.le
  have r : 2*(m:ℝ)*(F i).chi ≤ ((m:ℝ)+1)*(F i).D := by
    exact_mod_cast (F i).bound m hm di aa
  apply (div_lt_iff₀ dr).mpr
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2*m by positivity)
  linarith only [r, mul_lt_mul_of_pos_right em dr]

lemma witness (n : ℕ) : ∃ X : Graph.{0}, n+1 ≤ X.D ∧ (n+1)*X.w ≤ X.D ∧ X.D < 2*X.chi := by
  obtain ⟨V,f,G,d,a,b,c⟩ := sharp (n+1) (n+1)
  exact ⟨⟨V,f,G,d⟩,a,b,c _ G.colorable_chromaticNumber_of_fintype⟩

/-- The upper limit is attained along a single sequence with sublinear clique number. -/
theorem optimal : ∃ F : ℕ → Graph.{0},
    Tendsto (fun i => (F i).D) atTop atTop ∧
    Tendsto (fun i => (F i).cliqueRatio) atTop (𝓝 0) ∧
    Tendsto (fun i => (F i).chromaticRatio) atTop (𝓝 (1/2 : ℝ)) := by
  choose F a b c using witness
  have d (i : ℕ) : (0:ℝ) < (F i).D := by
    exact_mod_cast (Nat.succ_pos i).trans_le (a i)
  have hd : Tendsto (fun i => (F i).D) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (a i)) tendsto_id
  have hw : Tendsto (fun i => (F i).cliqueRatio) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => ?_) (fun i => ?_)
    · change 0 ≤ ((F i).w : ℝ) / (F i).D
      positivity
    · apply (div_le_div_iff₀ (d i) (by positivity : 0 < (i:ℝ)+1)).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast b i
  refine ⟨F,hd,hw,tendsto_order.mpr ⟨?_,asymptotic F hd hw⟩⟩
  intro x hx
  apply Eventually.of_forall
  intro i
  refine hx.trans ((lt_div_iff₀ (d i)).mpr ?_)
  have h : ((F i).D : ℝ) < 2*(F i).chi := by exact_mod_cast c i
  linarith

end Reed
