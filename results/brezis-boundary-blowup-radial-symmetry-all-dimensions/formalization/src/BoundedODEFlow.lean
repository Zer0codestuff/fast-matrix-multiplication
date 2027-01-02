import KellerOssermanWindow
import Mathlib.Analysis.ODE.ExistUnique

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators NNReal
namespace Brezis.RadialEnergy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Global on any prescribed compact time interval for a genuinely bounded
    continuous-in-time, globally Lipschitz vector field. This is obtained
    directly from the official Picard--Lindelöf theorem with a sufficiently
    large radius, not assumed as a radial shooting principle. -/
theorem bounded_ode_flow (f : ℝ→X→X) (a b t₀ : ℝ) (ht₀ : t₀∈Icc a b)
    (x₀ : X) (r K L : ℝ≥0)
    (hK : ∀ t∈Icc a b,LipschitzWith K (f t))
    (hL : ∀ t∈Icc a b,∀ x,‖f t x‖≤L)
    (hc : ∀ x,ContinuousOn (fun t=>f t x) (Icc a b)) :
    ∃ α : X→ℝ→X,(∀ x∈closedBall x₀ r,α x t₀=x ∧
      ∀ t∈Icc a b,HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t) ∧
      ∃ L' : ℝ≥0,∀ t∈Icc a b,LipschitzOnWith L' (fun x=>α x t) (closedBall x₀ r) := by
  let d : ℝ≥0 := Real.toNNReal (max (b-t₀) (t₀-a))
  have hd : (d:ℝ)=max (b-t₀) (t₀-a) := Real.coe_toNNReal _ (by have := ht₀.2; positivity)
  let A : ℝ≥0 := r+L*d+1
  have hh : IsPicardLindelof f (⟨t₀,ht₀⟩ : Icc a b) x₀ A r L K := by
    refine ⟨fun t ht=>(hK t ht).lipschitzOnWith,fun x _=>hc x,fun t ht x _=>hL t ht x,?_⟩
    change (L:ℝ)*max (b-t₀) (t₀-a)≤(A:ℝ)-(r:ℝ)
    rw [←hd]
    simp only [A,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_one]
    linarith
  exact hh.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith

/-- If the data are bounded on an open buffer of a closed interval, the
    solution supplied by the preceding flow has true full derivatives
    on the desired closed interval, including its endpoints. -/
theorem bounded_ode_buffer_flow (f : ℝ→X→X) (a b t₀ : ℝ) (hab : a≤b) (ht₀ : t₀∈Icc a b)
    (x₀ : X) (r K L : ℝ≥0)
    (hK : ∀ t∈Icc (a-1) (b+1),LipschitzWith K (f t))
    (hL : ∀ t∈Icc (a-1) (b+1),∀ x,‖f t x‖≤L)
    (hc : ∀ x,ContinuousOn (fun t=>f t x) (Icc (a-1) (b+1))) :
    ∃ α : X→ℝ→X,(∀ x∈closedBall x₀ r,α x t₀=x ∧
      ∀ t∈Icc a b,HasDerivAt (α x) (f t (α x t)) t) ∧
      ∃ L' : ℝ≥0,∀ t∈Icc a b,LipschitzOnWith L' (fun x=>α x t) (closedBall x₀ r) := by
  have hs : Icc a b⊆Icc (a-1) (b+1) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨α,hα,L',hL'⟩ := bounded_ode_flow f (a-1) (b+1) t₀ (hs ht₀) x₀ r K L hK hL hc
  refine ⟨α,fun x hx=>⟨(hα x hx).1,?_⟩,L',fun t ht=>hL' t (hs ht)⟩
  intro t ht
  exact ((hα x hx).2 t (hs ht)).hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))

end Brezis.RadialEnergy

