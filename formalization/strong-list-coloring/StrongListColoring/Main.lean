module
public import StrongListColoring.Graphs
public import Mathlib.Data.Nat.Prime.Infinite

/-! Prime Ore-degree, exact strong 2Δ and least-prime bounds. -/
@[expose] public section
noncomputable section
namespace StrongListColoring

open MvPolynomial Finset
open scoped Classical
variable {V B : Type*} [Fintype V] [Fintype B] {p Δ : ℕ}

def Ore (G : SimpleGraph V) (p : ℕ) :=
  ∀ u v, G.Adj u v → G.degree u + G.degree v < p

theorem Ore.degree {G : SimpleGraph V} (h : Ore G p) (v : V) : G.degree v ≤ p-2 := by
  by_cases hv : 0 < G.degree v
  · obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp hv
    have := h v w hw
    have := hw.degree_pos_right
    omega
  omega

/-- A certificate for the simple union, after restriction from the doubled padded slots. -/
theorem primeOreCoefficient (G : SimpleGraph V) (part : V → B)
    (hp : p.Prime) (ho : 2 < p) (hG : Ore G p) (hpart : PartsFit part (p-1)) :
    ∃ t, (P (ZMod p) (G ⊔ partitionCliques part)).coeff t ≠ 0 ∧ ∀ v, t v ≤ p-2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let U := B × Fin (p-1)
  obtain ⟨i,hi⟩ := embed_parts part hpart
  let j : V ↪ U ⊕ U := injectLeft U i
  let d := degrees G.edgeFinset (mappedEnds j)
  have he (v : V) : d (j v) = G.degree v := degrees_mapped G j v
  have hL (x : U) : d (.inl x) ≤ p-2 := by
    by_cases h : ∃ v, x = i v
    · obtain ⟨v,rfl⟩ := h
      exact (he v).le.trans (hG.degree v)
    push Not at h
    exact (degrees_outside G j (.inl x) (fun v => (Sum.inl_injective.ne_iff.mpr (h v)))).le.trans
      (Nat.zero_le _)
  have hR (x : U) : d (.inr x) = 0 := degrees_outside G j _ (fun _ => Sum.inr_ne_inl)
  have hloop : ∀ e ∈ G.edgeFinset, (mappedEnds j e).1 ≠ (mappedEnds j e).2 :=
    fun e h => j.injective.ne (edge_adj G h).ne
  have hore : ∀ e ∈ G.edgeFinset, d (mappedEnds j e).1 + d (mappedEnds j e).2 < p := by
    intro e h
    simp only [mappedEnds, he]
    exact hG _ _ (edge_adj G h)
  obtain ⟨hb,hs,hn⟩ := graphProduct_survives G.edgeFinset _ hloop hore
  rw [← rename_P] at hb hs hn
  obtain ⟨t,ht,htL⟩ := paddedCoefficient ho (show p-1+1 = p by omega) hL hR hb hs hn
  have hdiv : rename j (P (ZMod p) (G ⊔ partitionCliques part)) ∣
      (verticals (ZMod p) d (p-2) univ * rename j (P (ZMod p) G)) *
      cliques (ZMod p) B U (p-1) := by
    have h := map_dvd (rename j) (union_dvd (K := ZMod p) G (partitionCliques part))
    rw [map_mul] at h
    exact h.trans (mul_dvd_mul (dvd_mul_left _ _) (clique_dvd part i hi))
  obtain ⟨r,hr,hle⟩ := descendCoefficient j _ _ hdiv t ht
  exact ⟨r,hr,fun v => (hle v).trans (htL (i v)).le⟩

def Certificate (G : SimpleGraph V) (p k : ℕ) : Prop :=
  ∃ t, (P (ZMod p) G).coeff t ≠ 0 ∧ (P ℤ G).coeff t ≠ 0 ∧ ∀ v, t v < k

def Colorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ u v, G.Adj u v → c u ≠ c v

def Conclusion (C : Type*) (G : SimpleGraph V) (p k : ℕ) : Prop :=
  Certificate G p k ∧ ATBound G k ∧ Choosable C G k ∧ Colorable G k

/-- Prime Ore-degree theorem for arbitrary finite partitions and arbitrary color types. -/
theorem primeOre (C : Type*) (G : SimpleGraph V) (part : V → B)
    (hp : p.Prime) (ho : 2 < p) (hG : Ore G p) (hpart : PartsFit part (p-1)) :
    Conclusion C (G ⊔ partitionCliques part) p (p-1) := by
  obtain ⟨t,ht,hle⟩ := primeOreCoefficient G part hp ho hG hpart
  have hk (v) : t v < p-1 := by have := hle v; omega
  obtain ⟨hz,ha,hl⟩ := consequences C ht hk
  obtain ⟨c,_,hc⟩ := listColoring_of_coeff (Fin (p-1)) hz hk (fun _ => univ) (by simp)
  exact ⟨⟨t,ht,hz,hk⟩,ha,hl,⟨c,hc⟩⟩

/-- The palette and allowed part width are both exactly p-1. -/
theorem nextPrime (C : Type*) (G : SimpleGraph V) (part : V → B) (hΔ : 1 ≤ Δ)
    (hG : ∀ v, G.degree v ≤ Δ) (hp : p.Prime) (h : 2*Δ < p)
    (hpart : PartsFit part (p-1)) : Conclusion C (G ⊔ partitionCliques part) p (p-1) := by
  refine primeOre C G part hp (by omega) ?_ hpart
  intro u v _
  have := hG u
  have := hG v
  omega

/-- Exact strong 2Δ bound at every prime endpoint. -/
theorem strongTwoDelta (C : Type*) (G : SimpleGraph V) (part : V → B) (hΔ : 1 ≤ Δ)
    (hG : ∀ v, G.degree v ≤ Δ) (hp : (2*Δ+1).Prime)
    (hpart : PartsFit part (2*Δ)) : Conclusion C (G ⊔ partitionCliques part) (2*Δ+1) (2*Δ) :=
  nextPrime C G part hΔ hG hp (by omega) hpart

def leastPrimeAbove (n : ℕ) := Nat.find (Nat.exists_infinite_primes (n+1))

theorem leastPrimeAbove_spec (n : ℕ) :
    n < leastPrimeAbove n ∧ (leastPrimeAbove n).Prime ∧
    ∀ q, n < q → q.Prime → leastPrimeAbove n ≤ q := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (n+1))
  exact ⟨h.1,h.2,fun q hq hprime => Nat.find_min' _ ⟨hq,hprime⟩⟩

theorem leastPrimeBound (C : Type*) (G : SimpleGraph V) (part : V → B) (hΔ : 1 ≤ Δ)
    (hG : ∀ v, G.degree v ≤ Δ) (hpart : PartsFit part (leastPrimeAbove (2*Δ)-1)) :
    Conclusion C (G ⊔ partitionCliques part) (leastPrimeAbove (2*Δ)) (leastPrimeAbove (2*Δ)-1) :=
  nextPrime C G part hΔ hG (leastPrimeAbove_spec _).2.1 (leastPrimeAbove_spec _).1 hpart

end StrongListColoring
