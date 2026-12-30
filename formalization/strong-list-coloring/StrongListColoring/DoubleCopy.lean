module
public import StrongListColoring.Vandermonde

/-! The second proof of the modular certificate, using the regular double copy. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset Equiv
open scoped Classical
variable {K V W B : Type*} [Field K] [Fintype V] [Fintype W] [Fintype B] {p n : ℕ}

theorem Ore.map (i : V ↪ W) {G : SimpleGraph V} (h : Ore G p) : Ore (G.map i) p := by
  intro u v huv
  obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i G u v).mp huv
  rw [SimpleGraph.degree_map_apply,SimpleGraph.degree_map_apply]
  exact h x y hxy

theorem embedded_dvd (i : V ↪ W) (G : SimpleGraph V) :
    rename i (P K G) ∣ P K (G.map i) := by
  have he (F : SimpleGraph W) (h : F = G.map i) : F.edgeFinset = G.edgeFinset.map i.sym2Map := by
    ext e
    rw [SimpleGraph.mem_edgeFinset,h,SimpleGraph.edgeSet_map,Set.mem_image,mem_map]
    simp only [SimpleGraph.mem_edgeFinset]
  rw [P,P,graphPoly,graphPoly,he _ rfl,prod_map,map_prod]
  apply prod_dvd_prod_of_dvd
  intro e _
  have hh : s(i (ends e).1, i (ends e).2) =
      s((ends (i.sym2Map e)).1,(ends (i.sym2Map e)).2) := by
    rw [ends_eq,← Sym2.map_mk,ends_eq]; rfl
  rw [Sym2.eq_iff] at hh
  rw [map_sub,rename_X,rename_X]
  rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂]; exact ⟨-1, by ring⟩

def doubledLayout (σ : Perm (B × Fin n)) :
    (B ⊕ B) × Fin n ≃ (B × Fin n) ⊕ (B × Fin n) :=
  (sumProdDistrib B B (Fin n)).trans (Equiv.sumCongr (Equiv.refl _) σ)

omit [Fintype V] in
theorem left_cliques_dvd (σ : Perm (B × Fin n)) :
    cliques K B (B × Fin n) n ∣ H K (doubledLayout σ) := by
  rw [H,Fintype.prod_sum_type]
  exact dvd_mul_right _ _

theorem double_divisibility [Fact p.Prime] (G : SimpleGraph V)
    (part : V → B) (i : V ↪ B × Fin (p-1)) (hi : ∀ v, (i v).1 = part v)
    (R : List ((B × Fin (p-1)) × (B × Fin (p-1)))) (σ : Perm (B × Fin (p-1))) :
    rename (injectLeft (B × Fin (p-1)) i) (P (ZMod p) (G ⊔ partitionCliques part)) ∣
      Γ (G.map i) p R * H (ZMod p) (doubledLayout σ) := by
  let U := B × Fin (p-1)
  let j := injectLeft U i
  have hu := map_dvd (rename j) (union_dvd (K := ZMod p) G (partitionCliques part))
  rw [map_mul] at hu
  refine hu.trans (mul_dvd_mul ?_ ((clique_dvd part i hi).trans (left_cliques_dvd σ)))
  have he := map_dvd (rename (Sum.inl : U → U ⊕ U)) (embedded_dvd (K := ZMod p) i G)
  rw [rename_rename] at he
  exact he.trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))

/-- The prescribed first layout and an arbitrary second layout. Padding is removed
by polynomial divisibility, including when a graph edge is also a clique edge. -/
theorem primeOreViaDual (G : SimpleGraph V) (part : V → B)
    (hp : p.Prime) (ho : 2 < p) (hG : Ore G p) (hpart : PartsFit part (p-1))
    (σ : Perm (B × Fin (p-1))) :
    ∃ t, (P (ZMod p) (G ⊔ partitionCliques part)).coeff t ≠ 0 ∧ ∀ v, t v ≤ p-2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi⟩ := embed_parts part hpart
  obtain ⟨R,_,_,_,_,hc⟩ := doubleCopyCentral (G.map i) ho (hG.map i) (doubledLayout σ)
  obtain ⟨t,ht,hle⟩ := descendCoefficient _ _ _ (double_divisibility G part i hi R σ) _ hc
  exact ⟨t,ht,hle⟩

end StrongListColoring
