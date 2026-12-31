module

public import Reed.Probes

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed.Probes

def seed : System Unit Unit where
  graph := ⊥
  probe := fun _ _ => True
  tri := by simp
  flat := by simp
  count := by
    intro s _
    by_cases h : s.Nonempty
    · obtain ⟨x,hx⟩ := h
      have eq : univ.filter (hits (fun (_ : Unit) (_ : Unit) => True) s) = univ := by
        ext p
        simp [hits]
        exact ⟨x,hx⟩
      rw [eq]
      exact card_le_univ _
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem systems (r : ℕ) :
    ∃ (V P : Type) (_ : Fintype V) (_ : Fintype P),
      Nonempty (System V P) ∧ 0 < Fintype.card P ∧
      (r+2) * Fintype.card P = 2 * Fintype.card V := by
  induction r with
  | zero => exact ⟨Unit, Unit, inferInstance, inferInstance, ⟨seed⟩, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨V,P,fv,fp,⟨S⟩,hp,h⟩ := ih
    refine ⟨System.Next V P, P × P × Bool, inferInstance, inferInstance, ⟨S.step⟩, ?_, ?_⟩
    · simp; positivity
    · simp [System.Next]
      nlinarith only [congrArg (fun x => x * Fintype.card P) h]

variable {V P : Type} [Fintype V] [Fintype P] (S : System V P)

theorem System.clique : S.graphᶜ.cliqueNum ≤ Fintype.card P := by
  obtain ⟨s,hs⟩ := S.graphᶜ.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  refine (S.count s ?_).trans (card_le_univ _)
  intro x hx y hy a
  exact ((S.graph.compl_adj x y).mp (hs.isClique hx hy a.ne)).2 a

theorem System.pairs {k : ℕ} (col : S.graphᶜ.Colorable k) : Fintype.card V ≤ 2*k := by
  obtain ⟨c⟩ := col
  have eq := card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := univ)
    (f := c) (fun _ _ => mem_univ _)
  rw [← card_univ,eq, mul_comm 2]
  refine (sumBound (n := 2) ?_).trans (by simp)
  intro a _
  let s := univ.filter fun v => c v = a
  have adj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → S.graph.Adj i j := by
    intro i hi j hj ne
    by_contra bad
    exact c.valid ((S.graph.compl_adj _ _).mpr ⟨ne,bad⟩)
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  change #s ≤ 2
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #s by omega)
  have := card_erase_add_one hx
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < #(s.erase x) by omega)
  obtain ⟨yx,ys⟩ := mem_erase.mp hy
  obtain ⟨zx,zs⟩ := mem_erase.mp hz
  exact S.tri x y z (adj x hx y ys yx.symm) (adj x hx z zs zx.symm) (adj y ys z zs ne)

end Reed.Probes

namespace Reed
open Probes

/-- Arbitrarily large maximum degree, arbitrarily small relative clique
number, and every proper coloring uses strictly more than D/2 colors. -/
theorem sharp (m N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      N ≤ G.maxDegree ∧ m * G.cliqueNum ≤ G.maxDegree ∧
      ∀ k, G.Colorable k → G.maxDegree < 2*k := by
  obtain ⟨V,P,fv,fp,⟨S⟩,hp,h⟩ := systems (4*(m+N+1))
  let G := S.graphᶜ
  let : DecidableRel G.Adj := Classical.decRel _
  have low : 2*(m+N+1)*Fintype.card P ≤ Fintype.card V := by nlinarith
  have hp' : 1 ≤ Fintype.card P := hp
  have big := Nat.mul_le_mul_left (2*(m+N+1)) hp'
  have nv : Nonempty V := Fintype.card_pos_iff.mp (by nlinarith)
  obtain ⟨d,hd⟩ := greedy (G := G) (t := G.maxDegree+1) univ (by omega)
    (fun v => by simpa using Nat.lt_succ_of_le (degree_bound (G := G) v))
  have deg : Fintype.card V ≤ 2*(G.maxDegree+1) :=
    S.pairs ⟨Coloring.mk d (fun {i j} ij => hd i (mem_univ _) j (mem_univ _) ij)⟩
  refine ⟨V,fv,G,inferInstance,?_,?_,fun k col =>
    lt_of_lt_of_le G.maxDegree_lt_card_verts (S.pairs col)⟩
  · omega
  · refine (Nat.mul_le_mul_left m S.clique).trans ?_
    nlinarith

end Reed
