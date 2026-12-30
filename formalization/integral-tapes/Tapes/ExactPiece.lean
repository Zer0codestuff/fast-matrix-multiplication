module
public import Tapes.Avoid

/-! Separation by a second diagonal specialization prevents hidden relations in low degrees. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Filter Module Matrix
variable {n d : ℕ}

namespace Roots
variable (p : Roots K)
theorem mass_left (d i j : ℕ) : p.chart.mass 0 d i j ≠ 0 := by
  simp only [Chart.mass,powers,p.left_fst,p.left_snd,sub_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero p.chart.cubic_ne (pow_ne_zero _ p.chart.scalar_ne))
    (mul_ne_zero (pow_ne_zero _ (p.ne _)) (pow_ne_zero _ (p.ne _))))
    (mul_ne_zero (pow_ne_zero _ (p.ne _)) (pow_ne_zero _ (p.ne _)))
theorem mass_right (d i j : ℕ) : p.chart.right.mass 0 d i j ≠ 0 := by
  simp only [Chart.mass,powers,p.right_fst,p.right_snd,sub_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero p.chart.right.cubic_ne
    (pow_ne_zero _ p.chart.right.scalar_ne))
    (mul_ne_zero (pow_ne_zero _ (p.ne _)) (pow_ne_zero _ (p.ne _))))
    (mul_ne_zero (pow_ne_zero _ (p.ne _)) (pow_ne_zero _ (p.ne _)))
theorem mass_rev (d i j : ℕ) : p.chart.reverse.mass 0 d i j ≠ 0 := by
  simp only [Chart.mass,powers,p.rev_fst,p.rev_snd,one_pow,mul_one]
  exact mul_ne_zero p.chart.reverse.cubic_ne (pow_ne_zero _ p.chart.reverse.scalar_ne)
end Roots

namespace Fixed
variable {P : Batch L n} (H : Fixed O P) [Infinite (Red O)]
include H

theorem no_rep (g : Grid n d) : rep (Red O) g ∉ red O (rels P.total d) := by
  rintro ⟨x,hx,e⟩
  obtain ⟨p,A,⟨N⟩⟩ := useful H
  have E := N.run_drops (RingHom.id _) (RingHom.id _) (fun _ => rfl) (t:=0) Falls.zero e
  rw [N.read_zero _ _ hx,rep,Chart.tree_value] at E
  have hz : p.chart.vector 0 d g.2.1 g.2.2 = 0 := by
    ext i
    have e' := (E (i,g.1)).unique Falls.zero
    simpa [wing] using e'
  have he := p.chart.vector_mass 0 g.2.1 g.2.2 (Nat.le_of_lt_succ g.2.1.isLt)
    (Nat.le_of_lt_succ g.2.2.isLt)
  rw [hz] at he
  exact p.mass_left _ _ _ (by rw [← he]; simp [quad])

variable [IsAlgClosed L]
omit [Infinite (Red O)] in
theorem persists : ∀ᶠ δ in slow O, Fixed O ((labels n).change δ P) := by
  have ha := active_change (w:=labels n) H.left.1 H.left.2.1 (fun _ hd => (label_inj hd).1)
  have hb := active_change (w:=(labels n).flip) H.right.1 H.right.2.1 (fun _ hd => (label_inj hd).2)
  filter_upwards [ha,hb,slow_small O] with δ a b e
  exact ⟨a,by rw [Weight.flip_change]; exact b,
    fun x t => mul_ne_zero (zpow_ne_zero _ e.1) (H.nonzero x t),H.small⟩

theorem exact_reduction (hd : d ≤ 64) :
    red O (rels P.total d) = (grid (Red O) n d).ker := by
  have h := (grid_kernel _ _ _).trans (rels_red H.left.1 d)
  let S := (red O (rels P.total d)).map (grid (Red O) n d)
  have he : leading S (labels n).key = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro g hg
    have e := (labels n).pure_rel (rels P.total d)
      (fun δ => rels ((labels n).change δ P).total d) h
      (fun δ hd _ hv => (labels n).preserves_total δ P hd hv) (label_inj hd).1 g hg
    obtain ⟨x,hx,ex⟩ := H.small
    obtain ⟨δ,f,k⟩ := slow_pick ex hx (H.persists.and e)
    exact f.no_rep g k
  have dim := leading_card S (labels n).key
  rw [he,card_empty] at dim
  have hu : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero dim)
  refine le_antisymm (fun v hv => ?_) h
  have k : grid (Red O) n d v ∈ S := ⟨v,hv,rfl⟩
  rw [hu,Submodule.mem_bot] at k
  exact k
end Fixed
end Tapes.Rect
