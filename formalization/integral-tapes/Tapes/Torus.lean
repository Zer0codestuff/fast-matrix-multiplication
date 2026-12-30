module
public import Tapes.Slow

/-! Simultaneous monomial specialization of the two systems through any fixed list of degrees. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Filter Module
variable {n d : ℕ}

theorem Falls.sign' (i : Bit) : Falls O (sign L i) (sign (Red O) i) := by
  unfold sign
  split
  · exact .one
  · exact Falls.one.neg

theorem Links.jump {r : Raw L I d} {s : Raw (Red O) I d} [Fintype I] (h : Links O r s) (x : Ax) :
    Links O (Rect.jump x r) (Rect.jump x s) :=
  (h.tick (turn x)).smul ((Falls.sign' x.1).mul (Falls.sign' x.2))

theorem Links.tree' (h : Fin n) (i j : ℕ) :
    Links O (tree L h d i j) (tree (Red O) h d i j) := by
  induction d generalizing i j with
  | zero => exact (Links.pin' _).smul (Falls.sign' _)
  | succ k ih => rw [tree,tree]; exact (ih _ _).jump _

theorem Links.rep' (g : Grid n d) : Links O (rep L g) (rep (Red O) g) := Links.tree' _ _ _

namespace Weight
variable (w : Weight n) {P : Batch L n}

theorem formula (δ : L) (hd : δ ≠ 0) (v : Grid n d → L) (g : Grid n d) :
    δ ^ (-(w.key g + w.offset d)) • w.action δ d (send (rep L) v) =
    send (rep L) (fun j => δ ^ (w.key j - w.key g) * v j) := by
  simp only [send_apply,map_sum,map_smul,w.action_rep δ hd,Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm,mul_comm (v j),← zpow_add₀ hd]
  rw [show -(w.key g + w.offset d) + (w.key j + w.offset d) = w.key j - w.key g by ring]

variable [IsAlgClosed L]

theorem pure_rel (S : Space L (Word (Lane n) d)) (U : L → Space L (Word (Lane n) d))
    (hk : (grid (Red O) n d).ker ≤ red O S)
    (hu : ∀ δ, δ ≠ 0 → ∀ v ∈ S, w.action δ d v ∈ U δ)
    (hw : Function.Injective (w.key (d:=d))) (g : Grid n d)
    (hg : g ∈ leading ((red O S).map (grid (Red O) n d)) w.key) :
    ∀ᶠ δ in slow O, rep (Red O) g ∈ red O (U δ) := by
  obtain ⟨a,ha,hg,hz⟩ := (mem_filter.mp hg).2
  obtain ⟨v,hv⟩ := Links.lift a
  have he : grid (Red O) n d (send (rep (Red O)) a) = a := by
    simp only [send_apply,map_sum,map_smul,grid_rep,rebuild]
  have H : send (rep (Red O)) a ∈ red O S := by
    have E := Submodule.comap_map_eq (grid (Red O) n d) (red O S)
    rw [sup_eq_left.mpr hk] at E
    rw [← E,Submodule.mem_comap,he]; exact ha
  obtain ⟨x,hx,ex⟩ := H
  have he' : Links O (x - send (rep L) v) 0 := by
    simpa only [sub_self] using ex.sub (hv.send Links.rep')
  let k := -(w.key g + w.offset d)
  filter_upwards [slow_action w k he',slow_sum hv w.key hw hg hz,slow_small O] with δ e f hd
  refine ⟨δ ^ k • w.action δ d x,(U δ).smul_mem _ (hu δ hd.1 x hx),?_⟩
  have ep := f.send Links.rep'
  rw [send_pin, ← w.formula δ hd.1 v g] at ep
  change Links O (δ^k • w.action δ d (send (rep L) v)) _ at ep
  have u := e.add ep
  rw [zero_add,map_sub,smul_sub,sub_add_cancel] at u
  exact u

theorem pure (h : Batch.Approaches O P)
    (hw : Function.Injective (w.key (d:=d))) (g : Grid n d)
    (hg : g ∈ leading (shadow O P d) w.key) :
    ∀ᶠ δ in slow O, pin g ∈ shadow O (w.change δ P) d := by
  have E := w.pure_rel (rels P.cols d) (fun δ => rels (w.change δ P).cols d)
    ((grid_kernel _ _ _).trans (Batch.initial h _))
    (fun δ hd _ hv => w.preserves δ P hd hv) hw g hg
  exact E.mono fun _ e => ⟨_,e,grid_rep _⟩

theorem approaches (h : Batch.Approaches O P) :
    ∀ᶠ δ in slow O, Batch.Approaches O (w.change δ P) := by
  unfold Batch.Approaches
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have H := h x i j
  by_cases he : i.1 = x.1 ∧ i.2 = j.2 ∧ j.1 = x.2
  · have ez : w.first x + w.second i + w.third j = 0 := by
      rw [first,second,third,he.1,he.2.1,he.2.2]
      ring
    filter_upwards [slow_small O] with δ hd
    rw [w.total δ P hd.1,ez,zpow_zero,one_mul]
    exact H
  simp only [target,Matrix.of_apply,ite_eq_right he] at H ⊢
  filter_upwards [slow_pow H (w.first x + w.second i + w.third j),slow_small O] with δ f hd
  rw [w.total δ P hd.1]; exact f

theorem splits (h : Batch.Approaches O P) (hw : Function.Injective (w.key (d:=d))) :
    ∀ᶠ δ in slow O, Split (shadow O (w.change δ P) d) := by
  have e : ∀ᶠ δ in slow O, ∀ g, g ∈ leading (shadow O P d) w.key →
      pin g ∈ shadow O (w.change δ P) d :=
    eventually_all.mpr fun g => eventually_imp_distrib_left.mpr fun hg => w.pure h hw g hg
  filter_upwards [e,w.approaches h,slow_small O] with δ H ha hd
  apply split_of_size
  have he := shadow_dim ha d
  rw [w.piece_eq δ P hd.1] at he
  have he' := (Nat.add_right_cancel (he.trans (shadow_dim h d).symm))
  rw [he']
  exact (leading_card _ w.key).trans (card_le_card fun i hi => marked.mpr (H i hi))
end Weight
end Tapes.Rect
