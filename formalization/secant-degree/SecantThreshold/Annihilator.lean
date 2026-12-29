import SecantThreshold.Flattening
import Mathlib.Data.Sym.Card

noncomputable section
namespace SecantThreshold
open SecantDegree Finset Equiv
open scoped Classical

variable {b t d : ℕ}

abbrev Cell (d : ℕ) := BasisIdx (cube d)
abbrev Counts (d k : ℕ) := _root_.Sym (Cell d) k
abbrev Margins (d k : ℕ) := Fin 3 → _root_.Sym (Fin d) k

private def bag {σ : Type} {k : ℕ} (x : Fin k → σ) : _root_.Sym σ k :=
  ⟨univ.val.map x, by simp⟩

private theorem bag_onto {σ : Type} {k : ℕ} : Function.Surjective (@bag σ k) := by
  intro s
  let e := Fintype.equivOfCardEq (α := Fin k) (β := s.val.ToType)
    (by rw [Fintype.card_fin,Multiset.card_coe,s.property])
  refine ⟨fun i => (e i).fst,Subtype.ext ?_⟩
  change univ.val.map ((fun j : s.val.ToType => j.fst) ∘ e) = s.val
  rw [← Multiset.map_map,Multiset.map_univ_val_equiv]
  exact (Multiset.map_univ s.val id).trans (Multiset.map_id _)

private def margins (x : Fin b → Cell d) : Margins d b :=
  fun i => bag (fun j => x j i)

private def joinCounts (x : Fin b → Cell d) (y : Counts d t) : Counts d (b+t) :=
  ⟨(bag x).val + y.val, by rw [Multiset.card_add,(bag x).property,y.property]⟩

/-- Coefficients of a repeated pure direction in the first b slots. -/
def constraints (d b t : ℕ) :
    (Counts d (b+t) → ℂ) →ₗ[ℂ] ((Margins d b × Counts d t) → ℂ) where
  toFun F h := ∑ x : Fin b → Cell d with margins x = h.1, F (joinCounts x h.2)
  map_add' := by intro F G; funext h; simp [sum_add_distrib]
  map_smul' := by intro c F; funext h; simp [Finset.mul_sum]

private def polar {p : ℕ} (F : Counts d p → ℂ) : Form (cube d) (Fin p) :=
  fun x => F (bag fun j i => x i j)

private theorem repeated {F : Counts d (b+t) → ℂ} (h : constraints d b t F = 0)
    (y : Counts d t) (v : Factors (cube d)) :
    ∑ x : Fin b → Cell d, F (joinCounts x y) * ∏ j, rankOne v (x j) = 0 := by
  let g (m : Margins d b) := ∏ i, ((m i).val.map (v i)).prod
  have he (x : Fin b → Cell d) : ∏ j, rankOne v (x j) = g (margins x) := by
    unfold rankOne g
    rw [prod_comm]
    exact prod_congr rfl fun i _ => by
      rw [prod_eq_multiset_prod]
      simp only [margins,bag,Multiset.map_map,Function.comp_def]
  rw [← sum_fiberwise univ margins]
  apply sum_eq_zero
  intro m _
  rw [sum_congr rfl (g := fun x => F (joinCounts x y) * g m)
    (fun x hx => by rw [he,(mem_filter.mp hx).2]),← Finset.sum_mul]
  exact mul_eq_zero_of_left (congrFun h (m,y)) _

private def splitWords (e : Fin b ⊕ Fin t ≃ Fin (b+t)) :
    (Fin b → Cell d) × (Fin t → Cell d) ≃ Word (cube d) (Fin (b+t)) where
  toFun z i j := Sum.elim z.1 z.2 (e.symm j) i
  invFun x := (fun j i => x i (e (Sum.inl j)),fun j i => x i (e (Sum.inr j)))
  left_inv := by
    rintro ⟨x,y⟩
    ext <;> simp
  right_inv := by
    intro x
    funext i j
    obtain ⟨a|a,rfl⟩ := e.surjective j <;> simp

private theorem kernel_killed {F : Counts d (b+t) → ℂ} (h : constraints d b t F = 0) :
    Killed b (polar F) := by
  intro S hs v w
  let u := Fintype.equivOfCardEq (α := Fin b) (β := ↥S) (by simp [hs])
  let r := Fintype.equivOfCardEq (α := Fin t) (β := {j // j ∉ S})
    (by rw [Fintype.card_subtype_compl (fun j => j ∈ S),Fintype.card_coe,hs];simp)
  let e : Fin b ⊕ Fin t ≃ Fin (b+t) := (sumCongr u r).trans (sumCompl (· ∈ S))
  have hl (j) : e (Sum.inl j) ∈ S := (u j).property
  have hr (j) : e (Sum.inr j) ∉ S := (r j).property
  let w' := fun j => if j ∈ S then rankOne v else w j
  let g := fun x : Word (cube d) (Fin (b+t)) => polar F x * ∏ j, w' j (fun i => x i j)
  have he : ml (polar F) w' = ∑ x, g x := by
    unfold ml g
    apply sum_congr _ (fun _ _ => rfl)
    exact congrArg (@univ _) (Subsingleton.elim _ _)
  suffices hh : ml (polar F) w' = 0 by
    convert hh using 2
    funext j
    unfold w'
    split <;> simp_all
  rw [he,← Equiv.sum_comp (splitWords (d := d) e),Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro y _
  let c := ∏ j, w (e (Sum.inr j)) (y j)
  rw [← zero_mul c,← repeated h (bag y) v,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have eq : polar F (splitWords e (x,y)) = F (joinCounts x (bag y)) := by
    unfold polar
    apply congrArg F
    apply Subtype.ext
    change univ.val.map (fun j i => splitWords e (x,y) i j) =
      univ.val.map x + univ.val.map y
    rw [← Multiset.map_univ_val_equiv e,Multiset.map_map]
    change Multiset.map _ (Multiset.map Sum.inl univ.val + Multiset.map Sum.inr univ.val) = _
    rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]
    simp [splitWords,Function.comp_def]
  unfold g w'
  rw [eq,← Equiv.prod_comp e,Fintype.prod_sum_type,mul_assoc]
  simp [splitWords,hl,hr,c]

theorem annihilator_of_dimension_gap (d b t : ℕ)
    (h : (d+b-1).choose b ^ 3 * (d^3+t-1).choose t < (d^3+(b+t)-1).choose (b+t)) :
    ∃ f : Form (cube d) (Fin (b+t)), Diag univ f ∧ f ≠ 0 ∧ Killed b f := by
  have hc : Fintype.card (Cell d) = d^3 := by
    simp [Cell,BasisIdx,cube,Fintype.card_pi]
  have hl : Module.finrank ℂ ((Margins d b × Counts d t) → ℂ) <
      Module.finrank ℂ (Counts d (b+t) → ℂ) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_prod]
    simpa [Margins,Counts,Fintype.card_fun,Sym.card_sym_eq_choose,hc] using h
  obtain ⟨F,hF,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := constraints d b t) hl)
  refine ⟨polar F,?_,?_,kernel_killed hF⟩
  · intro p _ x
    unfold polar
    apply congrArg F
    apply Subtype.ext
    change univ.val.map ((fun j i => x i j) ∘ p) = univ.val.map (fun j i => x i j)
    rw [← Multiset.map_map,Multiset.map_univ_val_equiv]
  · intro e
    apply ne
    funext s
    obtain ⟨x,rfl⟩ := bag_onto s
    exact congrFun e (fun i j => x j i)
end SecantThreshold
