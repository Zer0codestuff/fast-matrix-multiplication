import Mathlib

namespace Tuza

open Finset

/-- `k+1` is the arity; class `i` has `i.val+2` vertices. The vertex
with second coordinate zero is distinguished. -/
abbrev Vertex (k : ℕ) := Σ i : Fin (k+1), Fin (i.val+2)
abbrev Transversal (k : ℕ) := (i : Fin (k+1)) → Fin (i.val+2)

def zeroT (k : ℕ) : Transversal k := fun _ => 0

def sparseRoles {k : ℕ} (t : Transversal k) : Prop :=
  ∀ i j, t i = 0 → t j = 0 → i = j

def valid {k : ℕ} (t : Transversal k) : Prop := sparseRoles t ∨ t = zeroT k

noncomputable def edgeOf {k : ℕ} (t : Transversal k) : Finset (Vertex k) :=
  Finset.univ.image (fun i : Fin (k+1) => (⟨i,t i⟩ : Vertex k))

noncomputable def pattern (k : ℕ) : Finset (Finset (Vertex k)) := by
  classical
  exact (Finset.univ.filter (fun t : Transversal k => valid t)).image edgeOf

@[simp] theorem mem_edgeOf {k : ℕ} (t : Transversal k) (v : Vertex k) :
    v ∈ edgeOf t ↔ v.2 = t v.1 := by
  classical
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    have he : i = v.1 := congrArg Sigma.fst hi
    subst i
    exact (Sigma.mk.inj_iff.mp hi).2.eq.symm
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨v.1, Finset.mem_univ _, ?_⟩
    cases v with
    | mk i x => simp_all

@[simp] theorem card_edgeOf {k : ℕ} (t : Transversal k) : (edgeOf t).card = k+1 := by
  classical
  rw [edgeOf, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Sigma.fst h

theorem edgeOf_injective {k : ℕ} : Function.Injective (@edgeOf k) := by
  classical
  intro t s h
  funext i
  have hm : (⟨i,t i⟩ : Vertex k) ∈ edgeOf t := (mem_edgeOf t _).2 rfl
  rw [h] at hm
  exact (mem_edgeOf s _).1 hm

@[simp] theorem mem_pattern {k : ℕ} (e : Finset (Vertex k)) :
    e ∈ pattern k ↔ ∃ t : Transversal k, valid t ∧ edgeOf t = e := by
  classical
  simp [pattern]

theorem valid_zero (k : ℕ) : valid (zeroT k) := Or.inr rfl

theorem pattern_nonempty (k : ℕ) : (pattern k).Nonempty :=
  ⟨edgeOf (zeroT k), (mem_pattern _).2 ⟨zeroT k, valid_zero k, rfl⟩⟩

/-- The pattern consists of actual r-sets. -/
theorem pattern_uniform {k : ℕ} {e : Finset (Vertex k)} (he : e ∈ pattern k) :
    e.card = k+1 := by
  obtain ⟨t, -, rfl⟩ := (mem_pattern e).1 he
  exact card_edgeOf t

/-- A non-special sparse-role transversal meets the all-role edge in at most one vertex. -/
theorem special_inter_card_le_one {k : ℕ} {t : Transversal k} (ht : sparseRoles t) :
    (edgeOf (zeroT k) ∩ edgeOf t).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro x hx y hy
  have hx0 : x.2 = 0 := (mem_edgeOf _ _).1 (Finset.mem_inter.mp hx).1
  have hy0 : y.2 = 0 := (mem_edgeOf _ _).1 (Finset.mem_inter.mp hy).1
  have hx' := (mem_edgeOf t _).1 (Finset.mem_inter.mp hx).2
  have hy' := (mem_edgeOf t _).1 (Finset.mem_inter.mp hy).2
  have hi : x.1 = y.1 := ht x.1 y.1 (hx'.symm.trans hx0) (hy'.symm.trans hy0)
  cases x with
  | mk i a =>
    cases y with
    | mk j b =>
      dsimp at hx0 hy0 hi
      subst j
      simp [hx0,hy0]

/-- Select a different ordinary vertex in a part of size at least three. -/
noncomputable def changed {k : ℕ} (t : Transversal k) (i : Fin (k+1)) (hi : 1 ≤ i.val) :
    Transversal k := by
  classical
  exact Function.update t i (if t i = 1 then ⟨2, by omega⟩ else 1)

theorem changed_nonzero {k : ℕ} (t : Transversal k) (i : Fin (k+1)) (hi : 1 ≤ i.val) :
    changed t i hi i ≠ 0 := by
  classical
  simp [changed]
  split <;> simp

theorem changed_ne {k : ℕ} (t : Transversal k) (i : Fin (k+1)) (hi : 1 ≤ i.val) :
    changed t i hi i ≠ t i := by
  classical
  simp [changed]
  split
  · rename_i h
    rw [h]
    simp
  · rename_i h
    exact Ne.symm h

theorem changed_other {k : ℕ} (t : Transversal k) (i j : Fin (k+1)) (hi : 1 ≤ i.val) (hj : j ≠ i) :
    changed t i hi j = t j := by
  classical
  simp [changed, hj]

theorem changed_sparse {k : ℕ} {t : Transversal k} (ht : sparseRoles t)
    (i : Fin (k+1)) (hi : 1 ≤ i.val) : sparseRoles (changed t i hi) := by
  intro j l hj hl
  have hji : j ≠ i := by
    intro h
    subst j
    exact changed_nonzero t i hi hj
  have hli : l ≠ i := by
    intro h
    subst l
    exact changed_nonzero t i hi hl
  exact ht j l ((changed_other t i j hi hji).symm.trans hj)
    ((changed_other t i l hi hli).symm.trans hl)

theorem changed_inter_ge_two {k : ℕ} (hk : 2 ≤ k) (t : Transversal k)
    (i : Fin (k+1)) (hi : 1 ≤ i.val) :
    2 ≤ (edgeOf t ∩ edgeOf (changed t i hi)).card := by
  classical
  let S : Finset (Fin (k+1)) := Finset.univ.erase i
  have hcard : S.card = k := by simp [S]
  have sub : S.image (fun j => (⟨j,t j⟩ : Vertex k)) ⊆ edgeOf t ∩ edgeOf (changed t i hi) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact Finset.mem_inter.mpr ⟨(mem_edgeOf _ _).2 rfl,
      (mem_edgeOf _ _).2 (changed_other t i j hi hji).symm⟩
  have hinj : Function.Injective (fun j : Fin (k+1) => (⟨j,t j⟩ : Vertex k)) := by
    intro a b h
    exact congrArg Sigma.fst h
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective S hinj, hcard] at h
  exact hk.trans h

/-- Every valid non-special edge has a distinct edge sharing at least two vertices. -/
theorem nonspecial_overlap {k : ℕ} (hk : 2 ≤ k) {t : Transversal k}
    (ht : valid t) (hn : t ≠ zeroT k) :
    ∃ s : Transversal k, valid s ∧ edgeOf s ≠ edgeOf t ∧
      2 ≤ (edgeOf t ∩ edgeOf s).card := by
  classical
  have hs : sparseRoles t := ht.resolve_right hn
  let i : Fin (k+1) := ⟨1,by omega⟩
  have hi : 1 ≤ i.val := by simp [i]
  refine ⟨changed t i hi, Or.inl (changed_sparse hs i hi), ?_, changed_inter_ge_two hk t i hi⟩
  intro he
  have ht' := edgeOf_injective he
  exact changed_ne t i hi (congrFun ht' i)

/-- Transversal with only class i distinguished; all other parts use label 1. -/
def oneRole {k : ℕ} (i : Fin (k+1)) : Transversal k :=
  fun j => if j = i then 0 else 1

theorem oneRole_sparse {k : ℕ} (i : Fin (k+1)) : sparseRoles (oneRole i) := by
  intro j l hj hl
  have hj' : j = i := by
    by_contra h
    simp [oneRole,h] at hj
  have hl' : l = i := by
    by_contra h
    simp [oneRole,h] at hl
  exact hj'.trans hl'.symm

theorem oneRole_ne_zero {k : ℕ} (hk : 2 ≤ k) (i : Fin (k+1)) : oneRole i ≠ zeroT k := by
  have hcard : 1 < Fintype.card (Fin (k+1)) := by simp; omega
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  intro h
  have he := congrFun h j
  simp [oneRole,zeroT,hj] at he

theorem special_has_overlap {k : ℕ} (hk : 2 ≤ k) :
    ∃ s : Transversal k, valid s ∧ edgeOf s ≠ edgeOf (zeroT k) ∧
      1 ≤ (edgeOf (zeroT k) ∩ edgeOf s).card := by
  classical
  let i : Fin (k+1) := 0
  let s := oneRole i
  refine ⟨s, Or.inl (oneRole_sparse i), ?_, ?_⟩
  · exact fun h => oneRole_ne_zero hk i (edgeOf_injective h)
  · rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    refine ⟨(⟨i,0⟩ : Vertex k), Finset.mem_inter.mpr ⟨(mem_edgeOf _ _).2 rfl, ?_⟩⟩
    exact (mem_edgeOf _ _).2 (by simp [s,oneRole])

noncomputable def edgeDensity {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (e : Finset α) : ℕ :=
  (F.erase e).sup (fun e' => (e ∩ e').card)

noncomputable def localDensity {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (h : F.Nonempty) : ℕ :=
  (F.image (edgeDensity F)).min' (h.image _)

/-- The actual local-density minimum of maxima equals one. -/
theorem local_density_one (k : ℕ) (hk : 2 ≤ k) :
    localDensity (pattern k) (pattern_nonempty k) = 1 := by
  classical
  let F := pattern k
  let E := edgeOf (zeroT k)
  have hE : E ∈ F := (mem_pattern E).2 ⟨zeroT k,valid_zero k,rfl⟩
  have hle : edgeDensity F E ≤ 1 := by
    apply Finset.sup_le
    intro e he
    obtain ⟨hne,hem⟩ := Finset.mem_erase.mp he
    obtain ⟨t,ht,rfl⟩ := (mem_pattern e).1 hem
    have hn : t ≠ zeroT k := fun h => hne (congrArg edgeOf h)
    exact special_inter_card_le_one (ht.resolve_right hn)
  have hall : ∀ e ∈ F, 1 ≤ edgeDensity F e := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := (mem_pattern e).1 he
    by_cases hz : t = zeroT k
    · subst t
      obtain ⟨s,hs,hn,hi⟩ := special_has_overlap hk
      have hm : edgeOf s ∈ F.erase E := Finset.mem_erase.mpr ⟨hn,(mem_pattern _).2 ⟨s,hs,rfl⟩⟩
      have hb : (E ∩ edgeOf s).card ≤ edgeDensity F E := by
        unfold edgeDensity
        exact Finset.le_sup (f := fun e' => (E ∩ e').card) hm
      exact hi.trans hb
    · obtain ⟨s,hs,hn,hi⟩ := nonspecial_overlap hk ht hz
      have hm : edgeOf s ∈ F.erase (edgeOf t) := Finset.mem_erase.mpr ⟨hn,(mem_pattern _).2 ⟨s,hs,rfl⟩⟩
      have hb : (edgeOf t ∩ edgeOf s).card ≤ edgeDensity F (edgeOf t) := by
        unfold edgeDensity
        exact Finset.le_sup (f := fun e' => (edgeOf t ∩ e').card) hm
      exact (by omega : 1 ≤ (edgeOf t ∩ edgeOf s).card).trans hb
  apply le_antisymm
  · exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨E,hE,rfl⟩)).trans hle
  · apply Finset.le_min'
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact hall e he

end Tuza
