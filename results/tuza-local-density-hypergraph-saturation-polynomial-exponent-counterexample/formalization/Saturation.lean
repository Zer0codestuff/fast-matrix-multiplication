import Pattern

namespace Tuza

open Finset

/-- Actual ordinary non-induced hypergraph containment. -/
def Contains {k n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  ∃ f : Vertex k → Fin n, Function.Injective f ∧
    ∀ e ∈ pattern k, e.image f ∈ H

/-- An ordinary F_r-saturated r-graph consists of r-sets, is F_r-free,
and adding any missing r-set produces an injective copy. -/
def Saturated {k n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ H, e.card = k+1) ∧ ¬ @Contains k n H ∧
    ∀ e : Finset (Fin n), e.card = k+1 → e ∉ H → @Contains k n (insert e H)

/-- The actual two-shadow relation. -/
def shadow {n : ℕ} (H : Finset (Finset (Fin n))) (x y : Fin n) : Prop :=
  x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e

instance shadowDecidable {n : ℕ} (H : Finset (Finset (Fin n))) : DecidableRel (shadow H) := by
  intro x y
  unfold shadow
  infer_instance

theorem shadow_symm {n : ℕ} (H : Finset (Finset (Fin n))) {x y : Fin n} :
    shadow H x y → shadow H y x := by
  rintro ⟨hn,e,he,hx,hy⟩
  exact ⟨hn.symm,e,he,hy,hx⟩

theorem shadow_irrefl {n : ℕ} (H : Finset (Finset (Fin n))) (x : Fin n) : ¬ shadow H x x :=
  fun h => h.1 rfl

/-- Every hyperedge contributes at most r squared ordered incident pairs. -/
theorem shadow_degree_sum {k n : ℕ} {H : Finset (Finset (Fin n))}
    (hu : ∀ e ∈ H, e.card = k+1) :
    (∑ v : Fin n, (Finset.univ.filter (shadow H v)).card) ≤ (k+1)^2 * H.card := by
  classical
  calc
    (∑ v : Fin n, (Finset.univ.filter (shadow H v)).card)
      ≤ ∑ v : Fin n, ∑ e ∈ H, (if v ∈ e then e.card else 0) := by
        apply Finset.sum_le_sum
        intro v hv
        let Q := H.biUnion (fun e => if v ∈ e then e else ∅)
        have hsub : Finset.univ.filter (shadow H v) ⊆ Q := by
          intro x hx
          obtain ⟨-,e,he,hv,hx'⟩ := (Finset.mem_filter.mp hx).2
          apply Finset.mem_biUnion.mpr
          exact ⟨e,he,by simp [hv,hx']⟩
        apply (Finset.card_le_card hsub).trans
        apply Finset.card_biUnion_le.trans
        apply Finset.sum_le_sum
        intro e he
        by_cases hv' : v ∈ e <;> simp [hv']
    _ = ∑ e ∈ H, ∑ v : Fin n, (if v ∈ e then e.card else 0) := Finset.sum_comm
    _ = ∑ e ∈ H, e.card * e.card := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_ite_mem]
      simp
    _ = (k+1)^2 * H.card := by
      rw [Finset.sum_congr rfl (fun e he => by rw [hu e he])]
      simp [pow_two, Nat.mul_comm]

/-- An actual edge embedding of a valid transversal is among the pattern edges. -/
theorem contains_valid {k n : ℕ} {H : Finset (Finset (Fin n))}
    {f : Vertex k → Fin n} (h : ∀ e ∈ pattern k, e.image f ∈ H)
    {t : Transversal k} (ht : valid t) : (edgeOf t).image f ∈ H :=
  h _ ((mem_pattern _).2 ⟨t,ht,rfl⟩)

/-- One-role transversals through arbitrary ordinary vertices. -/
def withRole {k : ℕ} (a : Fin (k+1)) (u : (i : Fin (k+1)) → Fin (i.val+1)) : Transversal k :=
  fun i => if i = a then 0 else (u i).succ

theorem withRole_valid {k : ℕ} (a : Fin (k+1)) (u : (i : Fin (k+1)) → Fin (i.val+1)) :
    valid (withRole a u) := by
  left
  intro i j hi hj
  have hie : i = a := by
    by_contra h
    simp [withRole,h] at hi
  have hje : j = a := by
    by_contra h
    simp [withRole,h] at hj
  exact hie.trans hje.symm

theorem withRole_ne_zero {k : ℕ} (hk : 2 ≤ k) (a : Fin (k+1))
    (u : (i : Fin (k+1)) → Fin (i.val+1)) : withRole a u ≠ zeroT k := by
  have hcard : 1 < Fintype.card (Fin (k+1)) := by simp; omega
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hcard a
  intro h
  have he := congrFun h j
  simp [withRole,zeroT,hj] at he

/-- The only possible newly completed edge on a shadow-independent tuple is
   the special edge. Every non-special edge in that copy was old. -/
theorem special_witness {k n : ℕ} (hk : 2 ≤ k) {H : Finset (Finset (Fin n))}
    (hH : @Saturated k n H) (t : Fin (k+1) → Fin n) (hti : Function.Injective t)
    (hind : ¬ ∃ i j : Fin (k+1), i ≠ j ∧ shadow H (t i) (t j)) :
    ∃ f : Vertex k → Fin n, Function.Injective f ∧
      (edgeOf (zeroT k)).image f = Finset.univ.image t ∧
      ∀ s : Transversal k, valid s → s ≠ zeroT k → (edgeOf s).image f ∈ H := by
  classical
  let e := Finset.univ.image t
  have hecard : e.card = k+1 := by
    rw [Finset.card_image_of_injective _ hti]
    simp
  have he : e ∉ H := by
    intro h
    let i : Fin (k+1) := 0
    let j : Fin (k+1) := ⟨1,by omega⟩
    have hij : i ≠ j := by simp [i,j]
    exact hind ⟨i,j,hij,hti.ne hij,e,h,Finset.mem_image_of_mem _ (mem_univ _),Finset.mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨f,hfi,hf⟩ := hH.2.2 e hecard he
  have hn : ∃ w ∈ pattern k, w.image f ∉ H := by
    by_contra h
    push Not at h
    exact hH.2.1 ⟨f,hfi,h⟩
  obtain ⟨w,hw,hwo⟩ := hn
  have hwe : w.image f = e := by
    exact (Finset.mem_insert.mp (hf w hw)).resolve_right hwo
  obtain ⟨u,hu,rfl⟩ := (mem_pattern w).1 hw
  have hz : u = zeroT k := by
    by_contra hne
    obtain ⟨s,hs,hse,hint⟩ := nonspecial_overlap hk hu hne
    have hsH : (edgeOf s).image f ∈ H := by
      have hh := contains_valid hf hs
      refine (Finset.mem_insert.mp hh).resolve_left ?_
      intro eq
      exact hse ((Finset.image_inj hfi).1 (eq.trans hwe.symm))
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (edgeOf u ∩ edgeOf s).card)
    have hxE : f x ∈ e := by rw [← hwe]; exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).1
    have hyE : f y ∈ e := by rw [← hwe]; exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp hy).1
    obtain ⟨i,-,hix⟩ := Finset.mem_image.mp hxE
    obtain ⟨j,-,hjy⟩ := Finset.mem_image.mp hyE
    have hij : i ≠ j := by
      intro eq
      subst j
      exact hxy (hfi (hix.symm.trans hjy))
    apply hind
    refine ⟨i,j,hij,hti.ne hij,(edgeOf s).image f,hsH,?_,?_⟩
    · rw [hix]
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).2
    · rw [hjy]
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp hy).2
  subst u
  refine ⟨f,hfi,hwe,?_⟩
  intro s hs hsne
  have h := contains_valid hf hs
  refine (Finset.mem_insert.mp h).resolve_left ?_
  intro heq
  exact hsne (edgeOf_injective ((Finset.image_inj hfi).1 (heq.trans hwe.symm)))

/-- In a witness all ordinary vertices are adjacent in the old shadow to
every distinguished role from another part. -/
theorem ordinary_adj_role {k n : ℕ} (hk : 2 ≤ k) {H : Finset (Finset (Fin n))}
    {f : Vertex k → Fin n} (hfi : Function.Injective f)
    (hf : ∀ s : Transversal k, valid s → s ≠ zeroT k → (edgeOf s).image f ∈ H)
    (i j : Fin (k+1)) (hij : i ≠ j) (v : Fin (i.val+1)) :
    shadow H (f ⟨i,v.succ⟩) (f ⟨j,0⟩) := by
  classical
  let u : (l : Fin (k+1)) → Fin (l.val+1) := Function.update (fun _ => 0) i v
  let s := withRole j u
  have hu : u i = v := by simp [u]
  refine ⟨?_,(edgeOf s).image f,hf s (withRole_valid j u) (withRole_ne_zero hk j u),?_,?_⟩
  · intro h
    exact hij (congrArg Sigma.fst (hfi h))
  · apply Finset.mem_image_of_mem
    apply (mem_edgeOf s _).2
    simp [s,withRole,hij,hu]
  · apply Finset.mem_image_of_mem
    exact (mem_edgeOf s _).2 (by simp [s,withRole])

end Tuza
